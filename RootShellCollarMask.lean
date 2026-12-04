import RootCollarUnion
import RootChannelMaskIncrementBand
import RootTerminalMaskStress

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev phaseVolume := (volume : Measure V).prod (volume : Measure V)

/-- Take the union of the profiles belonging to each root shell. -/
def rootShellCollarMask {ι κ X : Type*} [DecidableEq ι]
    (J : Finset κ) (shell : κ → ι) (profile : κ → X → ℝ) (j : ι) (x : X) : ℝ :=
  rootCollarUnion (J.filter fun i => shell i = j) profile x

/-- A collar with a plateau is retained by the full mask in its shell. -/
theorem rootShellCollarMask_eq_one_of_plateau {ι κ X : Type*} [DecidableEq ι]
    {J : Finset κ} (shell : κ → ι) (profile : κ → X → ℝ) {i : κ} {x : X}
    (hi : i ∈ J) (hplateau : profile i x = 1) :
    rootShellCollarMask J shell profile (shell i) x = 1 :=
  rootCollarUnion_eq_one_of_plateau (Finset.mem_filter.mpr ⟨hi, rfl⟩) hplateau

theorem measurable_rootShellCollarMask {ι κ X : Type*} [DecidableEq ι] [MeasurableSpace X]
    (J : Finset κ) (shell : κ → ι) (profile : κ → X → ℝ)
    (hprofile : ∀ i ∈ J, Measurable (profile i)) (j : ι) :
    Measurable (rootShellCollarMask J shell profile j) :=
  measurable_rootCollarUnion _ _ fun i hi => hprofile i (Finset.mem_filter.mp hi).1

theorem rootShellCollarMask_bounds {ι κ X : Type*} [DecidableEq ι]
    (J : Finset κ) (shell : κ → ι) (profile : κ → X → ℝ)
    (hprofile : ∀ i ∈ J, ∀ x, profile i x ∈ Icc (0 : ℝ) 1) (j : ι) (x : X) :
    rootShellCollarMask J shell profile j x ∈ Icc (0 : ℝ) 1 :=
  rootCollarUnion_bounds _ _ _ fun i hi => hprofile i (Finset.mem_filter.mp hi).1 x

/-- A single insertion activates the new profile on its own shell,
    multiplied by the complement of the predecessor mask there. -/
theorem rootShellCollarMask_insert_sub {ι κ X : Type*} [DecidableEq ι] [DecidableEq κ]
    {S : Finset κ} {i : κ} (hi : i ∉ S) (shell : κ → ι) (profile : κ → X → ℝ) (j : ι) (x : X) :
    rootShellCollarMask (insert i S) shell profile j x - rootShellCollarMask S shell profile j x =
      if shell i = j then profile i x * (1 - rootShellCollarMask S shell profile j x) else 0 := by
  by_cases h : shell i = j
  · simp only [rootShellCollarMask, Finset.filter_insert, h, if_true]
    exact rootCollarUnion_insert_sub (fun hm => hi (Finset.mem_filter.mp hm).1) profile x
  · simp [rootShellCollarMask, Finset.filter_insert, h]

/-- The physical velocity change from inserting one actual collar is
    supported in the Fourier band selected for that collar. -/
theorem ae_fourier_finiteRootVelocity_insert_rootShellCollarMask_zero_off_band
    {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (I : Finset ι) {S : Finset κ} {i : κ} (hi : i ∉ S) (shell : κ → ι) (hk : shell i ∈ I)
    (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hp₁ : ∀ j ξ, |p j ξ| ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (profile : κ → V × V → ℝ) (hm : ∀ j, Measurable (profile j))
    (hprofile : ∀ j x, profile j x ∈ Icc (0 : ℝ) 1)
    {K : Set V} (hK : ∀ ξ ∉ K, p (shell i) ξ = 0) (u : AffinePacketVectorL2) :
    let mask (J : Finset κ) := rootShellCollarMask J shell profile
    let hmask (J : Finset κ) := measurable_rootShellCollarMask J shell profile (fun j _ => hm j)
    let hbound (J : Finset κ) (j : ι) (z : V × V) : |mask J j z| ≤ 1 := by
      have h := rootShellCollarMask_bounds J shell profile (fun j _ => hprofile j) j z
      exact (abs_of_nonneg h.1).trans_le h.2
    let δ := finiteRootVelocity I p hp hp₁ ψ hψ (mask (insert i S)) (hmask (insert i S)) (hbound (insert i S)) u -
      finiteRootVelocity I p hp hp₁ ψ hψ (mask S) (hmask S) (hbound S) u
    ∀ᵐ ξ ∂(volume : Measure V), ξ ∉ K → (𝓕 δ : AffinePacketVectorL2) ξ = 0 := by
  intro mask hmask hbound δ
  apply ae_fourier_finiteRootVelocity_sub_zero_off_one_shell I hk p hp hp₁ ψ hψ
    (mask S) (mask (insert i S)) (hmask S) (hbound S) (hmask (insert i S)) (hbound (insert i S)) _ hK u
  intro j _ hj
  funext x
  exact (sub_eq_zero.mp (by
    simpa only [mask, if_neg (Ne.symm hj)] using rootShellCollarMask_insert_sub hi shell profile j x)).symm

/-- The change of a shell mask is controlled by the supports of the
    collars newly added to that shell. -/
theorem rootShellCollarMask_sub_bounds {ι κ X : Type*} [DecidableEq ι] [DecidableEq κ]
    {A B : Finset κ} (hAB : A ⊆ B) (shell : κ → ι) (profile : κ → X → ℝ) (tube : κ → Set X)
    (hprofile : ∀ i ∈ B, ∀ x, profile i x ∈ Icc (0 : ℝ) 1)
    (hsupp : ∀ i ∈ B \ A, ∀ x ∉ tube i, profile i x = 0)
    (j : ι) (x : X) :
    0 ≤ rootShellCollarMask B shell profile j x - rootShellCollarMask A shell profile j x ∧
      rootShellCollarMask B shell profile j x - rootShellCollarMask A shell profile j x ≤
        ∑ i ∈ (B \ A).filter (fun i => shell i = j), (tube i).indicator (fun _ => (1 : ℝ)) x := by
  let f (J : Finset κ) := J.filter (fun i => shell i = j)
  have hf : f A ⊆ f B := fun i hi =>
    Finset.mem_filter.mpr ⟨hAB (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩
  have hd : f B \ f A = f (B \ A) := by
    ext i
    by_cases h : shell i = j <;> simp [f, h]
  have hr : ∀ i ∈ f B, profile i x ∈ Icc (0 : ℝ) 1 :=
    fun i hi => hprofile i (Finset.mem_filter.mp hi).1 x
  have ht : ∀ i ∈ f B \ f A, x ∉ tube i → profile i x = 0 := by
    rw [hd]
    exact fun i hi hx => hsupp i (Finset.mem_filter.mp hi).1 x hx
  change 0 ≤ rootCollarUnion (f B) profile x - rootCollarUnion (f A) profile x ∧
    rootCollarUnion (f B) profile x - rootCollarUnion (f A) profile x ≤ _
  exact ⟨(rootCollarUnion_sub_bounds hf profile x hr).1,
    (rootCollarUnion_sub_le_addedTubes hf profile tube x hr ht).trans_eq
      (congrArg (fun J : Finset κ => ∑ i ∈ J, (tube i).indicator (fun _ => (1 : ℝ)) x) hd)⟩

/-- The concrete union of collar profiles yields the added-tube estimate
    for the actual nested root masks. -/
theorem norm_sq_finiteRootVelocity_sub_rootShellCollarMask
    {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (I : Finset ι) {A B : Finset κ} (hAB : A ⊆ B)
    (shell : κ → ι) (profile : κ → V × V → ℝ) (tube : κ → Set (V × V))
    (hprofile : ∀ i ∈ B, ∀ x, profile i x ∈ Icc (0 : ℝ) 1)
    (hm : ∀ i ∈ B, Measurable (profile i))
    (hsupp : ∀ i ∈ B \ A, ∀ x ∉ tube i, profile i x = 0)
    (hTube : ∀ i ∈ B \ A, MeasurableSet (tube i)) (hI : ∀ i ∈ B \ A, shell i ∈ I)
    (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hp₁ : ∀ j ξ, |p j ξ| ≤ 1)
    (hpartition : ∀ ξ, ∑ j ∈ I, p j ξ ^ 2 ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (u : AffinePacketVectorL2) :
    let a := rootShellCollarMask A shell profile
    let b := rootShellCollarMask B shell profile
    let ha₁ (j : ι) (z : V × V) : |a j z| ≤ 1 :=
      (abs_of_nonneg (rootShellCollarMask_bounds A shell profile
        (fun i hi => hprofile i (hAB hi)) j z).1).trans_le
          (rootShellCollarMask_bounds A shell profile (fun i hi => hprofile i (hAB hi)) j z).2
    let hb₁ (j : ι) (z : V × V) : |b j z| ≤ 1 :=
      (abs_of_nonneg (rootShellCollarMask_bounds B shell profile hprofile j z).1).trans_le
        (rootShellCollarMask_bounds B shell profile hprofile j z).2
    let W := finiteRootVelocity I p hp hp₁ ψ hψ a
      (measurable_rootShellCollarMask A shell profile fun i hi => hm i (hAB hi)) ha₁ u
    let W' := finiteRootVelocity I p hp hp₁ ψ hψ b
      (measurable_rootShellCollarMask B shell profile hm) hb₁ u
    ‖W' - W‖ ^ 2 ≤ ∑ i ∈ B \ A, ∫ η in tube i,
      ‖rootVelocityPacketAnalysis (p (shell i)) (hp (shell i)) (hp₁ (shell i))
        (ψ (shell i)) (hψ (shell i)) u η‖ ^ 2 ∂phaseVolume := by
  intro a b ha₁ hb₁ W W'
  exact norm_sq_finiteRootVelocity_sub_le_addedTubes I (B \ A) shell tube hTube hI
    p hp hp₁ hpartition ψ hψ a b
    (measurable_rootShellCollarMask A shell profile fun i hi => hm i (hAB hi)) ha₁
    (measurable_rootShellCollarMask B shell profile hm) hb₁
    (fun j x => (rootShellCollarMask_bounds A shell profile (fun i hi => hprofile i (hAB hi)) j x).1)
    (fun j x => sub_nonneg.mp (rootShellCollarMask_sub_bounds hAB shell profile tube hprofile hsupp j x).1)
    (fun j _ => Eventually.of_forall fun x =>
      (rootShellCollarMask_sub_bounds hAB shell profile tube hprofile hsupp j x).2) u

end NavierStokes
