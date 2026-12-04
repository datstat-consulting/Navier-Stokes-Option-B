import RootShellCollarMask

/-!
# Predecessor overlap in a selected collar insertion

A new collar contributes its phase profile multiplied by the complement of
the predecessor mask. The discrepancy from using the isolated collar is the
synthesis of its product with the predecessor mask.
-/

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2

private noncomputable abbrev phaseVolume := (volume : Measure V).prod (volume : Measure V)

set_option maxHeartbeats 1200000 in
/-- The vector mask estimate with its actual phase weights left in the
    integral. -/
theorem norm_sq_finiteRootVelocity_le_maskMass {ι : Type*} (I : Finset ι)
    (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hp₁ : ∀ j ξ, |p j ξ| ≤ 1)
    (hpartition : ∀ ξ, ∑ j ∈ I, p j ξ ^ 2 ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (a : ι → V × V → ℝ) (ha : ∀ j, Measurable (a j))
    (ha₁ : ∀ j z, |a j z| ≤ 1) (ha₀ : ∀ j z, 0 ≤ a j z) (u : Packet) :
    ‖finiteRootVelocity I p hp hp₁ ψ hψ a ha ha₁ u‖ ^ 2 ≤
      ∑ j ∈ I, ∫ η, a j η *
        ‖rootVelocityPacketAnalysis (p j) (hp j) (hp₁ j) (ψ j) (hψ j) u η‖ ^ 2 ∂phaseVolume := by
  let C := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) vol
  let W (i : Fin 3) := finiteRootChannel I p hp hp₁ ψ hψ a ha ha₁ (C u i)
  let f (j : ι) (i : Fin 3) := shortTimeFourierIsometry (ψ j) (hψ j)
    (rootFourierBand (p j) (hp j) (hp₁ j) (C u i))
  have hscalar (i : Fin 3) :
      ‖W i‖ ^ 2 ≤ ∑ j ∈ I, ∫ η, a j η * ‖f j i η‖ ^ 2 ∂phaseVolume := by
    have h := (weighted_fourier_finiteRootChannel_le I p hp hp₁ hpartition ψ hψ
      a ha ha₁ ha₀ (C u i) (fun _ => 1) measurable_const (fun _ => zero_le_one)
      (fun _ => 1) (fun _ _ => zero_le_one) (fun _ _ _ _ => le_rfl)).2
    simpa only [Complex.ofReal_one, one_mul, one_pow, integral_sq_norm_lp_eq, Lp.norm_fourier_eq] using h
  have hint (j : ι) (i : Fin 3) : Integrable (fun η => a j η * ‖f j i η‖ ^ 2) phaseVolume := by
    have he : Integrable (fun η => ‖f j i η‖ ^ 2) phaseVolume :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (f j i))).mp (Lp.memLp (f j i))
    refine he.mono ((ha j).aestronglyMeasurable.mul he.aestronglyMeasurable)
      (Eventually.of_forall fun η => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_left (sq_nonneg _) (ha₁ j η)
  change ‖C.symm (WithLp.toLp 2 W)‖ ^ 2 ≤ _
  rw [C.symm.norm_map, PiLp.norm_sq_eq_of_L2]
  calc
    _ ≤ ∑ i : Fin 3, ∑ j ∈ I, ∫ η, a j η * ‖f j i η‖ ^ 2 ∂phaseVolume :=
      Finset.sum_le_sum fun i _ => hscalar i
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← integral_finset_sum Finset.univ (fun i _ => hint j i)]
      apply integral_congr_ae
      filter_upwards [ae_vectorL2Coordinates_symm phaseVolume (WithLp.toLp 2 (f j))] with η hη
      change rootVelocityPacketAnalysis (p j) (hp j) (hp₁ j) (ψ j) (hψ j) u η =
        WithLp.toLp 2 (fun i => f j i η) at hη
      simp [hη, EuclideanSpace.norm_sq_eq, Finset.mul_sum]

private theorem finiteRootVelocity_congr_phaseMask {ι : Type*} (I : Finset ι)
    (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hp₁ : ∀ j ξ, |p j ξ| ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    {a c : ι → V × V → ℝ} (h : a = c)
    (ha : ∀ j, Measurable (a j)) (ha₁ : ∀ j z, |a j z| ≤ 1)
    (hc : ∀ j, Measurable (c j)) (hc₁ : ∀ j z, |c j z| ≤ 1) (u : Packet) :
    finiteRootVelocity I p hp hp₁ ψ hψ a ha ha₁ u =
      finiteRootVelocity I p hp hp₁ ψ hψ c hc hc₁ u := by
  subst c
  rfl

private theorem rootShellCollarMask_singleton {ι κ X : Type*} [DecidableEq ι] [DecidableEq κ]
    (shell : κ → ι) (profile : κ → X → ℝ) (i : κ) (j : ι) (x : X) :
    rootShellCollarMask ({i} : Finset κ) shell profile j x =
      if shell i = j then profile i x else 0 := by
  by_cases h : shell i = j <;> simp [rootShellCollarMask, Finset.filter_singleton, rootCollarUnion, h]

set_option maxHeartbeats 1800000 in
/-- The actual insertion is the isolated collar minus its overlap synthesis.
    The weighted overlap mass bounds the squared mismatch of the two
    velocity increments before taking any weak test. -/
theorem finiteRootVelocity_insert_eq_isolated_sub_overlap_and_bound
    {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (I : Finset ι)
    {S : Finset κ} {i : κ} (hi : i ∉ S) (shell : κ → ι) (hk : shell i ∈ I)
    (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hp₁ : ∀ j ξ, |p j ξ| ≤ 1)
    (hpartition : ∀ ξ, ∑ j ∈ I, p j ξ ^ 2 ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (profile : κ → V × V → ℝ) (hm : ∀ k, Measurable (profile k))
    (hprofile : ∀ k z, profile k z ∈ Icc (0 : ℝ) 1) (u : Packet) :
    let mask (J : Finset κ) := rootShellCollarMask J shell profile
    let hmask (J : Finset κ) := measurable_rootShellCollarMask J shell profile (fun k _ => hm k)
    let hmask₁ (J : Finset κ) (j : ι) (z : V × V) : |mask J j z| ≤ 1 :=
      (abs_of_nonneg (rootShellCollarMask_bounds J shell profile (fun k _ => hprofile k) j z).1).trans_le
        (rootShellCollarMask_bounds J shell profile (fun k _ => hprofile k) j z).2
    let W (J : Finset κ) := finiteRootVelocity I p hp hp₁ ψ hψ (mask J) (hmask J) (hmask₁ J) u
    let o (j : ι) (z : V × V) := mask {i} j z * mask S j z
    let ho (j : ι) : Measurable (o j) := (hmask {i} j).mul (hmask S j)
    let ho₁ (j : ι) (z : V × V) : |o j z| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul (hmask₁ {i} j z) (hmask₁ S j z) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    let O := finiteRootVelocity I p hp hp₁ ψ hψ o ho ho₁ u
    W (insert i S) - W S = W {i} - O ∧
      ‖(W (insert i S) - W S) - W {i}‖ ^ 2 ≤
        ∫ η, (profile i η * mask S (shell i) η) *
          ‖rootVelocityPacketAnalysis (p (shell i)) (hp (shell i)) (hp₁ (shell i))
            (ψ (shell i)) (hψ (shell i)) u η‖ ^ 2 ∂phaseVolume := by
  intro mask hmask hmask₁ W o ho ho₁ O
  have hunit (J : Finset κ) (j : ι) (z : V × V) : mask J j z ∈ Icc (0 : ℝ) 1 :=
    rootShellCollarMask_bounds J shell profile (fun k _ => hprofile k) j z
  have ho₀ (j : ι) (z : V × V) : 0 ≤ o j z := mul_nonneg (hunit {i} j z).1 (hunit S j z).1
  have ho_le (j : ι) (z : V × V) : o j z ≤ mask {i} j z :=
    mul_le_of_le_one_right (hunit {i} j z).1 (hunit S j z).2
  have hstep (j : ι) (z : V × V) : mask (insert i S) j z - mask S j z = mask {i} j z - o j z := by
    change rootShellCollarMask (insert i S) shell profile j z -
      rootShellCollarMask S shell profile j z =
        rootShellCollarMask ({i} : Finset κ) shell profile j z -
          rootShellCollarMask ({i} : Finset κ) shell profile j z * rootShellCollarMask S shell profile j z
    rw [rootShellCollarMask_insert_sub hi, rootShellCollarMask_singleton]
    by_cases h : shell i = j <;> simp [h, mul_sub]
  have hnew₁ (j : ι) (z : V × V) : |mask {i} j z - o j z| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (ho_le j z))]
    exact (sub_le_self _ (ho₀ j z)).trans (hunit {i} j z).2
  have hδ₁ (j : ι) (z : V × V) : |mask (insert i S) j z - mask S j z| ≤ 1 := by
    rw [hstep]
    exact hnew₁ j z
  have hδ : W (insert i S) - W S = W {i} - O := by
    dsimp only [W, O]
    rw [finiteRootVelocity_sub_mask I p hp hp₁ ψ hψ _ _ _ _ _ _ hδ₁ u,
      finiteRootVelocity_sub_mask I p hp hp₁ ψ hψ _ _ _ _ _ _ hnew₁ u]
    exact finiteRootVelocity_congr_phaseMask I p hp hp₁ ψ hψ (funext fun j => funext (hstep j)) _ _ _ _ u
  refine ⟨hδ, ?_⟩
  rw [hδ, show (W {i} - O) - W {i} = -O by abel, norm_neg]
  have hb := norm_sq_finiteRootVelocity_le_maskMass I p hp hp₁ hpartition ψ hψ o ho ho₁ ho₀ u
  refine hb.trans_eq ?_
  rw [Finset.sum_eq_single_of_mem (shell i) hk]
  · simp [o, mask, rootShellCollarMask_singleton]
  · intro j _ hj
    simp [o, mask, rootShellCollarMask_singleton, if_neg (Ne.symm hj)]

end NavierStokes
