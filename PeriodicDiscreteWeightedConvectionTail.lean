import PeriodicDiscreteConvectionEnvelopeTail
import PeriodicDiscreteWeightedConvectionCollar

open scoped ComplexConjugate

namespace NavierStokes

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize

private theorem sum_periodicDiscreteConvection_three_shells (J₀ J₁ J₂ : Finset GridPhase)
    (T : GridPhase → GridPhase → GridPhase → ℂ) :
    (∑ x ∈ J₀, ∑ y ∈ J₁, ∑ z ∈ J₂, T x y z) =
      ∑ a ∈ J₀.image Sigma.fst, ∑ b ∈ J₁.image Sigma.fst, ∑ c ∈ J₂.image Sigma.fst,
        ∑ x ∈ periodicDiscreteConvectionShellLabels J₀ a,
        ∑ y ∈ periodicDiscreteConvectionShellLabels J₁ b,
        ∑ z ∈ periodicDiscreteConvectionShellLabels J₂ c, T ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩ := by
  simp_rw [sum_periodicDiscreteConvection_by_shell J₀, sum_periodicDiscreteConvection_by_shell J₁,
    sum_periodicDiscreteConvection_by_shell J₂]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm (s := periodicDiscreteConvectionShellLabels J₀ a) (t := J₁.image Sigma.fst)]
  refine Finset.sum_congr rfl fun b _ => ?_
  calc
    _ = ∑ x ∈ periodicDiscreteConvectionShellLabels J₀ a, ∑ c ∈ J₂.image Sigma.fst,
        ∑ y ∈ periodicDiscreteConvectionShellLabels J₁ b,
        ∑ z ∈ periodicDiscreteConvectionShellLabels J₂ c, T ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩ :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- The actual Gaussian coefficient norm on the labels in one sampled shell. -/
noncomputable def periodicDiscreteConvectionShellCoefficientNorm (J : Finset GridPhase)
    (k : ℤ) (f : PeriodicMeanZeroL2) : ℝ :=
  Real.sqrt (∑ x ∈ periodicDiscreteConvectionShellLabels J k,
    ‖periodicDyadicDiscreteGaussianIsometry f ⟨k, x⟩‖ ^ 2)

/-- The amplitude from a pointwise weighted-kernel envelope is paid by
    the three actual registry shell coefficient norms. -/
noncomputable def periodicDiscreteWeightedConvectionShellCharge (J₀ J₁ J₂ : Finset GridPhase)
    (f : Fin 3 → Fin 3 → PeriodicMeanZeroL2) (A : ℤ → ℤ → ℤ → Fin 3 → Fin 3 → Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, ∑ a ∈ J₀.image Sigma.fst, ∑ b ∈ J₁.image Sigma.fst,
    ∑ c ∈ J₂.image Sigma.fst,
      A a b c i j l * (periodicDiscreteConvectionShellCoefficientNorm J₀ a (f 0 i) *
        periodicDiscreteConvectionShellCoefficientNorm J₁ b (f 1 j) *
        periodicDiscreteConvectionShellCoefficientNorm J₂ c (f 2 l))

/-- The signed far work of the three Fourier-multiplied registry signals,
    with the shell amplitudes supplied by their physical radial envelopes. -/
theorem norm_periodicDiscreteWeightedConvectionSelected_far_le (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (E : Finset WaveVector) (p : Fin 3 → WaveVector → ℂ) (J₀ J₁ J₂ : Finset GridPhase),
      (∀ z ∈ J₀, 0 ≤ z.1) → (∀ z ∈ J₁, 0 ≤ z.1) → (∀ z ∈ J₂, 0 ≤ z.1) →
      ∀ (f : Fin 3 → Fin 3 → PeriodicMeanZeroL2) {L : ℝ}, 0 ≤ L →
      ∀ (w : GridPhase → GridPhase → GridPhase → ℂ) (A : ℤ → ℤ → ℤ → Fin 3 → Fin 3 → Fin 3 → ℝ),
      (∀ x y z, ‖w x y z‖ ≤ 1) →
      (∀ x y z, periodicDiscreteConvectionPhaseDistance x y z < L → w x y z = 0) →
      (∀ a b c i j l, 0 ≤ A a b c i j l) →
      (∀ (x y z : GridPhase) (i j l : Fin 3),
        (max y.1 z.1 + 3 ≤ x.1 ∨ max x.1 z.1 + 3 ≤ y.1 ∨ max x.1 y.1 + 3 ≤ z.1) →
        periodicDiscreteWeightedConvectionKernel E p (x, i) (y, j) (z, l) = 0) →
      (∀ (x y z : GridPhase) (i j l : Fin 3), 0 ≤ x.1 → 0 ≤ y.1 → 0 ≤ z.1 →
        ‖periodicDiscreteWeightedConvectionKernel E p (x, i) (y, j) (z, l)‖ ≤
          periodicConvectionGridAmplitude x.1 * periodicConvectionGridAmplitude y.1 *
            periodicConvectionGridAmplitude z.1 * A x.1 y.1 z.1 i j l /
              (1 + periodicDiscreteConvectionPhaseDistance x y z) ^ (m + 16)) →
      ‖periodicDiscreteWeightedConvectionSelected E p J₀ J₁ J₂ f w‖ ≤
        C / (1 + L) ^ m * periodicDiscreteWeightedConvectionShellCharge J₀ J₁ J₂ f A := by
  obtain ⟨C, hC, hBound⟩ := norm_sum_periodicDiscreteConvectionEnvelope_canonical_far_le m
  refine ⟨C, hC, ?_⟩
  intro E p J₀ J₁ J₂ hJ₀ hJ₁ hJ₂ f L hL w A hw hFar hA hGap hKernel
  let S₀ := J₀.image Sigma.fst
  let S₁ := J₁.image Sigma.fst
  let S₂ := J₂.image Sigma.fst
  let P := periodicDiscreteConvectionShellLabels J₀
  let Q := periodicDiscreteConvectionShellLabels J₁
  let U := periodicDiscreteConvectionShellLabels J₂
  let F (i j l : Fin 3) (x y z : GridPhase) :=
    w x y z * periodicDiscreteWeightedConvectionKernel E p (x, i) (y, j) (z, l) *
      periodicDiscreteConvectionRegistryProduct f i j l x y z
  let T (i j l : Fin 3) (a b c : ℤ) :=
    ∑ x ∈ P a, ∑ y ∈ Q b, ∑ z ∈ U c, F i j l ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩
  let charge (i j l : Fin 3) (a b c : ℤ) :=
    A a b c i j l * (periodicDiscreteConvectionShellCoefficientNorm J₀ a (f 0 i) *
      periodicDiscreteConvectionShellCoefficientNorm J₁ b (f 1 j) *
      periodicDiscreteConvectionShellCoefficientNorm J₂ c (f 2 l))
  have hT (i j l : Fin 3) (a : ℤ) (ha : a ∈ S₀) (b : ℤ) (hb : b ∈ S₁) (c : ℤ) (hc : c ∈ S₂) :
      ‖T i j l a b c‖ ≤ C / (1 + L) ^ m * charge i j l a b c := by
    have hMem {J : Finset GridPhase} (hJ : ∀ z ∈ J, 0 ≤ z.1) {k : ℤ}
        (hk : k ∈ J.image Sigma.fst) : 0 ≤ k := by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hk
      exact hJ z hz
    have ha₀ := hMem hJ₀ ha
    have hb₀ := hMem hJ₁ hb
    have hc₀ := hMem hJ₂ hc
    let k : Fin 3 → ℤ := ![a, b, c]
    have hk (r : Fin 3) : 0 ≤ k r := by
      fin_cases r
      · exact ha₀
      · exact hb₀
      · exact hc₀
    let X (x : PeriodicConvectionGridPacket a) : ℂ := periodicDyadicDiscreteGaussianIsometry (f 0 i) ⟨a, x⟩
    let Y (y : PeriodicConvectionGridPacket b) : ℂ := periodicDyadicDiscreteGaussianIsometry (f 1 j) ⟨b, y⟩
    let Z (z : PeriodicConvectionGridPacket c) : ℂ := periodicDyadicDiscreteGaussianIsometry (f 2 l) ⟨c, z⟩
    have hTerm := hBound k hk (P a) (Q b) (U c) X Y (fun z => conj (Z z)) hL (hA a b c i j l)
      (fun x y z => periodicDiscreteWeightedConvectionKernel E p (⟨a, x⟩, i) (⟨b, y⟩, j) (⟨c, z⟩, l))
      (fun x y z => w ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩) (fun _ _ _ => hw _ _ _)
      (fun h _ _ _ => hGap _ _ _ i j l h)
      (fun _ _ _ => hKernel _ _ _ i j l ha₀ hb₀ hc₀)
      (fun _ _ _ => hFar _ _ _)
    have hStep : ‖T i j l a b c‖ ≤ C * A a b c i j l / (1 + L) ^ m *
        (periodicDiscreteConvectionShellCoefficientNorm J₀ a (f 0 i) *
          periodicDiscreteConvectionShellCoefficientNorm J₁ b (f 1 j) *
          periodicDiscreteConvectionShellCoefficientNorm J₂ c (f 2 l)) := by
      simpa only [Complex.norm_conj] using hTerm
    exact hStep.trans_eq (by dsimp only [charge]; ring)
  change ‖∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, ∑ x ∈ J₀, ∑ y ∈ J₁, ∑ z ∈ J₂, F i j l x y z‖ ≤ _
  simp_rw [sum_periodicDiscreteConvection_three_shells J₀ J₁ J₂]
  change ‖∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, ∑ a ∈ S₀, ∑ b ∈ S₁, ∑ c ∈ S₂, T i j l a b c‖ ≤
    C / (1 + L) ^ m * (∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, ∑ a ∈ S₀, ∑ b ∈ S₁, ∑ c ∈ S₂,
      charge i j l a b c)
  calc
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, ∑ a ∈ S₀, ∑ b ∈ S₁, ∑ c ∈ S₂, ‖T i j l a b c‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => norm_sum_le _ _)))))
    _ ≤ _ := by
      simp only [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ =>
        Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun c hc =>
          hT i j l a ha b hb c hc

/-- The error after keeping only the exact selected near part of the
    Fourier-multiplied signed work. -/
theorem norm_sub_periodicDiscreteWeightedConvectionSelected_near_le (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (E : Finset WaveVector) (p : Fin 3 → WaveVector → ℂ) (J₀ J₁ J₂ : Finset GridPhase),
      (∀ z ∈ J₀, 0 ≤ z.1) → (∀ z ∈ J₁, 0 ≤ z.1) → (∀ z ∈ J₂, 0 ≤ z.1) →
      ∀ (f : Fin 3 → Fin 3 → PeriodicMeanZeroL2) {L : ℝ}, 0 ≤ L →
      ∀ (w : GridPhase → GridPhase → GridPhase → ℂ) (A : ℤ → ℤ → ℤ → Fin 3 → Fin 3 → Fin 3 → ℝ),
      (∀ x y z, ‖w x y z‖ ≤ 1) →
      (∀ a b c i j l, 0 ≤ A a b c i j l) →
      (∀ (x y z : GridPhase) (i j l : Fin 3),
        (max y.1 z.1 + 3 ≤ x.1 ∨ max x.1 z.1 + 3 ≤ y.1 ∨ max x.1 y.1 + 3 ≤ z.1) →
        periodicDiscreteWeightedConvectionKernel E p (x, i) (y, j) (z, l) = 0) →
      (∀ (x y z : GridPhase) (i j l : Fin 3), 0 ≤ x.1 → 0 ≤ y.1 → 0 ≤ z.1 →
        ‖periodicDiscreteWeightedConvectionKernel E p (x, i) (y, j) (z, l)‖ ≤
          periodicConvectionGridAmplitude x.1 * periodicConvectionGridAmplitude y.1 *
            periodicConvectionGridAmplitude z.1 * A x.1 y.1 z.1 i j l /
              (1 + periodicDiscreteConvectionPhaseDistance x y z) ^ (m + 16)) →
      ‖periodicDiscreteWeightedConvectionSelected E p J₀ J₁ J₂ f w -
        periodicDiscreteWeightedConvectionSelected E p J₀ J₁ J₂ f
          (fun x y z => if periodicDiscreteConvectionPhaseDistance x y z < L then w x y z else 0)‖ ≤
        C / (1 + L) ^ m * periodicDiscreteWeightedConvectionShellCharge J₀ J₁ J₂ f A := by
  obtain ⟨C, hC, hBound⟩ := norm_periodicDiscreteWeightedConvectionSelected_far_le m
  refine ⟨C, hC, ?_⟩
  intro E p J₀ J₁ J₂ hJ₀ hJ₁ hJ₂ f L hL w A hw hA hGap hKernel
  let near (x y z : GridPhase) := if periodicDiscreteConvectionPhaseDistance x y z < L then w x y z else 0
  let far (x y z : GridPhase) := if periodicDiscreteConvectionPhaseDistance x y z < L then 0 else w x y z
  have hSplit : periodicDiscreteWeightedConvectionSelected E p J₀ J₁ J₂ f w =
      periodicDiscreteWeightedConvectionSelected E p J₀ J₁ J₂ f near +
        periodicDiscreteWeightedConvectionSelected E p J₀ J₁ J₂ f far := by
    simp only [periodicDiscreteWeightedConvectionSelected, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    by_cases hDist : periodicDiscreteConvectionPhaseDistance x y z < L
    · simp only [near, far, if_pos hDist, zero_mul, add_zero]
    · simp only [near, far, if_neg hDist, zero_mul, zero_add]
  have hFar : ∀ x y z, ‖far x y z‖ ≤ 1 := by
    intro x y z
    by_cases hDist : periodicDiscreteConvectionPhaseDistance x y z < L
    · simp only [far, if_pos hDist, norm_zero, zero_le_one]
    · simpa only [far, if_neg hDist] using hw x y z
  change ‖periodicDiscreteWeightedConvectionSelected E p J₀ J₁ J₂ f w -
    periodicDiscreteWeightedConvectionSelected E p J₀ J₁ J₂ f near‖ ≤ _
  rw [hSplit, add_sub_cancel_left]
  exact hBound E p J₀ J₁ J₂ hJ₀ hJ₁ hJ₂ f hL far A hFar
    (fun x y z hDist => by simp only [far, if_pos hDist]) hA hGap hKernel

end NavierStokes
