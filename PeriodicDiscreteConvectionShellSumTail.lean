import PeriodicDiscreteConvectionCanonicalTail
import PeriodicConvectionSchur

open scoped BigOperators

namespace NavierStokes

/-- The discrete far bound sums over independent sampled shell lists with
    the input and output coefficient budgets of the shell Schur estimate. -/
theorem norm_sum_periodicDiscreteConvectionShellSum_far_le (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (S₀ S₁ S₂ : Finset ℕ) (e : Fin 3 → ComplexVelocity)
      (P Q U : (n : ℕ) → Finset (PeriodicConvectionGridPacket (n : ℤ)))
      (f g h : (n : ℕ) → PeriodicConvectionGridPacket (n : ℤ) → ℂ) {L : ℝ}, 0 ≤ L →
      ∀ (w : (a b c : ℕ) → PeriodicConvectionGridPacket (a : ℤ) →
        PeriodicConvectionGridPacket (b : ℤ) → PeriodicConvectionGridPacket (c : ℤ) → ℂ),
      (∀ a b c x y z, ‖w a b c x y z‖ ≤ 1) →
      (∀ (a b c : ℕ) (x : PeriodicConvectionGridPacket (a : ℤ))
        (y : PeriodicConvectionGridPacket (b : ℤ)) (z : PeriodicConvectionGridPacket (c : ℤ)),
        periodicDiscreteConvectionPhaseDistance ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩ < L →
          w a b c x y z = 0) →
      ‖∑ a ∈ S₀, ∑ b ∈ S₁, ∑ c ∈ S₂,
        periodicDiscreteConvectionShellSum ![(a : ℤ), (b : ℤ), (c : ℤ)] e
          (P a) (Q b) (U c) (f a) (g b) (h c) (w a b c)‖ ≤
        C * (‖e 0‖ * ‖e 1‖ * ‖e 2‖) / (1 + L) ^ m *
          Real.sqrt (∑ a ∈ S₀, (((2 : ℝ) ^ a) ^ 2 * Real.sqrt (∑ x ∈ P a, ‖f a x‖ ^ 2)) ^ 2) *
          Real.sqrt (∑ b ∈ S₁, (((2 : ℝ) ^ b) ^ 2 * Real.sqrt (∑ y ∈ Q b, ‖g b y‖ ^ 2)) ^ 2) *
          Real.sqrt (∑ c ∈ S₂, (Real.sqrt (∑ z ∈ U c, ‖h c z‖ ^ 2)) ^ 2) := by
  obtain ⟨B, hB, hBound⟩ := norm_periodicDiscreteConvectionShellSum_far_le m
  refine ⟨16 * B, mul_nonneg (by norm_num) hB, ?_⟩
  intro S₀ S₁ S₂ e P Q U f g h L hL w hw hFar
  let T (a b c : ℕ) := periodicDiscreteConvectionShellSum ![(a : ℤ), (b : ℤ), (c : ℤ)] e
    (P a) (Q b) (U c) (f a) (g b) (h c) (w a b c)
  let W (a b c : ℕ) := periodicDyadicConvectionSliceWeight ![(a : ℤ), (b : ℤ), (c : ℤ)] e
  let A₀ (a : ℕ) := Real.sqrt (∑ x ∈ P a, ‖f a x‖ ^ 2)
  let A₁ (b : ℕ) := Real.sqrt (∑ y ∈ Q b, ‖g b y‖ ^ 2)
  let A₂ (c : ℕ) := Real.sqrt (∑ z ∈ U c, ‖h c z‖ ^ 2)
  let G := B / (1 + L) ^ m
  have hG : 0 ≤ G := div_nonneg hB (pow_nonneg (by linarith) _)
  have hterm (a b c : ℕ) : ‖T a b c‖ ≤ G * (A₀ a * (A₁ b * (W a b c * A₂ c))) := by
    have hk : ∀ i, 0 ≤ (![(a : ℤ), (b : ℤ), (c : ℤ)] : Fin 3 → ℤ) i := by
      intro i
      fin_cases i <;> exact Int.natCast_nonneg _
    have hs := hBound _ hk e (P a) (Q b) (U c) (f a) (g b) (h c) hL
      (w a b c) (hw a b c) (hFar a b c)
    change ‖T a b c‖ ≤ (B * W a b c * (A₀ a * A₁ b * A₂ c)) / (1 + L) ^ m at hs
    exact hs.trans_eq (by dsimp only [G]; ring)
  have hzero (a b c : ℕ) (hc : ¬ c ≤ max a b + 2) : T a b c = 0 := by
    have hgap : max (a : ℤ) (b : ℤ) + 3 ≤ (c : ℤ) := by
      have hn : max a b + 3 ≤ c := by omega
      exact_mod_cast hn
    unfold T periodicDiscreteConvectionShellSum
    apply Finset.sum_eq_zero
    intro x _
    apply Finset.sum_eq_zero
    intro y _
    apply Finset.sum_eq_zero
    intro z _
    change w a b c x y z * periodicDiscreteConvectionKernel ⟨(a : ℤ), x⟩ ⟨(b : ℤ), y⟩ ⟨(c : ℤ), z⟩
      (e 0) (e 1) (e 2) * (f a x * g b y * h c z) = 0
    rw [periodicDiscreteConvectionKernel_eq_gridNormalization]
    dsimp only
    rw [
      periodicDyadicConvectionKernel_eq_zero_of_scale_gap (Or.inr (Or.inr hgap)),
      mul_zero, mul_zero, zero_mul]
  calc
    _ ≤ ∑ a ∈ S₀, ∑ b ∈ S₁, ∑ c ∈ S₂, ‖T a b c‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => norm_sum_le _ _))
    _ = ∑ a ∈ S₀, ∑ b ∈ S₁, ∑ c ∈ S₂.filter (fun c => c ≤ max a b + 2), ‖T a b c‖ := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun c _ => by
        by_cases hc : c ≤ max a b + 2
        · rw [if_pos hc]
        · rw [if_neg hc, hzero a b c hc, norm_zero]
    _ ≤ G * (∑ a ∈ S₀, A₀ a * ∑ b ∈ S₁, A₁ b * ∑ c ∈ S₂.filter (fun c => c ≤ max a b + 2),
        W a b c * A₂ c) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ =>
        hterm a b c
    _ ≤ G * ((16 * (‖e 0‖ * ‖e 1‖ * ‖e 2‖)) *
          Real.sqrt (∑ a ∈ S₀, (((2 : ℝ) ^ a) ^ 2 * A₀ a) ^ 2) *
          Real.sqrt (∑ b ∈ S₁, (((2 : ℝ) ^ b) ^ 2 * A₁ b) ^ 2) *
          Real.sqrt (∑ c ∈ S₂, A₂ c ^ 2)) :=
      mul_le_mul_of_nonneg_left (sum_periodicDyadicConvectionSliceWeight_le S₀ S₁ S₂ e A₀ A₁ A₂
        (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)) hG
    _ = _ := by dsimp only [G, A₀, A₁, A₂]; ring

end NavierStokes
