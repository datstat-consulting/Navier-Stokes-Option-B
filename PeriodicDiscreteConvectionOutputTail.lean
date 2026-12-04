import PeriodicDiscreteConvectionCanonicalTail
import PeriodicConvectionSchur

open scoped BigOperators

namespace NavierStokes

/-- The signed sampled far tail also sums with ordinary input shell
    norms and the output scale to the power five halves. -/
theorem norm_sum_periodicDiscreteConvectionShellSum_far_le_output_scale (m : ℕ) :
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
        C / (1 + L) ^ m * (‖e 0‖ * ‖e 1‖ * ‖e 2‖) *
          (∑ a ∈ S₀, Real.sqrt (∑ x ∈ P a, ‖f a x‖ ^ 2)) *
          (∑ b ∈ S₁, Real.sqrt (∑ y ∈ Q b, ‖g b y‖ ^ 2)) *
          (∑ c ∈ S₂, ((2 : ℝ) ^ c) ^ 2 * Real.sqrt ((2 : ℝ) ^ c) *
            Real.sqrt (∑ z ∈ U c, ‖h c z‖ ^ 2)) := by
  obtain ⟨C, hC, hBound⟩ := norm_periodicDiscreteConvectionShellSum_far_le m
  refine ⟨C, hC, ?_⟩
  intro S₀ S₁ S₂ e P Q U f g h L hL w hw hFar
  let T (a b c : ℕ) := periodicDiscreteConvectionShellSum ![(a : ℤ), (b : ℤ), (c : ℤ)] e
    (P a) (Q b) (U c) (f a) (g b) (h c) (w a b c)
  let G := C / (1 + L) ^ m * (‖e 0‖ * ‖e 1‖ * ‖e 2‖)
  let A₀ (a : ℕ) := Real.sqrt (∑ x ∈ P a, ‖f a x‖ ^ 2)
  let A₁ (b : ℕ) := Real.sqrt (∑ y ∈ Q b, ‖g b y‖ ^ 2)
  let A₂ (c : ℕ) := Real.sqrt (∑ z ∈ U c, ‖h c z‖ ^ 2)
  let W (c : ℕ) := ((2 : ℝ) ^ c) ^ 2 * Real.sqrt ((2 : ℝ) ^ c)
  have hTerm (a b c : ℕ) : ‖T a b c‖ ≤ G * A₀ a * A₁ b * (W c * A₂ c) := by
    let k : Fin 3 → ℤ := ![(a : ℤ), (b : ℤ), (c : ℤ)]
    have hk (i : Fin 3) : 0 ≤ k i := by
      fin_cases i <;> exact Int.natCast_nonneg _
    have hBoundAt := hBound k hk e (P a) (Q b) (U c) (f a) (g b) (h c) hL (w a b c) (hw a b c) (hFar a b c)
    have hWeight : periodicDyadicConvectionSliceWeight k e ≤ W c * (‖e 0‖ * ‖e 1‖ * ‖e 2‖) := by
      have hScale : periodicDyadicScale (k 2) = (2 : ℝ) ^ c := by
        change (2 : ℝ) ^ (c : ℤ) = (2 : ℝ) ^ c
        rw [zpow_natCast]
      simpa only [hScale, W] using periodicDyadicConvectionSliceWeight_le_output k e
    change ‖T a b c‖ ≤ (C * periodicDyadicConvectionSliceWeight k e * (A₀ a * A₁ b * A₂ c)) /
      (1 + L) ^ m at hBoundAt
    calc
      _ ≤ (C * (W c * (‖e 0‖ * ‖e 1‖ * ‖e 2‖)) * (A₀ a * A₁ b * A₂ c)) / (1 + L) ^ m :=
        hBoundAt.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWeight hC)
            (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)))
          (pow_nonneg (by linarith) _))
      _ = _ := by dsimp only [G]; ring
  change ‖∑ a ∈ S₀, ∑ b ∈ S₁, ∑ c ∈ S₂, T a b c‖ ≤
    G * (∑ a ∈ S₀, A₀ a) * (∑ b ∈ S₁, A₁ b) * (∑ c ∈ S₂, W c * A₂ c)
  calc
    _ ≤ ∑ a ∈ S₀, ∑ b ∈ S₁, ∑ c ∈ S₂, ‖T a b c‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => norm_sum_le _ _))
    _ ≤ ∑ a ∈ S₀, ∑ b ∈ S₁, ∑ c ∈ S₂, G * A₀ a * A₁ b * (W c * A₂ c) :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => hTerm a b c
    _ = ∑ a ∈ S₀, ∑ b ∈ S₁, (G * A₀ a * A₁ b) * (∑ c ∈ S₂, W c * A₂ c) := by
      simp only [Finset.mul_sum]
    _ = ∑ a ∈ S₀, (G * A₀ a * (∑ b ∈ S₁, A₁ b)) * (∑ c ∈ S₂, W c * A₂ c) := by
      apply Finset.sum_congr rfl
      intro a _
      have hb : G * A₀ a * (∑ b ∈ S₁, A₁ b) = ∑ b ∈ S₁, G * A₀ a * A₁ b := by
        rw [Finset.mul_sum]
      rw [hb, Finset.sum_mul]
    _ = (∑ a ∈ S₀, G * A₀ a) * (∑ b ∈ S₁, A₁ b) * (∑ c ∈ S₂, W c * A₂ c) := by
      simp only [Finset.sum_mul]
    _ = _ := by
      have ha : G * (∑ a ∈ S₀, A₀ a) = ∑ a ∈ S₀, G * A₀ a := by
        rw [Finset.mul_sum]
      rw [ha]

end NavierStokes
