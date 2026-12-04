import PeriodicAffineSourceKernelUniformBound
import PeriodicAffineBilinearTransposition
import PeriodicAffineSourceKernelScaledBound

open MeasureTheory Set

namespace NavierStokes

set_option maxHeartbeats 4000000 in
/-- The finite two-input source test retains the receiver's inverse
    scale factors and the explicit frequency weight. -/
theorem norm_finiteAffineResidualSourceTest_le_scaled
    {a E R N L M : ℝ} (ha : 0 < a) (hE : 1 ≤ E) (hR : 0 ≤ R) (hN : 0 ≤ N) (hL : 0 ≤ L)
    (S : Finset WaveVector) (hS : (0 : WaveVector) ∉ S)
    (hphase : ∀ n ∈ annularCutoffModes M, ‖modePhase n‖ ≤ N)
    (e : Space ≃L[ℝ] Space) (he : ‖e.toContinuousLinearMap‖ ≤ E)
    (hei : ‖e.symm.toContinuousLinearMap‖ ≤ E) (center : Space) {Ψ : Space → Space}
    (hΨ : ContDiff ℝ 1 Ψ) (hΨc : HasCompactSupport Ψ)
    (hcore : ∀ y ∈ tsupport Ψ, ‖e y‖ ≤ R)
    (htest : (∫ y, (‖Ψ y‖ + ‖fderiv ℝ Ψ y‖)) ≤ L) :
    ‖finitePeriodicSourceTest 1 (affineResidualInputPairs M S) (affineResidualSourceKernel a e center Ψ)‖ ≤
      ((a⁻¹ ^ 3 * E ^ 3 * N + a⁻¹ ^ 2 * E ^ 2 * (2 + a⁻¹ * N * R)) * L) * Real.sqrt
        (∑ z ∈ affineResidualInputPairs M S,
          (frequencyMagnitude z.1.1 ^ 2 * frequencyMagnitude z.2.1 ^ 2)⁻¹) := by
  let J := affineResidualInputPairs M S
  let C := a⁻¹ ^ 3 * E ^ 3 * N + a⁻¹ ^ 2 * E ^ 2 * (2 + a⁻¹ * N * R)
  have hC : 0 ≤ C := by dsimp only [C]; have hE0 : 0 ≤ E := zero_le_one.trans hE; positivity
  have hJ (z : PeriodicSourceIndex) (hz : z ∈ J) : z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 := by
    obtain ⟨hz₁, hz₂⟩ := Finset.mem_product.mp hz
    obtain ⟨hn, _⟩ := Finset.mem_product.mp hz₁
    obtain ⟨hk, _⟩ := Finset.mem_product.mp hz₂
    exact ⟨(mem_annularCutoffModes.mp hn).1, fun h => hS (h ▸ hk)⟩
  change ‖finitePeriodicSourceTest 1 J (affineResidualSourceKernel a e center Ψ)‖ ≤ _
  apply norm_finitePeriodicSourceTest_le_coefficients J hJ _ (mul_nonneg hC hL)
  intro z hz
  obtain ⟨hz₁, _⟩ := Finset.mem_product.mp hz
  obtain ⟨hn, _⟩ := Finset.mem_product.mp hz₁
  exact norm_affineResidualSourceKernel_le_scaled ha hE hR hN e he hei center hΨ hΨc hcore htest z (hphase _ hn)

end NavierStokes
