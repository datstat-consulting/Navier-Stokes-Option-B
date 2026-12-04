import AffineEnergyResidual
import HilbertMildGalerkin

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NavierStokes

set_option maxHeartbeats 2000000 in
/-- Strong convergence of the negative and positive Sobolev coordinates
    carries their time-integrated dual pairings to the limit. The bound on
    the approximating tests is uniform, as in the annular adjoint estimate. -/
theorem tendsto_integral_dualPairing_of_strong_coordinates
    {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {μ : Measure X} {R : ℕ → X → H →L[ℝ] ℝ} {R₀ : X → H →L[ℝ] ℝ}
    {v : ℕ → X → H} {v₀ : X → H} {C : ℝ}
    (hR : ∀ n, MemLp (R n) (4 / 3) μ) (hR₀ : MemLp R₀ (4 / 3) μ)
    (hv : ∀ n, MemLp (v n) 4 μ) (hv₀ : MemLp v₀ 4 μ)
    (hbound : ∀ᶠ n in atTop, (eLpNorm (v n) 4 μ).toReal ≤ C)
    (hRlim : Tendsto (fun n => (eLpNorm (fun x => R n x - R₀ x) (4 / 3) μ).toReal)
      atTop (𝓝 0))
    (hvlim : Tendsto (fun n => (eLpNorm (fun x => v n x - v₀ x) 4 μ).toReal)
      atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, R n x (v n x) ∂μ) atTop
      (𝓝 (∫ x, R₀ x (v₀ x) ∂μ)) := by
  have hRd (n : ℕ) : MemLp (fun x => R n x - R₀ x) (4 / 3) μ := by
    simpa only [Pi.sub_apply] using (hR n).sub hR₀
  have hvd (n : ℕ) : MemLp (fun x => v n x - v₀ x) 4 μ := by
    simpa only [Pi.sub_apply] using (hv n).sub hv₀
  have hfirst : Tendsto (fun n => ∫ x, (R n x - R₀ x) (v n x) ∂μ) atTop (𝓝 0) :=
    tendsto_integral_energy_residual_zero hRd hv hbound hRlim
  have hsecond : Tendsto (fun n => ∫ x, R₀ x (v n x - v₀ x) ∂μ) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero, Real.norm_eq_abs]
    refine squeeze_zero' (g := fun n => (eLpNorm R₀ (4 / 3) μ).toReal *
      (eLpNorm (fun x => v n x - v₀ x) 4 μ).toReal)
      (Eventually.of_forall fun _ => abs_nonneg _) ?_ ?_
    · exact Eventually.of_forall fun n =>
        (integrable_and_abs_integral_energy_residual_le hR₀ (hvd n)).2
    · simpa only [mul_zero] using hvlim.const_mul (eLpNorm R₀ (4 / 3) μ).toReal
  have hidentity (n : ℕ) :
      (∫ x, R n x (v n x) ∂μ) - (∫ x, R₀ x (v₀ x) ∂μ) =
        (∫ x, (R n x - R₀ x) (v n x) ∂μ) +
          (∫ x, R₀ x (v n x - v₀ x) ∂μ) := by
    have h₁ := (integrable_and_abs_integral_energy_residual_le (hR n) (hv n)).1
    have h₂ := (integrable_and_abs_integral_energy_residual_le hR₀ hv₀).1
    have h₃ := (integrable_and_abs_integral_energy_residual_le (hRd n) (hv n)).1
    have h₄ := (integrable_and_abs_integral_energy_residual_le hR₀ (hvd n)).1
    rw [← integral_sub h₁ h₂, ← integral_add h₃ h₄]
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [ContinuousLinearMap.sub_apply, map_sub]
    ring
  have hzero : Tendsto (fun n => (∫ x, R n x (v n x) ∂μ) -
      (∫ x, R₀ x (v₀ x) ∂μ)) atTop (𝓝 0) := by
    simpa only [hidentity, add_zero] using hfirst.add hsecond
  have h := hzero.add_const (∫ x, R₀ x (v₀ x) ∂μ)
  simpa only [sub_add_cancel, zero_add] using h

end NavierStokes
