import RootMaskedWeakTransferError

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NavierStokes

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [SFinite ν]

local notation "Cylinder" => Lp Space 2 (μ.prod ν)

/-- A vanishing uniform slice-energy cap makes the signed mask increment
    vanish on fixed weak momentum tests under uniform bounds for the
    base velocity and the test coefficients. -/
theorem tendsto_maskedMomentumResidualIncrement_of_vanishing_slice_energy
    (w z : ℕ → Cylinder) {W : ℝ} (hw : ∀ n, ‖w n‖ ≤ W)
    (slice : ℕ → X → Lp Space 2 ν) (hmem : ∀ n, MemLp (slice n) 2 μ)
    (hrep : ∀ n, ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, slice n t x = z n (t, x))
    (cap : ℕ → ℝ) (hcap₀ : ∀ n, 0 ≤ cap n) (hlim : Tendsto cap atTop (𝓝 0))
    (henergy : ∀ n, ∀ᵐ t ∂μ, ‖slice n t‖ ^ 2 ≤ cap n)
    (linear : ℕ → Cylinder →L[ℝ] ℝ) {L : ℝ} (hlinear : ∀ n, ‖linear n‖ ≤ L)
    (b : ℕ → X × Y → Fin 3 → Fin 3 → ℝ)
    (hb : ∀ n i j, AEStronglyMeasurable (fun t => b n t i j) (μ.prod ν))
    {C : ℝ} (hC : 0 ≤ C) (hcap : ∀ n i j, ∀ᵐ t ∂(μ.prod ν), |b n t i j| ≤ C) :
    Tendsto (fun n => maskedMomentumResidualIncrement (linear n).toAddMonoidHom
      (localConvectionAddHom (b n) (hb n) (hcap n)) (w n) (z n)) atTop (𝓝 0) := by
  have hsq (n : ℕ) : ‖z n‖ ^ 2 ≤ cap n * (μ Set.univ).toReal := by
    have heq := norm_sq_productLp_eq_of_slices (Lp.memLp (z n)) (hmem n) (hrep n)
    have hid : (Lp.memLp (z n)).toLp (z n) = z n := Lp.ext (Lp.memLp (z n)).coeFn_toLp
    rw [hid, ← integral_sq_norm_lp_eq ((hmem n).toLp (slice n))] at heq
    have hslice : (∫ t, ‖(hmem n).toLp (slice n) t‖ ^ 2 ∂μ) = ∫ t, ‖slice n t‖ ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [(hmem n).coeFn_toLp] with t ht
      rw [ht]
    rw [heq, hslice]
    have hd : Integrable (fun t => ‖slice n t‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm (hmem n).aestronglyMeasurable).mp (hmem n)
    calc
      _ ≤ ∫ _ : X, cap n ∂μ := integral_mono_ae hd (integrable_const _) (henergy n)
      _ = _ := by rw [integral_const, smul_eq_mul, Measure.real, mul_comm]
  have hscale : Tendsto (fun n => cap n * (μ Set.univ).toReal) atTop (𝓝 0) := by
    simpa only [zero_mul] using hlim.mul_const ((μ Set.univ).toReal)
  have hroot : Tendsto (fun n => Real.sqrt (cap n * (μ Set.univ).toReal)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hscale
  have hz : Tendsto (fun n => ‖z n‖) atTop (𝓝 0) :=
    squeeze_zero (fun n => norm_nonneg _) (fun n => by
      apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt (mul_nonneg (hcap₀ n) ENNReal.toReal_nonneg)]
      exact hsq n) hroot
  have htest : Tendsto (fun n => (L + (9 * C) * (2 * W + ‖z n‖)) * ‖z n‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_const_nhds (x := L)).add (((tendsto_const_nhds (x := 2 * W)).add hz).const_mul
        (9 * C))).mul hz
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) htest
  rw [Real.norm_eq_abs]
  refine (abs_maskedMomentumResidualIncrement_le (linear n) (b n) (hb n)
    hC (hcap n) (w n) (z n)).trans ?_
  exact mul_le_mul_of_nonneg_right (add_le_add (hlinear n)
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (hw n) (by norm_num)) le_rfl)
      (by positivity))) (norm_nonneg _)

end NavierStokes
