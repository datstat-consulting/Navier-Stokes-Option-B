import PeriodicAffineOwnedReceiverCaps
import AffineDualMetricUniformDecay

open Filter MeasureTheory Set

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

noncomputable local instance : NormedSpace ℝ (C³ →L[ℂ] C³) := NormedSpace.complexToReal

set_option maxHeartbeats 3400000 in
/-- The actual cutoff receiver in the affine frame has a chart energy
    cap given by the original projected adjoint packet norm. -/
theorem sqrt_sum_sq_cutoffProjectedAdjoint_chart_le
    {χ : Space → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    {A E : ℝ} (hA : 0 ≤ A) (hχsup : ∀ x, |χ x| ≤ A) (hE : 0 ≤ E)
    (e : Space ≃L[ℝ] Space) (he : ‖e.toContinuousLinearMap‖ ≤ E)
    (z : Packet) (Φ : V → C³) (hΦ : Continuous Φ)
    (hrep : Φ =ᵐ[(volume : Measure V)]
      (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) z : V → C³)) :
    let θ (y : Space) := χ y • complexPacketRealVelocity (Φ (chart.symm y))
    Real.sqrt (∑ i : Fin 3, ∫ y, |e (θ y) i| ^ 2) ≤
      Real.sqrt 3 * (E * A * ‖complexPacketRealVelocity‖) * ‖z‖ := by
  intro θ
  let w := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) z
  let C := E * A * ‖complexPacketRealVelocity‖
  let f (i : Fin 3) (y : Space) := e (θ y) i
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hθ : Continuous θ := hχ.smul
    (complexPacketRealVelocity.continuous.comp (hΦ.comp chart.symm.continuous))
  have hθc : HasCompactSupport θ := hχc.smul_right
  have hf (i : Fin 3) : Continuous (f i) :=
    (continuous_apply i).comp (e.continuous.comp hθ)
  have hfc (i : Fin 3) : HasCompactSupport (f i) :=
    hθc.comp_left (g := fun y : Space => e y i) (by simp)
  have hPoint (i : Fin 3) : ∀ᵐ y : V ∂volume, |f i (chart y)| ≤ C * ‖w y‖ := by
    filter_upwards [hrep] with y hy
    change |e (χ (chart y) • complexPacketRealVelocity (Φ (chart.symm (chart y)))) i| ≤ _
    rw [chart.symm_apply_apply, hy, ← Real.norm_eq_abs]
    calc
      _ ≤ ‖e (χ (chart y) • complexPacketRealVelocity (w y))‖ := norm_le_pi_norm _ _
      _ ≤ ‖e.toContinuousLinearMap‖ * ‖χ (chart y) • complexPacketRealVelocity (w y)‖ :=
        e.toContinuousLinearMap.le_opNorm _
      _ ≤ E * (A * (‖complexPacketRealVelocity‖ * ‖w y‖)) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul he (mul_le_mul (hχsup _) (complexPacketRealVelocity.le_opNorm _)
          (norm_nonneg _) hA) (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hE
      _ = C * ‖w y‖ := by dsimp only [C]; ring
  have hI (i : Fin 3) : (∫ y, |f i y| ^ 2) ≤ C ^ 2 * ‖w‖ ^ 2 :=
    integral_sq_chart_le_packetEnergy (hf i) (hfc i) w C (hPoint i)
  have hSum : (∑ i : Fin 3, ∫ y, |f i y| ^ 2) ≤ 3 * (C ^ 2 * ‖w‖ ^ 2) := by
    simpa using (Finset.sum_le_sum fun (i : Fin 3) (_ : i ∈ Finset.univ) => hI i)
  have hw : ‖w‖ ≤ ‖z‖ := by
    simpa only [w, one_mul] using
      (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)).le_of_opNorm_le
        norm_affineEuclideanLeray_le_one z
  calc
    _ ≤ Real.sqrt (3 * (C ^ 2 * ‖w‖ ^ 2)) := Real.sqrt_le_sqrt hSum
    _ = Real.sqrt 3 * C * ‖w‖ := by
      rw [Real.sqrt_mul (by norm_num : 0 ≤ (3 : ℝ)), Real.sqrt_mul (sq_nonneg C),
        Real.sqrt_sq hC, Real.sqrt_sq (norm_nonneg w)] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hw (mul_nonneg (Real.sqrt_nonneg _) hC)

set_option maxHeartbeats 3700000 in
/-- The compact frame and stopped dual metric give a fixed chart energy
    cap on the whole strip for the same projected cutoff receiver. -/
theorem sqrt_sum_sq_cutoffProjectedAdjoint_chart_le_of_dualMetricDecay
    {a b κ A E : ℝ} (hab : a ≤ b) (hκ : 0 ≤ κ)
    {χ : Space → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (hA : 0 ≤ A) (hχsup : ∀ x, |χ x| ≤ A) (hE : 0 ≤ E)
    (e : ℝ → Space ≃L[ℝ] Space) (z : ℝ → Packet) (φ : Packet) (hφ : ‖φ‖ ≤ 1)
    (hFrame : ∀ τ ∈ Icc a b,
      ‖(e τ).toContinuousLinearMap‖ ≤ E ∧ ‖(e τ).symm.toContinuousLinearMap‖ ≤ E)
    (hDecay : ∀ τ ∈ Icc a b, ‖affineFramePacketDualMetric (e τ) (z τ)‖ ≤
      Real.exp (-κ * (b - τ)) * ‖affineFramePacketDualMetric (e b) φ‖)
    (Φ : V × ℝ → C³) (hΦ : ContinuousOn Φ (univ ×ˢ Icc a b))
    (hrep : ∀ τ ∈ Icc a b, (fun y => Φ (y, τ)) =ᵐ[(volume : Measure V)]
      (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) (z τ) : V → C³)) :
    let θ (τ : ℝ) (y : Space) := χ y • complexPacketRealVelocity (Φ (chart.symm y, τ))
    let B := Real.sqrt 3 * (E * A * ‖complexPacketRealVelocity‖) *
      (1 + ((‖complexAffineOperator‖ * ‖spatialTranspose‖) * E) ^ 2)
    0 ≤ B ∧ ∀ τ ∈ Icc a b, Real.sqrt (∑ i : Fin 3, ∫ y, |e τ (θ τ y) i| ^ 2) ≤ B := by
  intro θ B
  let C := 1 + ((‖complexAffineOperator‖ * ‖spatialTranspose‖) * E) ^ 2
  have hCb : 0 < C ∧ ∀ τ ∈ Icc a b, ‖z τ‖ ≤ C * Real.exp (-κ * (b - τ)) :=
    affineDualMetric_decay_norm_uniform hE e z φ hφ ⟨hab, le_rfl⟩ hFrame hDecay
  refine ⟨by dsimp only [B]; positivity, ?_⟩
  intro τ hτ
  have hExp : Real.exp (-κ * (b - τ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ) (sub_nonneg.mpr hτ.2))
  have hz : ‖z τ‖ ≤ C := (hCb.2 τ hτ).trans (mul_le_of_le_one_right hCb.1.le hExp)
  have hΦτ : Continuous (fun y : V => Φ (y, τ)) :=
    continuousOn_univ.mp (hΦ.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ _ => ⟨mem_univ _, hτ⟩))
  exact (sqrt_sum_sq_cutoffProjectedAdjoint_chart_le hχ hχc hA hχsup hE (e τ)
    (hFrame τ hτ).1 (z τ) (fun y => Φ (y, τ)) hΦτ (hrep τ hτ)).trans
      (mul_le_mul_of_nonneg_left hz (by positivity))

#print axioms sqrt_sum_sq_cutoffProjectedAdjoint_chart_le
#print axioms sqrt_sum_sq_cutoffProjectedAdjoint_chart_le_of_dualMetricDecay

end NavierStokes
