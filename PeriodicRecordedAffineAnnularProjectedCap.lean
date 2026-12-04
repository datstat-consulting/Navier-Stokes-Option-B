import PeriodicRecordedAffineTerminalCellPairing
import PeriodicRecordedAffineAnnularAdjointReset
import AffineBandlimitedEnvelope

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

private theorem squaredSpeed_le_three_mul_norm_sq (v : Space) : squaredSpeed v ≤ 3 * ‖v‖ ^ 2 := by
  unfold squaredSpeed
  calc
    _ ≤ ∑ _i : Fin 3, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ => by
      rw [← sq_abs (v i)]
      exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm v i) _
    _ = _ := by simp [nsmul_eq_mul]

private theorem norm_sq_le_squaredSpeed (v : Space) : ‖v‖ ^ 2 ≤ squaredSpeed v := by
  have hE : 0 ≤ squaredSpeed v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hNorm : ‖v‖ ≤ Real.sqrt (squaredSpeed v) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    rw [Real.norm_eq_abs]
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [sq_abs, Real.sq_sqrt hE]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
  exact (pow_le_pow_left₀ (norm_nonneg _) hNorm 2).trans_eq (Real.sq_sqrt hE)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5900000 in
/-- The cutoff one-form of a preprojected physical slice is controlled by
    the normalized energy of that same slice in the containing period cell. -/
theorem norm_sq_recordedAffine_cutoffSlice_le_cellEnergy
    {scale C : ℝ} (hscale : 0 < scale) (center corner : Space) (F : Space ≃L[ℝ] Space)
    (hdet : LinearMap.det F.toLinearEquiv.toLinearMap = 1)
    (hF : ‖spatialTranspose F.toContinuousLinearMap‖ ≤ C)
    (w : Space → Space) (hw : Continuous w) (χ : V → ℝ) (hχ : Continuous χ) (hχ₁ : ∀ y, |χ y| ≤ 1)
    (hCell : tsupport (fun y : Space => χ (chart.symm y)) ⊆ affinePosition scale center F ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)}) (U : Packet)
    (hU : ∀ᵐ y ∂(volume : Measure V), U y = complexAffineVelocity (χ y • (scale⁻¹ •
      spatialTranspose F.toContinuousLinearMap (w (affinePosition scale center F (chart y)))))) :
    ‖U‖ ^ 2 ≤ 3 * C ^ 2 * (scale * cellEnergy corner w) := by
  let A := spatialTranspose F.toContinuousLinearMap
  let field (y : V) := χ y • (scale⁻¹ • A (w (affinePosition scale center F (chart y))))
  let Ψ (y : V) := complexAffineVelocity (field y)
  have hfield : Continuous field := hχ.smul (continuous_const.smul (A.continuous.comp
    (hw.comp ((continuous_const.smul (F.continuous.comp chart.continuous)).add continuous_const))))
  have hΨ : Continuous Ψ := complexAffineVelocityCLM.continuous.comp hfield
  have hPair := recordedAffine_cutoffSlicePairing_eq_cellIntegral scale hscale center F hdet corner w hw
    χ hχ hCell U U Ψ hΨ hU hU
  let pull (x : Space) := chart.symm (scale • F.symm (x - center))
  let push (x : Space) := F (χ (pull x) • complexPacketRealVelocity (Ψ (pull x)))
  have hPair' : ‖U‖ ^ 2 = scale ^ 2 * cellIntegral corner (fun x => dotVelocity (push x) (w x)) :=
    (real_inner_self_eq_norm_sq U).symm.trans hPair
  have hPoint (x : Space) : dotVelocity (push x) (w x) ≤ (scale⁻¹ * (3 * C ^ 2)) * squaredSpeed (w x) := by
    have hAff : affinePosition scale center F (chart (pull x)) = x := by
      simp only [pull, ContinuousLinearEquiv.apply_symm_apply, affinePosition, F.map_smul, F.apply_symm_apply,
        smul_smul, inv_mul_cancel₀ hscale.ne', one_smul, sub_add_cancel]
    have hP : push x = F (χ (pull x) • (χ (pull x) • (scale⁻¹ • A (w x)))) := by
      dsimp only [push]
      congr 2
      have hreal : complexPacketRealVelocity (Ψ (pull x)) = field (pull x) := by
        exact funext fun i => Complex.ofReal_re (field (pull x) i)
      rw [hreal]
      simp only [field, hAff]
    have hSum : dotVelocity (push x) (w x) = (χ (pull x)) ^ 2 * scale⁻¹ * squaredSpeed (A (w x)) := by
      have hTranspose (d : Space) : dotVelocity (w x) (F d) = dotVelocity (A (w x)) d :=
        (dotVelocity_spatialTranspose F.toContinuousLinearMap (w x) d).symm
      rw [hP, show ∀ d : Space, dotVelocity (F d) (w x) = dotVelocity (w x) (F d) by
        intro d; simp only [dotVelocity, mul_comm], hTranspose]
      simp only [A, dotVelocity, squaredSpeed, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    have hSq : squaredSpeed (A (w x)) ≤ (3 * C ^ 2) * squaredSpeed (w x) := by
      have hC : 0 ≤ C := (norm_nonneg A).trans hF
      have hOp : ‖A (w x)‖ ≤ C * ‖w x‖ := (A.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hF (norm_nonneg _))
      calc
        _ ≤ 3 * ‖A (w x)‖ ^ 2 := squaredSpeed_le_three_mul_norm_sq _
        _ ≤ 3 * (C * ‖w x‖) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hOp 2) (by norm_num)
        _ = (3 * C ^ 2) * ‖w x‖ ^ 2 := by rw [mul_pow, mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_left (norm_sq_le_squaredSpeed _) (by positivity)
    have hχsq : χ (pull x) ^ 2 ≤ 1 := by
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hχ₁ (pull x)) 2
    rw [hSum]
    calc
      _ ≤ (1 * scale⁻¹) * squaredSpeed (A (w x)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hχsq (inv_nonneg.mpr hscale.le))
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ ≤ _ := by rw [one_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left hSq (inv_nonneg.mpr hscale.le)
  have hPull : Continuous pull := chart.symm.continuous.comp (continuous_const.smul
    (F.symm.continuous.comp (continuous_id.sub continuous_const)))
  have hPush : Continuous push := F.continuous.comp ((hχ.comp hPull).smul
    (complexPacketRealVelocity.continuous.comp (hΨ.comp hPull)))
  have hEnergy : Continuous (fun x => squaredSpeed (w x)) := continuous_finset_sum _ fun i _ =>
    ((continuous_apply i).comp hw).pow 2
  have hInt := integral_mono_ae (cell_integrable (continuous_dotVelocity hPush hw) corner)
    (cell_integrable (hEnergy.const_mul (scale⁻¹ * (3 * C ^ 2))) corner) (Eventually.of_forall hPoint)
  rw [hPair']
  refine (mul_le_mul_of_nonneg_left hInt (sq_nonneg scale)).trans_eq ?_
  change scale ^ 2 * (∫ x in periodicCell corner, (scale⁻¹ * (3 * C ^ 2)) * squaredSpeed (w x)) = _
  rw [integral_const_mul]
  change scale ^ 2 * ((scale⁻¹ * (3 * C ^ 2)) * cellEnergy corner w) = _
  field_simp [hscale.ne']
  <;> ring

/-- A normalized annular energy cap gives the projected cutoff cap of
    the preprojected affine-adjoint crossing. -/
theorem norm_starProjection_recordedAffine_cutoffSlice_le_of_cellEnergy
    (W : Submodule ℝ Packet) [W.HasOrthogonalProjection]
    {scale C B : ℝ} (hscale : 0 < scale) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (center corner : Space) (F : Space ≃L[ℝ] Space)
    (hdet : LinearMap.det F.toLinearEquiv.toLinearMap = 1)
    (hF : ‖spatialTranspose F.toContinuousLinearMap‖ ≤ C)
    (w : Space → Space) (hw : Continuous w) (hEnergy : scale * cellEnergy corner w ≤ B ^ 2)
    (χ : V → ℝ) (hχ : Continuous χ) (hχ₁ : ∀ y, |χ y| ≤ 1)
    (hCell : tsupport (fun y : Space => χ (chart.symm y)) ⊆ affinePosition scale center F ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)}) (U : Packet)
    (hU : ∀ᵐ y ∂(volume : Measure V), U y = complexAffineVelocity (χ y • (scale⁻¹ •
      spatialTranspose F.toContinuousLinearMap (w (affinePosition scale center F (chart y)))))) :
    ‖W.starProjection U‖ ≤ Real.sqrt 3 * C * B := by
  refine (W.norm_starProjection_apply_le U).trans ?_
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have hNorm := norm_sq_recordedAffine_cutoffSlice_le_cellEnergy hscale center corner F hdet hF w hw χ hχ hχ₁ hCell U hU
  refine (hNorm.trans (mul_le_mul_of_nonneg_left hEnergy (by positivity))).trans_eq ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), mul_assoc]

#print axioms norm_sq_recordedAffine_cutoffSlice_le_cellEnergy
#print axioms norm_starProjection_recordedAffine_cutoffSlice_le_of_cellEnergy

end NavierStokes
