import PeriodicUnitCellFourierBessel
import PeriodicAffineSourceFrequencyIntegral

open Filter MeasureTheory Set
open scoped ENNReal

namespace NavierStokes

set_option maxHeartbeats 1500000 in
/-- Sampling the chart test at a lattice frequency gives the Fourier
    coefficient of its physical representative on the containing cell. -/
theorem affineScalarFourierTest_eq_unitCellFourierCoeff
    {scale : ℝ} (hscale : 0 < scale) (e : Space ≃L[ℝ] Space)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (center corner : Space) {F : Space → ℂ} (hF : Continuous F)
    (hsupport : tsupport F ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)}) (k : WaveVector) :
    affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center F k =
      ((scale ^ 3 : ℝ) : ℂ) * unitCellFourierCoeff corner (fun x => F (scale • e.symm (x - center))) (-k) := by
  let cell : Set Space := {x | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)}
  let pos := affinePosition scale center e
  let G (x : Space) := F (scale • e.symm (x - center))
  have hcell : MeasurableSet cell := MeasurableSet.univ_pi' fun _ => measurableSet_Ioc
  have hG : Continuous G := hF.comp (continuous_const.smul
    (e.symm.continuous.comp (continuous_id.sub continuous_const)))
  have hGpos (y : Space) : G (pos y) = F y := by
    dsimp only [G, pos, affinePosition]
    simp [smul_smul, hscale.ne']
  have hcont : Continuous (fun x => G x * modeCharacter k x) :=
    hG.mul (smooth_modeCharacter k).continuous
  have hzero (y : Space) (hy : y ∉ pos ⁻¹' cell) : G (pos y) * modeCharacter k (pos y) = 0 := by
    rw [hGpos, image_eq_zero_of_notMem_tsupport (fun h => hy (hsupport h)), zero_mul]
  change (∫ y, F y * modeCharacter k (pos y)) = _
  calc
    _ = ∫ y in pos ⁻¹' cell, G (pos y) * modeCharacter k (pos y) := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
      exact integral_congr_ae (Eventually.of_forall fun y =>
        congrArg (fun z => z * modeCharacter k (pos y)) (hGpos y).symm)
    _ = scale ^ 3 • (∫ x in cell, G x * modeCharacter k x) :=
      setIntegral_affinePosition_smul hscale center e hdet hcont hcell
    _ = _ := by
      simp only [unitCellFourierCoeff, neg_neg, Complex.real_smul]
      congr 1
      exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)

set_option maxHeartbeats 6000000 in
/-- Sampling an affine chart test on the physical frequency lattice obeys
    the expected volume bound when its support lies in one physical cell. -/
theorem sum_sq_affineScalarFourierTest_le
    {scale : ℝ} (hscale : 0 < scale) (e : Space ≃L[ℝ] Space)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (center corner : Space) {F : Space → ℂ} (hF : Continuous F)
    (hsupport : tsupport F ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    (K : Finset WaveVector) :
    (∑ k ∈ K, ‖affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center F k‖ ^ 2) ≤
      scale ^ 3 * ∫ y, ‖F y‖ ^ 2 := by
  classical
  let cell : Set Space := {x | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)}
  let pos := affinePosition scale center e
  let inv (x : Space) := scale • e.symm (x - center)
  let G (x : Space) := F (inv x)
  have hcell : MeasurableSet cell := MeasurableSet.univ_pi' fun _ => measurableSet_Ioc
  have hG : Continuous G := hF.comp (continuous_const.smul
    (e.symm.continuous.comp (continuous_id.sub continuous_const)))
  have hinv (y : Space) : inv (pos y) = y := by
    dsimp only [inv, pos, affinePosition]
    simp [smul_smul, hscale.ne']
  have hGpos (y : Space) : G (pos y) = F y := by simp only [G, hinv]
  have hcoeff (k : WaveVector) :
      affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center F k =
        ((scale ^ 3 : ℝ) : ℂ) * unitCellFourierCoeff corner G (-k) :=
    affineScalarFourierTest_eq_unitCellFourierCoeff hscale e hdet center corner hF hsupport k
  have hnorm : (∫ y, ‖F y‖ ^ 2) = scale ^ 3 * ∫ x in cell, ‖G x‖ ^ 2 := by
    have hcont : Continuous (fun x => ‖G x‖ ^ 2) := hG.norm.pow 2
    have hzero (y : Space) (hy : y ∉ pos ⁻¹' cell) : ‖G (pos y)‖ ^ 2 = 0 := by
      rw [hGpos]
      have hyF : y ∉ tsupport F := fun h => hy (hsupport h)
      simp [image_eq_zero_of_notMem_tsupport hyF]
    calc
      _ = ∫ y in pos ⁻¹' cell, ‖G (pos y)‖ ^ 2 := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
        apply integral_congr_ae
        filter_upwards [] with y
        rw [hGpos]
      _ = _ := setIntegral_affinePosition hscale center e hdet hcont hcell
  have hparseval := unitCellFourierCoeff_hasSum_sq hG corner
  have hsample : (∑ k ∈ K, ‖unitCellFourierCoeff corner G (-k)‖ ^ 2) ≤
      ∫ x in cell, ‖G x‖ ^ 2 := by
    have hs := (hparseval.summable.sum_le_tsum (K.image fun k => -k)
      (fun k _ => sq_nonneg ‖unitCellFourierCoeff corner G k‖)).trans_eq hparseval.tsum_eq
    rw [Finset.sum_image (fun _ _ _ _ he => neg_injective he)] at hs
    exact hs
  calc
    _ = scale ^ 6 * ∑ k ∈ K, ‖unitCellFourierCoeff corner G (-k)‖ ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [hcoeff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hscale.le _)]
      ring
    _ ≤ scale ^ 6 * (∫ x in cell, ‖G x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hsample (by positivity)
    _ = _ := by rw [hnorm]; ring

end NavierStokes
