import PeriodicRecordedAffineAnnularLerayDefect

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "ScalarPacket" => Lp ℂ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

private theorem norm_sq_le_squaredSpeed (v : Space) : ‖v‖ ^ 2 ≤ squaredSpeed v := by
  have h : ‖v‖ ≤ Real.sqrt (squaredSpeed v) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg (squaredSpeed v))).mpr
    intro i
    rw [Real.norm_eq_abs]
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [sq_abs, Real.sq_sqrt (squaredSpeed_nonneg v)]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (Real.sq_sqrt (squaredSpeed_nonneg v))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem norm_cutoffDerivativeScalarPacket_le_cellEnergy
    {v : Space → Space} (hv : Continuous v)
    {scale : ℝ} (hscale : 0 < scale) (center corner : Space) (F : Space ≃L[ℝ] Space)
    (hdet : LinearMap.det F.toLinearEquiv.toLinearMap = 1)
    (χ : V → ℝ) (hχ : ContDiff ℝ 1 χ) {A : ℝ} (hA : 0 ≤ A)
    (hDeriv : ∀ x : Space, ‖fderiv ℝ (χ ∘ chart.symm) x‖ ≤ A)
    (hCell : tsupport (χ ∘ chart.symm) ⊆ affinePosition scale center F ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    (d : ScalarPacket) (hd : ∀ᵐ y ∂vol, d y = (fderiv ℝ (χ ∘ chart.symm) (chart y)
      (scale⁻¹ • F.symm (v (affinePosition scale center F (chart y)))) : ℂ)) :
    ‖d‖ ≤ A * ‖F.symm.toContinuousLinearMap‖ * Real.sqrt (scale * cellEnergy corner v) := by
  let L := F.symm.toContinuousLinearMap
  let pos := affinePosition scale center F
  let cell : Set Space := {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)}
  let pull (x : Space) := scale • F.symm (x - center)
  let z (y : Space) := fderiv ℝ (χ ∘ chart.symm) y (scale⁻¹ • L (v (pos y)))
  let sq (y : Space) := |z y| ^ 2
  let C := A * ‖L‖
  have hC : 0 ≤ C := mul_nonneg hA (norm_nonneg _)
  have hpos : Continuous pos := (F.continuous.const_smul scale⁻¹).add continuous_const
  have hz : Continuous z := ((hχ.comp chart.symm.contDiff).continuous_fderiv one_ne_zero).clm_apply
    ((L.continuous.comp (hv.comp hpos)).const_smul scale⁻¹)
  have hsq : Continuous sq := hz.abs.pow 2
  have hSupp : tsupport sq ⊆ tsupport (χ ∘ chart.symm) := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro y hy
    by_contra hn
    have hzero : fderiv ℝ (χ ∘ chart.symm) y = 0 := fderiv_of_notMem_tsupport ℝ hn
    exact hy (by simp [sq, z, hzero])
  have hback (x : Space) : pos (pull x) = x := by
    simp [pos, pull, affinePosition, smul_smul, hscale.ne']
  have hchart : MeasurePreserving (chart : V → Space) vol volume := PiLp.volume_preserving_ofLp (Fin 3)
  have hLp : ‖d‖ ^ 2 = ∫ y : Space, sq y := by
    rw [← integral_sq_norm_lp_eq, ← hchart.integral_comp chart.toHomeomorph.measurableEmbedding]
    apply integral_congr_ae
    exact hd.mono fun y hy => by
      change d y = (z (chart y) : ℂ) at hy
      change ‖d y‖ ^ 2 = |z (chart y)| ^ 2
      rw [hy, Complex.norm_real, Real.norm_eq_abs]
  have hJac : (∫ x in cell, sq (pull x)) = scale⁻¹ ^ 3 * ‖d‖ ^ 2 := by
    rw [hLp]
    exact integral_unitCell_affinePullback_eq_invCube hscale F hdet center corner hsq (hSupp.trans hCell)
  have hsub : cell ⊆ periodicCell corner := fun _ hx =>
    ⟨fun i => (hx i).1.le, fun i => (hx i).2⟩
  have hPoint (x : Space) : sq (pull x) ≤ (scale⁻¹ * C) ^ 2 * squaredSpeed (v x) := by
    have hzpoint : |z (pull x)| ≤ scale⁻¹ * C * ‖v x‖ := by
      change ‖fderiv ℝ (χ ∘ chart.symm) (pull x) (scale⁻¹ • L (v (pos (pull x))))‖ ≤ _
      rw [hback]
      calc
        _ ≤ ‖fderiv ℝ (χ ∘ chart.symm) (pull x)‖ * ‖scale⁻¹ • L (v x)‖ :=
          (fderiv ℝ (χ ∘ chart.symm) (pull x)).le_opNorm _
        _ ≤ A * (scale⁻¹ * (‖L‖ * ‖v x‖)) := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hscale.le)]
          exact mul_le_mul (hDeriv _) (mul_le_mul_of_nonneg_left (L.le_opNorm _) (by positivity))
            (by positivity) hA
        _ = _ := by dsimp only [C]; ring
    refine (pow_le_pow_left₀ (abs_nonneg _) hzpoint 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (norm_sq_le_squaredSpeed _) (sq_nonneg _)
  have hpull : Continuous pull := (F.symm.continuous.comp (continuous_id.sub continuous_const)).const_smul scale
  have hEnergy : Continuous (fun x => squaredSpeed (v x)) := smooth_squaredSpeed.continuous.comp hv
  have hInt := cell_integrable (hEnergy.const_mul ((scale⁻¹ * C) ^ 2)) corner
  have hBound : (∫ x in cell, sq (pull x)) ≤ (scale⁻¹ * C) ^ 2 * cellEnergy corner v := by
    calc
      _ ≤ ∫ x in cell, (scale⁻¹ * C) ^ 2 * squaredSpeed (v x) :=
        integral_mono ((cell_integrable (hsq.comp hpull) corner).mono_set hsub)
          (hInt.mono_set hsub) hPoint
      _ ≤ ∫ x in periodicCell corner, (scale⁻¹ * C) ^ 2 * squaredSpeed (v x) :=
        setIntegral_mono_set hInt (Eventually.of_forall fun x =>
          mul_nonneg (sq_nonneg _) (squaredSpeed_nonneg _)) (Eventually.of_forall hsub)
      _ = _ := integral_const_mul _ _
  rw [hJac] at hBound
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (Real.sqrt_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hscale.le (cellEnergy_nonneg corner v))]
  have hPow : scale ^ 3 * scale⁻¹ ^ 3 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hscale.ne', one_pow]
  calc
    ‖d‖ ^ 2 = scale ^ 3 * (scale⁻¹ ^ 3 * ‖d‖ ^ 2) := by rw [← mul_assoc, hPow, one_mul]
    _ ≤ scale ^ 3 * ((scale⁻¹ * C) ^ 2 * cellEnergy corner v) :=
      mul_le_mul_of_nonneg_left hBound (by positivity)
    _ = C ^ 2 * (scale * cellEnergy corner v) := by field_simp [hscale.ne']

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1700000 in
/-- For the recorded annular cutoff state, the same-band Leray defect costs one
    derivative of the cutoff, with the normalized cell energy of the actual
    preprojected velocity. -/
theorem norm_bandProjection_sub_affinePhysicalLeray_le_periodicTerminalAnnular_cutoff
    {K : Set V} (hK : MeasurableSet K) {r : ℝ} (hr : 0 < r) (hFloor : ∀ ξ ∈ K, r ≤ ‖ξ‖)
    {w : Space → Space} (hw : SmoothPeriodicSolenoidal w) (O : Finset WaveVector)
    {scale : ℝ} (hscale : 0 < scale) (center corner : Space) (F : Space ≃L[ℝ] Space)
    (hdet : LinearMap.det F.toLinearEquiv.toLinearMap = 1)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) {A : ℝ} (hA : 0 ≤ A)
    (hDeriv : ∀ x : Space, ‖fderiv ℝ (χ ∘ chart.symm) x‖ ≤ A)
    (hCell : tsupport (χ ∘ chart.symm) ⊆ affinePosition scale center F ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)}) (U : Packet)
    (hU : ∀ᵐ y ∂vol, U y = complexAffineVelocity (χ y • (scale⁻¹ •
      spatialTranspose F.toContinuousLinearMap (periodicTerminalAnnularVelocity O w
        (affinePosition scale center F (chart y)))))) :
    letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    let D := affineFrameInverseTranspose F
    ‖P U - affinePhysicalLeray D (P U)‖ ≤
     (‖D.symm.toContinuousLinearMap‖ ^ 2 / ((2 * Real.pi) * r)) *
       (A * ‖F.symm.toContinuousLinearMap‖ *
         Real.sqrt (scale * cellEnergy corner (periodicTerminalAnnularVelocity O w))) := by
  letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK).completeSpace_coe
  intro P D
  obtain ⟨d, hd, hFourier⟩ := exists_metricDivergence_of_periodicTerminalAnnular_cutoff
    hw O hscale center F χ hχ hc U hU
  have hBound := norm_cutoffDerivativeScalarPacket_le_cellEnergy
    (smooth_periodicTerminalAnnularVelocity O w).continuous hscale center corner F hdet χ
      (hχ.of_le (by simp)) hA hDeriv hCell d hd
  exact (norm_bandProjection_sub_affinePhysicalLeray_le_metricDivergence hK hr hFloor D U d hFourier).trans
    (mul_le_mul_of_nonneg_left hBound (by positivity))

#print axioms norm_bandProjection_sub_affinePhysicalLeray_le_periodicTerminalAnnular_cutoff

end NavierStokes
