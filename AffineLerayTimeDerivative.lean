import AffineLerayNormalCoordinate
import AffineMatrixMetricCancellation
import RootAffinePressureMetric

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
local notation "MatrixMap" => (C³ →L[ℂ] C³)
local notation "PacketOperator" => (Packet →L[ℝ] Packet)
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet

private theorem affineLerayNormalCoordinate_tendsto {X : Type*} {l : Filter X}
    {D : X → C³ ≃L[ℂ] C³} {E : C³ ≃L[ℂ] C³}
    (hI : Tendsto (fun t => (D t).symm.toContinuousLinearMap) l (𝓝 E.symm.toContinuousLinearMap))
    (hM : Tendsto (fun t => affineLerayMetricCoordinate (D t)) l (𝓝 (affineLerayMetricCoordinate E))) :
    Tendsto (fun t => affineLerayNormalCoordinate (D t)) l (𝓝 (affineLerayNormalCoordinate E)) := by
  let e := affineLerayMetricCoordinate E
  let n := affineLerayNormalCoordinate E
  have hDelta : Tendsto (fun t => ‖e - affineLerayMetricCoordinate (D t)‖) l (𝓝 0) := by
    simpa only [e, sub_self, norm_zero] using ((tendsto_const_nhds (x := e)).sub hM).norm
  have hBound : Tendsto (fun t => ‖(D t).symm.toContinuousLinearMap‖ ^ 2 *
      ‖e - affineLerayMetricCoordinate (D t)‖ * ‖n‖) l (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using ((hI.norm.pow 2).mul hDelta).mul (tendsto_const_nhds (x := ‖n‖))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hBound
  refine Eventually.of_forall fun t => ?_
  rw [affineLerayNormalCoordinate_sub]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (norm_affineLerayNormalCoordinate_le (D t)) (norm_nonneg _))) (norm_nonneg _))

private theorem hasDerivWithinAt_of_metric_variation
    {A : Type*} [NormedRing A] [NormedSpace ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    {J : Set ℝ} {τ : ℝ} {N M P : ℝ → A} {M' : A}
    (hN : ContinuousWithinAt N J τ) (hM : HasDerivWithinAt M M' J τ)
    (hVariation : ∀ t, P t - P τ = N t * (M τ - M t) * P τ) :
    HasDerivWithinAt P (N τ * (-M') * P τ) J τ := by
  have hN' : Tendsto N (𝓝[J \ {τ}] τ) (𝓝 (N τ)) := hN.mono_left (nhdsWithin_mono τ diff_subset)
  have hSlope : Tendsto (slope (fun t => -M t) τ) (𝓝[J \ {τ}] τ) (𝓝 (-M')) :=
    hasDerivWithinAt_iff_tendsto_slope.mp hM.neg
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  refine ((hN'.mul hSlope).mul (tendsto_const_nhds (x := P τ))).congr ?_
  intro t
  have hNeg : -M t - -M τ = M τ - M t := by abel
  simp only [slope_def_module, hVariation t, hNeg, mul_smul_comm, smul_mul_assoc]

set_option maxHeartbeats 650000 in
/-- At fixed Fourier coordinates only the raised metric contributes to
    the time derivative of the affine Leray multiplier. -/
theorem hasDerivWithinAt_affineBesselLerayCoordinate
    {J : Set ℝ} {τ : ℝ} {D : ℝ → C³ ≃L[ℂ] C³} {M' : PacketOperator}
    (hI : ContinuousWithinAt (fun t => (D t).symm.toContinuousLinearMap) J τ)
    (hM : HasDerivWithinAt (fun t => affineLerayMetricCoordinate (D t)) M' J τ) :
    HasDerivWithinAt (fun t => affineBesselLerayCoordinate (D t))
      (affineLerayNormalCoordinate (D τ) * (-M') * affineBesselLerayCoordinate (D τ)) J τ := by
  let N (t : ℝ) := affineLerayNormalCoordinate (D t)
  let M (t : ℝ) := affineLerayMetricCoordinate (D t)
  let P (t : ℝ) := affineBesselLerayCoordinate (D t)
  have hN : ContinuousWithinAt N J τ :=
    affineLerayNormalCoordinate_tendsto (l := 𝓝[J] τ) (D := D) (E := D τ) hI hM.continuousWithinAt
  change HasDerivWithinAt P (N τ * (-M') * P τ) J τ
  exact hasDerivWithinAt_of_metric_variation (A := PacketOperator) (J := J) (τ := τ)
    (N := N) (M := M) (P := P) (M' := M') hN hM (fun t => affineBesselLerayCoordinate_sub (D t) (D τ))

private noncomputable def fourierConjugate : PacketOperator →L[ℝ] PacketOperator :=
  let T := (Lp.fourierTransformₗᵢ V C³).toContinuousLinearEquiv.restrictScalars ℝ
  ContinuousLinearMap.mulLeftRight ℝ PacketOperator T.symm.toContinuousLinearMap T.toContinuousLinearMap

/-- The time derivative of the affine Leray projection in physical packet
    coordinates, with the time derivative of its metric as input. -/
noncomputable def affinePhysicalLerayMetricDerivative (D : C³ ≃L[ℂ] C³)
    (M' : PacketOperator) : PacketOperator :=
  fourierConjugate (affineLerayNormalCoordinate D * (-M') * affineBesselLerayCoordinate D)

theorem fourier_affinePhysicalLerayMetricDerivative (D : C³ ≃L[ℂ] C³)
    (M' : PacketOperator) (u : Packet) :
    𝓕 (affinePhysicalLerayMetricDerivative D M' u) =
      affineLerayNormalCoordinate D (-(M' (affineBesselLerayCoordinate D (𝓕 u)))) := by
  change (Lp.fourierTransformₗᵢ V C³) ((Lp.fourierTransformₗᵢ V C³).symm _) = _
  exact (Lp.fourierTransformₗᵢ V C³).apply_symm_apply _

theorem hasDerivWithinAt_affinePhysicalLeray
    {J : Set ℝ} {τ : ℝ} {D : ℝ → C³ ≃L[ℂ] C³} {M' : PacketOperator}
    (hI : ContinuousWithinAt (fun t => (D t).symm.toContinuousLinearMap) J τ)
    (hM : HasDerivWithinAt (fun t => affineLerayMetricCoordinate (D t)) M' J τ) :
    HasDerivWithinAt (fun t => affinePhysicalLeray (D t))
      (affinePhysicalLerayMetricDerivative (D τ) M') J τ := by
  exact fourierConjugate.hasFDerivAt.comp_hasDerivWithinAt τ (hasDerivWithinAt_affineBesselLerayCoordinate hI hM)

/-- The moving affine frame supplies the derivative of its raised
    metric by differentiating the two inverse-frame factors. -/
noncomputable def affineFrameLerayMetricDerivative (F : Space ≃L[ℝ] Space) (F' : Space →L[ℝ] Space) :
    PacketOperator :=
  let G := F.symm.toContinuousLinearMap
  let G' := -(G.comp (F'.comp G))
  affineMatrixLpLift (complexAffineOperator (G'.comp (spatialTranspose G) + G.comp (spatialTranspose G')))

theorem hasDerivWithinAt_affineFrameLerayMetricCoordinate
    {J : Set ℝ} {τ : ℝ} {F : ℝ → Space ≃L[ℝ] Space} {F' : Space →L[ℝ] Space}
    (hF : HasDerivWithinAt (fun t => (F t).toContinuousLinearMap) F' J τ) :
    HasDerivWithinAt (fun t => affineLerayMetricCoordinate (affineFrameInverseTranspose (F t)))
      (affineFrameLerayMetricDerivative (F τ) F') J τ := by
  let G := (F τ).symm.toContinuousLinearMap
  let G' := -(G.comp (F'.comp G))
  have hG : HasDerivWithinAt (fun t => (F t).symm.toContinuousLinearMap) G' J τ :=
    affineFrame_symm_hasDerivWithinAt hF
  have hTranspose := spatialTranspose.hasFDerivAt.comp_hasDerivWithinAt τ hG
  have hSharp := hG.clm_comp hTranspose
  have h := (affineMatrixLpLift.comp complexAffineOperator).hasFDerivAt.comp_hasDerivWithinAt τ hSharp
  change HasDerivWithinAt (fun t => affineMatrixLpLift (complexAffineOperator (affineSharp (F t))))
    (affineFrameLerayMetricDerivative (F τ) F') J τ at h
  simpa only [affineLerayMetricCoordinate, affineFramePressureMetric_eq_complexAffineOperator] using h

theorem hasDerivWithinAt_affineFramePhysicalLeray
    {J : Set ℝ} {τ : ℝ} {F : ℝ → Space ≃L[ℝ] Space} {F' : Space →L[ℝ] Space}
    (hF : HasDerivWithinAt (fun t => (F t).toContinuousLinearMap) F' J τ) :
    HasDerivWithinAt (fun t => affinePhysicalLeray (affineFrameInverseTranspose (F t)))
      (affinePhysicalLerayMetricDerivative (affineFrameInverseTranspose (F τ))
        (affineFrameLerayMetricDerivative (F τ) F')) J τ := by
  apply hasDerivWithinAt_affinePhysicalLeray _ (hasDerivWithinAt_affineFrameLerayMetricCoordinate hF)
  change ContinuousWithinAt (fun t => complexAffineOperator (spatialTranspose (F t).toContinuousLinearMap)) J τ
  exact (complexAffineOperator.comp spatialTranspose).continuous.continuousAt.comp_continuousWithinAt
    hF.continuousWithinAt

set_option maxHeartbeats 650000 in
/-- The exact affine Leray derivative is continuous in operator norm
    along a continuous frame, inverse frame and metric derivative. -/
theorem continuous_affinePhysicalLerayMetricDerivative {X : Type*} [TopologicalSpace X]
    {D : X → C³ ≃L[ℂ] C³} (hD : Continuous fun t => (D t).toContinuousLinearMap)
    (hDi : Continuous fun t => (D t).symm.toContinuousLinearMap)
    {dM : X → PacketOperator} (hM' : Continuous dM) :
    Continuous (fun t => affinePhysicalLerayMetricDerivative (D t) (dM t)) := by
  have hMetric : Continuous (fun t => affineLerayMetricCoordinate (D t)) :=
    affineMatrixLpLift.continuous.comp ((ContinuousLinearMap.adjoint.continuous.comp hD).clm_comp hD)
  have hN : Continuous (fun t => affineLerayNormalCoordinate (D t)) :=
    continuous_iff_continuousAt.mpr fun x => affineLerayNormalCoordinate_tendsto (hDi.tendsto x) (hMetric.tendsto x)
  exact fourierConjugate.continuous.comp ((hN.mul hM'.neg).mul (continuous_affineBesselLerayCoordinate hD hDi))

set_option maxHeartbeats 650000 in
/-- For a differentiable affine gauge with continuous derivative, the
    moving-frame correction to Leray is continuous in operator norm. -/
theorem continuous_affineFramePhysicalLerayDerivative {X : Type*} [TopologicalSpace X]
    {F : X → Space ≃L[ℝ] Space} {F' : X → Space →L[ℝ] Space}
    (hF : Continuous fun t => (F t).toContinuousLinearMap)
    (hFi : Continuous fun t => (F t).symm.toContinuousLinearMap)
    (hF' : Continuous F') :
    Continuous (fun t => affinePhysicalLerayMetricDerivative (affineFrameInverseTranspose (F t))
      (affineFrameLerayMetricDerivative (F t) (F' t))) := by
  let inv (t : X) := (F t).symm.toContinuousLinearMap
  let inv' (t : X) := -((inv t).comp ((F' t).comp (inv t)))
  have hInv' : Continuous inv' := (hFi.clm_comp (hF'.clm_comp hFi)).neg
  have hD : Continuous (fun t => (affineFrameInverseTranspose (F t)).toContinuousLinearMap) :=
    (complexAffineOperator.comp spatialTranspose).continuous.comp hFi
  have hDi : Continuous (fun t => (affineFrameInverseTranspose (F t)).symm.toContinuousLinearMap) :=
    (complexAffineOperator.comp spatialTranspose).continuous.comp hF
  have hM' : Continuous (fun t => affineFrameLerayMetricDerivative (F t) (F' t)) :=
    (affineMatrixLpLift.comp complexAffineOperator).continuous.comp
      ((hInv'.clm_comp (spatialTranspose.continuous.comp hFi)).add
        (hFi.clm_comp (spatialTranspose.continuous.comp hInv')))
  exact continuous_affinePhysicalLerayMetricDerivative hD hDi hM'

#print axioms hasDerivWithinAt_affineBesselLerayCoordinate
#print axioms hasDerivWithinAt_affineFramePhysicalLeray
#print axioms continuous_affinePhysicalLerayMetricDerivative
#print axioms continuous_affineFramePhysicalLerayDerivative

end NavierStokes
