import AffineCoreQuadraticResidual

open MeasureTheory

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol

private theorem velocityPressureStressL1_smul_left_real
    (c : ℝ) (u v : Packet) :
    velocityPressureStressL1 (c • u) v = c • velocityPressureStressL1 u v := by
  apply Lp.ext
  filter_upwards [coeFn_velocityPressureStressL1 (c • u) v, coeFn_velocityPressureStressL1 u v,
    Lp.coeFn_smul c u, Lp.coeFn_smul c (velocityPressureStressL1 u v)] with x hleft hright hu hs
  rw [hleft, hs, Pi.smul_apply, hright, hu, Pi.smul_apply]
  apply PiLp.ext
  intro i
  change ((c : ℂ) * u x i.1) * v x i.2 = (c : ℂ) * (u x i.1 * v x i.2)
  ring

private theorem velocityPressureStressL1_smul_right_real
    (c : ℝ) (u v : Packet) :
    velocityPressureStressL1 u (c • v) = c • velocityPressureStressL1 u v := by
  apply Lp.ext
  filter_upwards [coeFn_velocityPressureStressL1 u (c • v), coeFn_velocityPressureStressL1 u v,
    Lp.coeFn_smul c v, Lp.coeFn_smul c (velocityPressureStressL1 u v)] with x hleft hright hv hs
  rw [hleft, hs, Pi.smul_apply, hright, hv, Pi.smul_apply]
  apply PiLp.ext
  intro i
  change u x i.1 * ((c : ℂ) * v x i.2) = (c : ℂ) * (u x i.1 * v x i.2)
  ring

private theorem affineBesselConvectionL1_smul_left_real
    (G : C³ ≃L[ℂ] C³) (gInv : C³ →L[ℂ] C³) (c : ℝ) (u v : Packet) :
    affineBesselConvectionL1 G gInv (c • u) v = c • affineBesselConvectionL1 G gInv u v := by
  simp only [affineBesselConvectionL1, velocityPressureStressL1_smul_left_real, map_smul]

private theorem affineBesselConvectionL1_smul_right_real
    (G : C³ ≃L[ℂ] C³) (gInv : C³ →L[ℂ] C³) (c : ℝ) (u v : Packet) :
    affineBesselConvectionL1 G gInv u (c • v) = c • affineBesselConvectionL1 G gInv u v := by
  letI : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ _
  have hraise : gInv.compLpL 2 vol (c • v) = c • gInv.compLpL 2 vol v :=
    ((gInv.compLpL 2 vol).restrictScalars ℝ).map_smul c v
  simp only [affineBesselConvectionL1, hraise, velocityPressureStressL1_smul_right_real, map_smul]

private noncomputable def affineBesselConvectionRight
    (G : C³ ≃L[ℂ] C³) (gInv : C³ →L[ℂ] C³) (u : Packet) : Packet →L[ℝ] Packet := by
  let L : Packet →ₗ[ℝ] Packet :=
    { toFun := affineBesselConvectionL1 G gInv u
      map_add' := affineBesselConvectionL1_add_right G gInv u
      map_smul' := fun c v => affineBesselConvectionL1_smul_right_real G gInv c u v }
  refine L.mkContinuous (affineBesselConvectionL1Bound G gInv * ‖u‖) ?_
  intro v
  change ‖affineBesselConvectionL1 G gInv u v‖ ≤ _
  simpa only [mul_assoc] using norm_affineBesselConvectionL1_le G gInv u v

/-- Affine projected convection is a bounded real-bilinear map on the
    packet space, with the explicit frame and metric bound. -/
noncomputable def affineBesselConvectionBilinear
    (G : C³ ≃L[ℂ] C³) (gInv : C³ →L[ℂ] C³) : Packet →L[ℝ] Packet →L[ℝ] Packet := by
  let L : Packet →ₗ[ℝ] Packet →L[ℝ] Packet :=
    { toFun := affineBesselConvectionRight G gInv
      map_add' := by
        intro u v
        apply ContinuousLinearMap.ext
        intro w
        change affineBesselConvectionL1 G gInv (u + v) w =
          affineBesselConvectionL1 G gInv u w + affineBesselConvectionL1 G gInv v w
        exact affineBesselConvectionL1_add_left G gInv u v w
      map_smul' := by
        intro c u
        apply ContinuousLinearMap.ext
        intro v
        change affineBesselConvectionL1 G gInv (c • u) v = c • affineBesselConvectionL1 G gInv u v
        exact affineBesselConvectionL1_smul_left_real G gInv c u v }
  refine L.mkContinuous (affineBesselConvectionL1Bound G gInv) ?_
  intro u
  change ‖affineBesselConvectionRight G gInv u‖ ≤ affineBesselConvectionL1Bound G gInv * ‖u‖
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (affineBesselConvectionL1Bound_nonneg G gInv) (norm_nonneg u))
  intro v
  change ‖affineBesselConvectionL1 G gInv u v‖ ≤ _
  simpa only [mul_assoc] using norm_affineBesselConvectionL1_le G gInv u v

theorem affineBesselConvectionBilinear_apply
    (G : C³ ≃L[ℂ] C³) (gInv : C³ →L[ℂ] C³) (u v : Packet) :
    affineBesselConvectionBilinear G gInv u v = affineBesselConvectionL1 G gInv u v := rfl

theorem norm_affineBesselConvectionBilinear_le
    (G : C³ ≃L[ℂ] C³) (gInv : C³ →L[ℂ] C³) :
    ‖affineBesselConvectionBilinear G gInv‖ ≤ affineBesselConvectionL1Bound G gInv := by
  apply ContinuousLinearMap.opNorm_le_bound _ (affineBesselConvectionL1Bound_nonneg G gInv)
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (affineBesselConvectionL1Bound_nonneg G gInv) (norm_nonneg u))
  intro v
  rw [affineBesselConvectionBilinear_apply]
  simpa only [mul_assoc] using norm_affineBesselConvectionL1_le G gInv u v

end NavierStokes
