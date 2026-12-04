import AffineIntegrableStress
import AffineAnnularEnergyTest

/-!
# Quadratic residuals on the outer core annulus

The raised second velocity supplies the flux matrix. An integrable
stress gives the order-minus-three divergence, and a compact annular
cutoff recovers the Sobolev order of the core equation.
-/

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol

/-- The projected divergence of the tensor product with its second
    factor raised by the inverse metric. -/
noncomputable def affineBesselConvectionL1 (G : C³ ≃L[ℂ] C³) (gInv : C³ →L[ℂ] C³)
    (u v : Packet) : Packet :=
  affineBesselStressDivergenceL1 G (velocityPressureStressL1 u (gInv.compLpL 2 vol v))

theorem affineBesselConvectionL1_add_left (G : C³ ≃L[ℂ] C³) (gInv : C³ →L[ℂ] C³)
    (u w v : Packet) :
    affineBesselConvectionL1 G gInv (u + w) v =
      affineBesselConvectionL1 G gInv u v + affineBesselConvectionL1 G gInv w v := by
  simp only [affineBesselConvectionL1, velocityPressureStressL1_add_left, map_add]

theorem affineBesselConvectionL1_add_right (G : C³ ≃L[ℂ] C³) (gInv : C³ →L[ℂ] C³)
    (u v z : Packet) :
    affineBesselConvectionL1 G gInv u (v + z) =
      affineBesselConvectionL1 G gInv u v + affineBesselConvectionL1 G gInv u z := by
  simp only [affineBesselConvectionL1, map_add, velocityPressureStressL1_add_right]

noncomputable def affineBesselConvectionL1Bound (G : C³ ≃L[ℂ] C³) (gInv : C³ →L[ℂ] C³) : ℝ :=
  (‖G.symm.toContinuousLinearMap‖ * ‖G.toContinuousLinearMap‖ *
    (3 * ((2 * Real.pi) * inverseBesselWeightTwoNorm))) * ‖gInv‖

theorem affineBesselConvectionL1Bound_nonneg (G : C³ ≃L[ℂ] C³) (gInv : C³ →L[ℂ] C³) :
    0 ≤ affineBesselConvectionL1Bound G gInv := by
  unfold affineBesselConvectionL1Bound inverseBesselWeightTwoNorm
  positivity

theorem norm_affineBesselConvectionL1_le (G : C³ ≃L[ℂ] C³) (gInv : C³ →L[ℂ] C³) (u v : Packet) :
    ‖affineBesselConvectionL1 G gInv u v‖ ≤ affineBesselConvectionL1Bound G gInv * (‖u‖ * ‖v‖) := by
  let C := ‖G.symm.toContinuousLinearMap‖ * ‖G.toContinuousLinearMap‖ *
    (3 * ((2 * Real.pi) * inverseBesselWeightTwoNorm))
  have hC : 0 ≤ C := by dsimp [C, inverseBesselWeightTwoNorm]; positivity
  have hv : ‖gInv.compLpL 2 vol v‖ ≤ ‖gInv‖ * ‖v‖ :=
    (gInv.compLpL 2 vol).le_of_opNorm_le gInv.norm_compLpL_le v
  calc
    _ ≤ C * ‖velocityPressureStressL1 u (gInv.compLpL 2 vol v)‖ :=
      norm_affineBesselStressDivergenceL1_apply_le G _
    _ ≤ C * (‖u‖ * (‖gInv‖ * ‖v‖)) :=
      mul_le_mul_of_nonneg_left ((norm_velocityPressureStressL1_le _ _).trans
        (mul_le_mul_of_nonneg_left hv (norm_nonneg u))) hC
    _ = _ := by unfold affineBesselConvectionL1Bound; dsimp only [C]; ring

/-- Projected convection is continuous in both velocity fields and in
    the metric and frame maps. -/
theorem continuous_affineBesselConvectionL1 {X : Type*} [TopologicalSpace X]
    {G : X → C³ ≃L[ℂ] C³}
    (hG : Continuous fun t => (G t).toContinuousLinearMap)
    (hGi : Continuous fun t => (G t).symm.toContinuousLinearMap)
    {gInv : X → C³ →L[ℂ] C³} (hgInv : Continuous gInv)
    {u v : X → Packet} (hu : Continuous u) (hv : Continuous v) :
    Continuous fun t => affineBesselConvectionL1 (G t) (gInv t) (u t) (v t) := by
  have hraise : Continuous fun t => (gInv t).compLpL 2 vol (v t) :=
    ((continuous_affineCoefficientLpLift (F := C³)).comp hgInv).clm_apply hv
  exact continuous_affineBesselStressDivergenceL1_apply hG hGi
    (continuous_velocityPressureStressL1.comp (hu.prodMk hraise))

/-- An outer annular cutoff gives the fixed-band bilinear estimate
    after any bounded inner operator on order minus three. -/
theorem exists_annularCoreBilinearBound {B : Set V} (hB : IsCompact B) (σ : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ (p : 𝓢(V, ℂ)), (∀ ξ ∉ B, p ξ = 0) →
      ∃ A : Packet →L[ℝ] Packet,
        (∀ z : Packet, (A z : V → C³) =ᵐ[vol]
          fun ξ => ((annularSobolevWeight (3 - σ) ξ : ℂ) * p ξ) • z ξ) ∧
        ∀ (G : C³ ≃L[ℂ] C³) (gInv : C³ →L[ℂ] C³) (Q : Packet →L[ℝ] Packet) (u v : Packet),
          ‖A (Q (affineBesselConvectionL1 G gInv u v))‖ ≤
            (C * SchwartzMap.seminorm ℂ 0 0 p * ‖Q‖ * affineBesselConvectionL1Bound G gInv) * (‖u‖ * ‖v‖) := by
  obtain ⟨C, hC, hA⟩ := @exists_annularSobolevReweightOperator C³ _ _
    (IsScalarTower.restrictScalars ℝ ℂ C³) B hB (3 - σ)
  refine ⟨C, hC, fun p hp => ?_⟩
  obtain ⟨A, hb, hrep⟩ := hA p hp
  refine ⟨A, hrep, fun G gInv Q u v => ?_⟩
  let P := SchwartzMap.seminorm ℂ 0 0 p
  have hP : 0 ≤ P := apply_nonneg _ _
  let b := affineBesselConvectionL1 G gInv u v
  calc
    _ ≤ (C * P) * ‖Q b‖ := A.le_of_opNorm_le hb _
    _ ≤ (C * P) * (‖Q‖ * (affineBesselConvectionL1Bound G gInv * (‖u‖ * ‖v‖))) :=
      mul_le_mul_of_nonneg_left ((Q.le_opNorm b).trans
        (mul_le_mul_of_nonneg_left (norm_affineBesselConvectionL1_le G gInv u v) (norm_nonneg Q)))
        (mul_nonneg hC hP)
    _ = _ := by ring

/-- One bound covers the three mixed interactions of a retained field
    with its discarded part. The same formula applies to the annular collar. -/
theorem norm_annularCoreMixedConvection_le
    (G : C³ ≃L[ℂ] C³) (gInv : C³ →L[ℂ] C³) (A Q : Packet →L[ℝ] Packet) (W Z : Packet) :
    let B := affineBesselConvectionL1 G gInv
    ‖A (Q (B W Z + B Z W + B Z Z))‖ ≤
      (‖A‖ * ‖Q‖ * affineBesselConvectionL1Bound G gInv) * ((2 * ‖W‖ + ‖Z‖) * ‖Z‖) := by
  intro B
  let C := affineBesselConvectionL1Bound G gInv
  have hsum : ‖B W Z + B Z W + B Z Z‖ ≤ C * ((2 * ‖W‖ + ‖Z‖) * ‖Z‖) := by
    calc
      _ ≤ (‖B W Z‖ + ‖B Z W‖) + ‖B Z Z‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (C * (‖W‖ * ‖Z‖) + C * (‖Z‖ * ‖W‖)) + C * (‖Z‖ * ‖Z‖) :=
        add_le_add (add_le_add (norm_affineBesselConvectionL1_le G gInv W Z)
          (norm_affineBesselConvectionL1_le G gInv Z W)) (norm_affineBesselConvectionL1_le G gInv Z Z)
      _ = _ := by ring
  calc
    _ ≤ ‖A‖ * ‖Q (B W Z + B Z W + B Z Z)‖ := A.le_opNorm _
    _ ≤ ‖A‖ * (‖Q‖ * (C * ((2 * ‖W‖ + ‖Z‖) * ‖Z‖))) :=
      mul_le_mul_of_nonneg_left ((Q.le_opNorm _).trans (mul_le_mul_of_nonneg_left hsum (norm_nonneg Q)))
        (norm_nonneg A)
    _ = _ := by ring

end NavierStokes
