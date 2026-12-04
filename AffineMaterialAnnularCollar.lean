import PeriodicRecordedAffineWeightedAnnularCoreCommutator

open Filter MeasureTheory
open scoped ENNReal SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
local notation "J₃" => affineMomentumSnapshot

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet

set_option maxHeartbeats 520000 in
theorem affineBesselMetricDiffusion_annularCutoff {σ : ℝ} (hσ : 1 ≤ σ)
    (A : V ≃L[ℝ] V) (p : 𝓢(V, ℂ)) (z : Packet) :
    affineBesselMetricDiffusion σ hσ A (schwartzCutoffL2 p z) =
      schwartzCutoffL2 p (affineBesselMetricDiffusion σ hσ A z) := by
  let L := affineBesselMetricDiffusion σ hσ A
  apply Lp.ext
  filter_upwards [coeFn_affineBesselMetricDiffusion hσ A (schwartzCutoffL2 p z),
    coeFn_schwartzCutoffL2 p (L z), coeFn_schwartzCutoffL2 p z, coeFn_affineBesselMetricDiffusion hσ A z]
    with ξ hLP hPL hP hL
  change L (schwartzCutoffL2 p z) ξ = schwartzCutoffL2 p (L z) ξ
  rw [hLP, hPL, hP, hL]
  apply PiLp.ext
  intro i
  let a := weightedAffineMetricDiffusionSymbol σ A ξ
  change a • (p ξ * z ξ i) = p ξ * (a • z ξ i)
  simp only [Complex.real_smul]
  ring

set_option maxHeartbeats 680000 in
private theorem affineMomentumSnapshot_annularCutoff (p : 𝓢(V, ℂ)) (v : Packet) :
    J₃ (affineAnnularVelocity p v) = schwartzCutoffL2 p (J₃ v) := by
  have h := @RepresentsFourierSobolev.affineAnnularVelocity C³ _ _ _
    (IsScalarTower.restrictScalars ℝ ℂ C³) _ _ _
    (represents_negativeBesselSnapshot 3 (by norm_num) v) p
  exact (represents_negativeBesselSnapshot 3 (by norm_num) (affineAnnularVelocity p v)).unique h

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2900 in
/-- The projected material momentum of the outer collar splits into the
    transition term, the moving affine symbol rate, and the drift commutator. -/
theorem affineCoreMaterialMomentum_annularCollar
    (ν : ℝ) (A : V ≃L[ℝ] V) (T : Packet →L[ℝ] Packet) (p rate : 𝓢(V, ℂ))
    (P : Packet →L[ℝ] Packet) (v w z₁ : Packet) :
    let y := affineAnnularVelocity p w
    let S := (schwartzCutoffL2CLM (F := C³) p).restrictScalars ℝ
    let dy := affineAnnularVelocity p v + affineAnnularVelocity rate w
    let DW := affineCoreMaterialMomentum ν A T v w z₁
    let DC := affineCoreMaterialMomentum ν A T (v - dy) (w - y) (z₁ - S z₁)
    let nonaffine := T (w - y) - (T w - S (T w))
    P DC = P (DW - S DW) - P (J₃ (affineAnnularVelocity rate w)) + P nonaffine := by
  intro y S dy DW DC nonaffine
  let L := affineBesselMetricDiffusion 3 (by norm_num) A
  have hL : L (S z₁) = S (L z₁) :=
    affineBesselMetricDiffusion_annularCutoff (show (1 : ℝ) ≤ 3 by norm_num) A p z₁
  have hJ : J₃ (affineAnnularVelocity p v) = S (J₃ v) := affineMomentumSnapshot_annularCutoff p v
  have hDC : DC = (DW - S DW) - J₃ (affineAnnularVelocity rate w) + nonaffine := by
    change J₃ (v - dy) + T (w - y) - ν • L (z₁ - S z₁) =
      ((J₃ v + T w - ν • L z₁) - S (J₃ v + T w - ν • L z₁)) -
        J₃ (affineAnnularVelocity rate w) + nonaffine
    dsimp only [dy, nonaffine]
    rw [map_sub J₃, map_add J₃, hJ, map_sub L, hL, map_sub S, map_add S, map_smul S, smul_sub]
    abel
  calc
    P DC = P ((DW - S DW) - J₃ (affineAnnularVelocity rate w) + nonaffine) := congrArg P hDC
    _ = P (DW - S DW) - P (J₃ (affineAnnularVelocity rate w)) + P nonaffine :=
      (P.map_add _ _).trans (congrArg (fun z : Packet => z + P nonaffine)
        (P.map_sub (DW - S DW) (J₃ (affineAnnularVelocity rate w))))

set_option maxHeartbeats 950000 in
/-- The two material rates obtained from the moving annular cutoff split
    the full masked momentum exactly. -/
theorem affineCoreMaterialMomentum_annularPartition
    (ν : ℝ) (A : V ≃L[ℝ] V) (T : Packet →L[ℝ] Packet) (p rate : 𝓢(V, ℂ))
    (v w z₁ : Packet) :
    let y := affineAnnularVelocity p w
    let vY := affineAnnularVelocity p v + affineAnnularVelocity rate w
    let zY := schwartzCutoffL2 p z₁
    affineCoreMaterialMomentum ν A T v w z₁ =
      affineCoreMaterialMomentum ν A T vY y zY +
        affineCoreMaterialMomentum ν A T (v - vY) (w - y) (z₁ - zY) := by
  intro y vY zY
  let L := affineBesselMetricDiffusion 3 (by norm_num) A
  change J₃ v + T w - ν • L z₁ =
    (J₃ vY + T y - ν • L zY) + (J₃ (v - vY) + T (w - y) - ν • L (z₁ - zY))
  simp only [map_sub, smul_sub]
  abel

#print axioms affineCoreMaterialMomentum_annularCollar
#print axioms affineCoreMaterialMomentum_annularPartition

end NavierStokes
