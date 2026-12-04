import AffineSchwartzOrderOneCoordinate
import AffineSobolevDriftDivergence

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)

local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxHeartbeats 5000000 in
/-- Integration by parts for the actual Schwartz transport: its test adjoint
    contains both the reversed transport and the cutoff-divergence term. -/
theorem real_inner_schwartzDriftTransport_adjoint
    (ρ : Fin 3 → 𝓢(V, ℝ)) {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hρ : ∀ i x, |ρ i x| ≤ M) (hdiv : ∀ x, |schwartzDriftDivergence ρ x| ≤ B)
    (f g : 𝓢(V, C³)) :
    ⟪(schwartzDriftTransport ρ f).toLp 2 vol, g.toLp 2 vol⟫_ℝ =
      -⟪f.toLp 2 vol, (schwartzDriftTransport ρ g).toLp 2 vol⟫_ℝ -
       ⟪f.toLp 2 vol, schwartzRealL2Multiplier (schwartzDriftDivergence ρ) (g.toLp 2 vol)⟫_ℝ := by
  let zf := @schwartzOrderOneCoordinate C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³) f
  let zg := @schwartzOrderOneCoordinate C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³) g
  have hf : RepresentsFourierSobolev 1 (f.toLp 2 vol) zf :=
    @schwartz_represents_orderOneBesselCoordinate C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³) f
  have hg : RepresentsFourierSobolev 1 (g.toLp 2 vol) zg :=
    @schwartz_represents_orderOneBesselCoordinate C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³) g
  let T := physicalBesselSchwartzDrift 1 le_rfl ρ
  let D := schwartzRealL2Multiplier (schwartzDriftDivergence ρ)
  have hwork := real_inner_besselSchwartzDrift_schwartz (σ := 1) le_rfl ρ hM hB
    hρ hdiv (f.toLp 2 vol) g hg
  have hweak := besselSchwartzDrift_eq_snapshot_physical (σ := 1) le_rfl ρ hM hB
    hρ hdiv hf
  have hpair := @inner_eq_of_opposite_fourierSobolevCoordinates C³ _ _ _
    (IsScalarTower.restrictScalars ℝ ℂ C³) _ _ _ _ _ hg
    (represents_negativeBesselSnapshot 1 zero_le_one (T zf))
  rw [hweak, hpair] at hwork
  have hfT : T zf = (schwartzDriftTransport ρ f).toLp 2 vol :=
    physicalBesselSchwartzDrift_apply_schwartz le_rfl ρ f hf
  have hgT : T zg = (schwartzDriftTransport ρ g).toLp 2 vol :=
    physicalBesselSchwartzDrift_apply_schwartz le_rfl ρ g hg
  have hD : D (g.toLp 2 vol) =
      (schwartzCoefficientMul (schwartzDriftDivergence ρ) g).toLp 2 vol :=
    schwartzRealL2Multiplier_schwartz _ _
  have htest : (schwartzDriftTestAdjoint ρ g).toLp 2 vol = -T zg - D (g.toLp 2 vol) := by
    change (SchwartzMap.toLpCLM ℝ C³ 2 vol)
      (-schwartzDriftTransport ρ g - schwartzCoefficientMul (schwartzDriftDivergence ρ) g) = _
    rw [map_sub, map_neg]
    change -(schwartzDriftTransport ρ g).toLp 2 vol -
      (schwartzCoefficientMul (schwartzDriftDivergence ρ) g).toLp 2 vol = _
    rw [← hgT, ← hD]
  rw [htest, inner_sub_right, inner_neg_right, Complex.sub_re, Complex.neg_re] at hwork
  change (⟪(schwartzDriftTransport ρ f).toLp 2 vol, g.toLp 2 vol⟫_ℂ).re =
    -(⟪f.toLp 2 vol, (schwartzDriftTransport ρ g).toLp 2 vol⟫_ℂ).re -
      (⟪f.toLp 2 vol, D (g.toLp 2 vol)⟫_ℂ).re
  rw [← hfT, ← hgT]
  exact hwork

end NavierStokes
