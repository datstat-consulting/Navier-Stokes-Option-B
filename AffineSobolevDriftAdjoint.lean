import AffineSchwartzDriftAdjoint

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
/-- The transport adjoint identity extends from Schwartz packets to all
    order-one Sobolev coordinates, retaining the full divergence term. -/
theorem real_inner_physicalBesselSchwartzDrift_adjoint
    (ρ : Fin 3 → 𝓢(V, ℝ)) {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hρ : ∀ i x, |ρ i x| ≤ M) (hdiv : ∀ x, |schwartzDriftDivergence ρ x| ≤ B)
    {u v z w : Packet} (hz : RepresentsFourierSobolev 1 u z)
    (hw : RepresentsFourierSobolev 1 v w) :
    ⟪physicalBesselSchwartzDrift 1 le_rfl ρ z, v⟫_ℝ =
      -⟪u, physicalBesselSchwartzDrift 1 le_rfl ρ w⟫_ℝ -
       ⟪u, schwartzRealL2Multiplier (schwartzDriftDivergence ρ) v⟫_ℝ := by
  let R : Packet →L[ℝ] Packet :=
    @physicalFourierSobolevCLM C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³) 1 zero_le_one
  let T := physicalBesselSchwartzDrift 1 le_rfl ρ
  let D := schwartzRealL2Multiplier (schwartzDriftDivergence ρ)
  have hfirst (g : 𝓢(V, C³)) (x : Packet) :
      ⟪T x, g.toLp 2 vol⟫_ℝ = -⟪R x, (schwartzDriftTransport ρ g).toLp 2 vol⟫_ℝ -
        ⟪R x, D (g.toLp 2 vol)⟫_ℝ := by
    let good : Set Packet := {x | ⟪T x, g.toLp 2 vol⟫_ℝ =
      -⟪R x, (schwartzDriftTransport ρ g).toLp 2 vol⟫_ℝ - ⟪R x, D (g.toLp 2 vol)⟫_ℝ}
    have hclosed : IsClosed good := isClosed_eq (T.continuous.inner continuous_const)
      ((R.continuous.inner continuous_const).neg.sub (R.continuous.inner continuous_const))
    have hsmooth : {x : Packet | ∃ f : 𝓢(V, C³), RepresentsFourierSobolev 1 (f.toLp 2 vol) x} ⊆ good := by
      rintro x ⟨f, hf⟩
      have hR : R x = f.toLp 2 vol := (hf.eq_physical zero_le_one).symm
      have hT : T x = (schwartzDriftTransport ρ f).toLp 2 vol :=
        physicalBesselSchwartzDrift_apply_schwartz le_rfl ρ f hf
      change ⟪T x, g.toLp 2 vol⟫_ℝ = _
      rw [hR, hT]
      exact real_inner_schwartzDriftTransport_adjoint ρ hM hB hρ hdiv f g
    exact closure_minimal hsmooth hclosed (dense_fourierSobolevCoordinates_schwartz (F := C³) 1 x)
  let good : Set Packet := {y | ⟪T z, R y⟫_ℝ = -⟪R z, T y⟫_ℝ - ⟪R z, D (R y)⟫_ℝ}
  have hclosed : IsClosed good := isClosed_eq (continuous_const.inner R.continuous)
    ((continuous_const.inner T.continuous).neg.sub (continuous_const.inner (D.continuous.comp R.continuous)))
  have hsmooth : {y : Packet | ∃ g : 𝓢(V, C³), RepresentsFourierSobolev 1 (g.toLp 2 vol) y} ⊆ good := by
    rintro y ⟨g, hg⟩
    have hR : R y = g.toLp 2 vol := (hg.eq_physical zero_le_one).symm
    have hT : T y = (schwartzDriftTransport ρ g).toLp 2 vol :=
      physicalBesselSchwartzDrift_apply_schwartz le_rfl ρ g hg
    change ⟪T z, R y⟫_ℝ = _
    rw [hR, hT]
    exact hfirst g z
  have hfinal := closure_minimal hsmooth hclosed (dense_fourierSobolevCoordinates_schwartz (F := C³) 1 w)
  change ⟪T z, R w⟫_ℝ = -⟪R z, T w⟫_ℝ - ⟪R z, D (R w)⟫_ℝ at hfinal
  have hRz : R z = u := (hz.eq_physical zero_le_one).symm
  have hRw : R w = v := (hw.eq_physical zero_le_one).symm
  rw [hRz, hRw] at hfinal
  exact hfinal

end NavierStokes
