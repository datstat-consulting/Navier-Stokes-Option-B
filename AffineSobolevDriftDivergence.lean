import AffineSobolevDriftSkew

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
/-- The energy work of a Schwartz drift records its full divergence. This
    remains valid for packets with an order-one Fourier-Sobolev coordinate. -/
theorem real_inner_physicalBesselSchwartzDrift_divergence
    (ρ : Fin 3 → 𝓢(V, ℝ)) {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hρ : ∀ i x, |ρ i x| ≤ M) (hdiv : ∀ x, |schwartzDriftDivergence ρ x| ≤ B)
    {u z : Packet} (hz : RepresentsFourierSobolev 1 u z) :
    2 * ⟪u, physicalBesselSchwartzDrift 1 le_rfl ρ z⟫_ℝ =
      -⟪u, schwartzRealL2Multiplier (schwartzDriftDivergence ρ) u⟫_ℝ := by
  let R : Packet →L[ℝ] Packet :=
    @physicalFourierSobolevCLM C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³) 1 zero_le_one
  let L : Packet →L[ℝ] Packet := physicalBesselSchwartzDrift 1 le_rfl ρ
  let D : Packet →L[ℝ] Packet := schwartzRealL2Multiplier (schwartzDriftDivergence ρ)
  let good : Set Packet := {v | 2 * ⟪R v, L v⟫_ℝ = -⟪R v, D (R v)⟫_ℝ}
  have hclosed : IsClosed good :=
    isClosed_eq ((R.continuous.inner L.continuous).const_mul 2)
      (R.continuous.inner (D.continuous.comp R.continuous)).neg
  have hsmooth : {v : Packet | ∃ f : 𝓢(V, C³), RepresentsFourierSobolev 1 (f.toLp 2 vol) v} ⊆ good := by
    rintro v ⟨f, hf⟩
    have hwork := real_inner_besselSchwartzDrift_schwartz (σ := 1) le_rfl ρ hM hB
      hρ hdiv (f.toLp 2 vol) f hf
    have hweak := besselSchwartzDrift_eq_snapshot_physical (σ := 1) le_rfl ρ hM hB
      hρ hdiv hf
    have hpair := @inner_eq_of_opposite_fourierSobolevCoordinates C³ _ _ _
      (IsScalarTower.restrictScalars ℝ ℂ C³) _ _ _ _ _ hf
      (represents_negativeBesselSnapshot 1 zero_le_one (L v))
    rw [hweak, hpair] at hwork
    have hL : L v = (schwartzDriftTransport ρ f).toLp 2 vol :=
      physicalBesselSchwartzDrift_apply_schwartz le_rfl ρ f hf
    have hRv : R v = f.toLp 2 vol := (hf.eq_physical zero_le_one).symm
    have hD : D (f.toLp 2 vol) =
        (schwartzCoefficientMul (schwartzDriftDivergence ρ) f).toLp 2 vol :=
      schwartzRealL2Multiplier_schwartz _ _
    have htest : (schwartzDriftTestAdjoint ρ f).toLp 2 vol =
        -L v - D (f.toLp 2 vol) := by
      change (SchwartzMap.toLpCLM ℝ C³ 2 vol)
        (-schwartzDriftTransport ρ f - schwartzCoefficientMul (schwartzDriftDivergence ρ) f) = _
      rw [map_sub, map_neg]
      change -(schwartzDriftTransport ρ f).toLp 2 vol -
        (schwartzCoefficientMul (schwartzDriftDivergence ρ) f).toLp 2 vol = _
      rw [← hL, ← hD]
    rw [htest, inner_sub_right, inner_neg_right, Complex.sub_re, Complex.neg_re] at hwork
    have hsym : (⟪L v, f.toLp 2 vol⟫_ℂ).re = (⟪f.toLp 2 vol, L v⟫_ℂ).re := by
      change ⟪L v, f.toLp 2 vol⟫_ℝ = ⟪f.toLp 2 vol, L v⟫_ℝ
      exact real_inner_comm _ _
    change 2 * ⟪R v, L v⟫_ℝ = -⟪R v, D (R v)⟫_ℝ
    rw [hRv]
    change 2 * (⟪f.toLp 2 vol, L v⟫_ℂ).re =
      -(⟪f.toLp 2 vol, D (f.toLp 2 vol)⟫_ℂ).re
    linarith only [hwork, hsym]
  have hall : ∀ v : Packet, v ∈ good := by
    intro v
    exact closure_minimal hsmooth hclosed (dense_fourierSobolevCoordinates_schwartz (F := C³) 1 v)
  have hu : u = R z := hz.eq_physical zero_le_one
  rw [hu]
  exact hall z

end NavierStokes
