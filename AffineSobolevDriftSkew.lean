import AffineDriftCommutator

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
/-- Divergence-free Schwartz drift has zero real energy work for every
    physical packet with a positive Fourier-Sobolev coordinate. -/
theorem real_inner_physicalBesselSchwartzDrift_self
    (ρ : Fin 3 → 𝓢(V, ℝ)) {M : ℝ} (hM : 0 ≤ M)
    (hρ : ∀ i x, |ρ i x| ≤ M)
    (hdiv : ∀ x, schwartzDriftDivergence ρ x = 0)
    {u z : Packet} (hz : RepresentsFourierSobolev 1 u z) :
    ⟪u, physicalBesselSchwartzDrift 1 le_rfl ρ z⟫_ℝ = 0 := by
  let R : Packet →L[ℝ] Packet :=
    @physicalFourierSobolevCLM C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³) 1 zero_le_one
  let L : Packet →L[ℝ] Packet := physicalBesselSchwartzDrift 1 le_rfl ρ
  let good : Set Packet := {v | ⟪R v, L v⟫_ℝ = 0}
  have hclosed : IsClosed good := isClosed_eq (R.continuous.inner L.continuous) continuous_const
  have hdiv' : ∀ x, |schwartzDriftDivergence ρ x| ≤ (0 : ℝ) := by
    intro x
    rw [hdiv x, abs_zero]
  have hsmooth : {v : Packet | ∃ f : 𝓢(V, C³), RepresentsFourierSobolev 1 (f.toLp 2 vol) v} ⊆ good := by
    rintro v ⟨f, hf⟩
    have hzero : schwartzCoefficientMul (schwartzDriftDivergence ρ) f = 0 := by
      apply SchwartzMap.ext
      intro x
      change schwartzCoefficientMul (schwartzDriftDivergence ρ) f x = (0 : C³)
      rw [schwartzCoefficientMul_apply, hdiv x]
      exact zero_smul ℝ (f x)
    have htest : schwartzDriftTestAdjoint ρ f = -schwartzDriftTransport ρ f := by
      simp only [schwartzDriftTestAdjoint, hzero, sub_zero]
    have hwork := real_inner_besselSchwartzDrift_schwartz (σ := 1) le_rfl ρ hM (le_refl 0)
      hρ hdiv' (f.toLp 2 vol) f hf
    have hweak := besselSchwartzDrift_eq_snapshot_physical (σ := 1) le_rfl ρ hM (le_refl 0)
      hρ hdiv' hf
    have hpair := @inner_eq_of_opposite_fourierSobolevCoordinates C³ _ _ _
      (IsScalarTower.restrictScalars ℝ ℂ C³) _ _ _ _ _ hf
      (represents_negativeBesselSnapshot 1 zero_le_one (L v))
    rw [hweak, hpair, htest] at hwork
    have hL : L v = (schwartzDriftTransport ρ f).toLp 2 vol :=
      physicalBesselSchwartzDrift_apply_schwartz le_rfl ρ f hf
    have hneg : (-schwartzDriftTransport ρ f).toLp 2 vol = -L v := by
      change (SchwartzMap.toLpCLM ℝ C³ 2 vol) (-schwartzDriftTransport ρ f) = -L v
      rw [map_neg]
      change -(schwartzDriftTransport ρ f).toLp 2 vol = -L v
      exact congrArg Neg.neg hL.symm
    rw [hneg, inner_neg_right, Complex.neg_re] at hwork
    have hsym : (⟪L v, f.toLp 2 vol⟫_ℂ).re = (⟪f.toLp 2 vol, L v⟫_ℂ).re := by
      change ⟪L v, f.toLp 2 vol⟫_ℝ = ⟪f.toLp 2 vol, L v⟫_ℝ
      exact real_inner_comm _ _
    have hRv : R v = f.toLp 2 vol := (hf.eq_physical zero_le_one).symm
    change ⟪R v, L v⟫_ℝ = 0
    rw [hRv]
    change (⟪f.toLp 2 vol, L v⟫_ℂ).re = 0
    linarith only [hwork, hsym]
  have hall : ∀ v : Packet, v ∈ good := by
    intro v
    exact closure_minimal hsmooth hclosed (dense_fourierSobolevCoordinates_schwartz (F := C³) 1 v)
  have hu : u = R z := hz.eq_physical zero_le_one
  rw [hu]
  exact hall z

end NavierStokes
