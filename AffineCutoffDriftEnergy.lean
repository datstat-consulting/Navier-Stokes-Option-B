import AffineSobolevDriftDivergence
import AffineCutoffDriftDivergence

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxHeartbeats 5000000 in
/-- The energy work of a localized divergence-free drift is the explicit
    cutoff boundary contribution. The input packet has one Fourier-Sobolev
    derivative, as it does on a compact annulus. -/
theorem cutoffDivergenceFreeDrift_energy_work
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (ρ : V → V) (hρ : ContDiff ℝ ∞ ρ)
    (hdiv : ∀ x, ∑ i : Fin 3,
      fderiv ℝ (fun y => ρ y i) x (EuclideanSpace.basisFun (Fin 3) ℝ i) = 0)
    {M N K : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N) (hK : 0 ≤ K)
    (hχ₁ : ∀ x, |χ x| ≤ 1)
    (hχ' : ∀ i : Fin 3, ∀ x, |fderiv ℝ χ x (EuclideanSpace.basisFun (Fin 3) ℝ i)| ≤ K)
    (hρ₀ : ∀ x ∈ tsupport χ, ∀ i : Fin 3, |ρ x i| ≤ M)
    (hρ₁ : ∀ x ∈ tsupport χ, ∀ i : Fin 3,
      |fderiv ℝ (fun y => ρ y i) x (EuclideanSpace.basisFun (Fin 3) ℝ i)| ≤ N)
    {u z : Packet} (hz : RepresentsFourierSobolev 1 u z) :
    let q := schwartzCutoffDrift χ hχ hc ρ hρ
    (∀ x, schwartzDriftDivergence q x =
      ∑ i : Fin 3, ρ x i * fderiv ℝ χ x (EuclideanSpace.basisFun (Fin 3) ℝ i)) ∧
    2 * ⟪u, physicalBesselSchwartzDrift 1 le_rfl q z⟫_ℝ =
      -⟪u, schwartzRealL2Multiplier (schwartzDriftDivergence q) u⟫_ℝ := by
  intro q
  obtain ⟨hbound, hdivbound⟩ :=
    schwartzCutoffDrift_bounds χ hχ hc ρ hρ hM hN hK hχ₁ hχ' hρ₀ hρ₁
  refine ⟨fun x => schwartzCutoffDrift_divergence_of_divergence_free χ hχ hc ρ hρ hdiv x, ?_⟩
  exact real_inner_physicalBesselSchwartzDrift_divergence q hM
    (by positivity : 0 ≤ 3 * (N + K * M)) hbound hdivbound hz

end NavierStokes
