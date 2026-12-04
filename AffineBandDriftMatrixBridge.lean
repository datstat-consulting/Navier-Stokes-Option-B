import AffineSchwartzDriftMatrix
import AffineBandMetricDrift

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)

local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet

/-- On a Fourier band, uniqueness of the positive Sobolev coordinate
    makes any coordinate operator commute with constant matrices. -/
theorem bandSobolevCoordinate_compLpL {K : Set V} (C : Packet →L[ℝ] Packet)
    (hC : ∀ u ∈ packetFourierBand K, RepresentsFourierSobolev 1 u (C u))
    (M : C³ →L[ℂ] C³) (u : Packet) (hu : u ∈ packetFourierBand K) :
    C (M.compLpL 2 vol u) = M.compLpL 2 vol (C u) := by
  have hband : M.compLpL 2 vol u ∈ packetFourierBand K := packetFourierBand_compLpL K M hu
  have h := @RepresentsFourierSobolev.affineCoefficient C³ _ _ _
    (IsScalarTower.restrictScalars ℝ ℂ C³) _ _ _ (hC u hu) M
  exact (hC _ hband).unique h

set_option maxHeartbeats 5000000 in
/-- On the annulus, the metric-conjugated drift in the generator equals
    the physical cutoff transport of the packet itself. -/
theorem affineMetricBandDrift_eq_physical {K : Set V}
    (C : Packet →L[ℝ] Packet)
    (hC : ∀ u ∈ packetFourierBand K, RepresentsFourierSobolev 1 u (C u))
    (F : Space ≃L[ℝ] Space) (ρ : Fin 3 → 𝓢(V, ℝ))
    (u : Packet) (hu : u ∈ packetFourierBand K) :
    affineMatrixLpLift (affineFrameInverseTranspose F).symm.toContinuousLinearMap
      (physicalBesselSchwartzDrift 1 le_rfl ρ (C (affineFramePacketMetric F u))) =
        physicalBesselSchwartzDrift 1 le_rfl ρ (C u) := by
  let M := (affineFrameInverseTranspose F).toContinuousLinearMap
  let Mi := (affineFrameInverseTranspose F).symm.toContinuousLinearMap
  change affineMatrixLpLift Mi (physicalBesselSchwartzDrift 1 le_rfl ρ (C (M.compLpL 2 vol u))) = _
  rw [bandSobolevCoordinate_compLpL C hC M u hu, physicalBesselSchwartzDrift_compLpL]
  change affineMatrixLpLift Mi (affineMatrixLpLift M (physicalBesselSchwartzDrift 1 le_rfl ρ (C u))) = _
  rw [← affineMatrixLpLift_comp_apply]
  have hM : Mi.comp M = ContinuousLinearMap.id ℂ C³ := by
    apply ContinuousLinearMap.ext
    intro x
    exact (affineFrameInverseTranspose F).symm_apply_apply x
  rw [hM]
  exact affinePointwiseOperatorFamily_id _

end NavierStokes
