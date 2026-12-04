import PeriodicAffineCutoffFixedIntervalSource
import PeriodicAffineCutoffAdjointLargeInput
import PeriodicAffineCutoffAdjointSmallInput

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6500000 in
/-- The two input cutoffs use the same canonical source slice and the
    same adjoint packet. The constants precede both input cutoffs. -/
theorem exists_cutoffAdjoint_canonical_twoSidedInput_bounds
    {K : Set V} (hK : IsCompact K) {r E : ℝ} (hr : 0 ≤ r)
    (hball : K ⊆ Metric.closedBall (0 : V) r) (hE : 0 ≤ E)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ C₁ ≥ (0 : ℝ), ∃ C₂ ≥ (0 : ℝ), ∀ {scale A M : ℝ}, 1 ≤ scale → 1 ≤ A → 1 ≤ M →
      ∀ (e : Space ≃L[ℝ] Space), ‖e.toContinuousLinearMap‖ ≤ E →
      ‖e.symm.toContinuousLinearMap‖ ≤ E →
      LinearMap.det e.toLinearEquiv.toLinearMap = 1 → ∀ center corner : Space,
      tsupport (fun x : Space => χ (chart.symm x)) ⊆ affinePosition scale center e ⁻¹'
        {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)} →
      ∀ (w : Packet), w ∈ packetFourierBand K →
      ∀ (Φ : V → C³), Continuous Φ → Φ =ᵐ[volume] (w : V → C³) →
      ∀ (S : Set WaveVector) (g : PhysicalPeriodicSource),
      AffineHighDerivativeSourceBundle scale e center
        (fun x => χ (chart.symm x) • complexPacketRealVelocity (Φ (chart.symm x))) S g →
      scale ^ 2 * ‖cutoffL2 (measurableSet_physicalLargeInputSet (A * scale)) g‖ ^ 2 ≤
        (C₁ / A) * ‖w‖ ^ 2 ∧
      scale ^ 2 * ‖cutoffL2 (measurableSet_physicalSmallInputSet M) g‖ ^ 2 ≤
        (M / scale * C₂) * ‖w‖ ^ 2 := by
  obtain ⟨C₁, hC₁, hLarge⟩ := exists_cutoffAdjoint_largeInput_bound hK hr hball hE χ hχ hc
  obtain ⟨C₂, hC₂, hSmall⟩ := exists_cutoffAdjoint_smallInput_bound hK hr hball hE χ hχ hc
  refine ⟨C₁, hC₁, C₂, hC₂, ?_⟩
  intro scale A M hscale hA hM e he hei hdet center corner hcore w hw Φ hΦ hrep S g hG
  obtain ⟨hk, rfl⟩ := hG
  exact ⟨hLarge hscale hA e he hei hdet center corner hcore w hw Φ hΦ hrep S (fun q => hk q.1 q.2),
    hSmall hscale hM e he hei hdet center corner hcore w hw Φ hΦ hrep S (fun q => hk q.1 q.2)⟩

#print axioms exists_cutoffAdjoint_canonical_twoSidedInput_bounds

end NavierStokes
