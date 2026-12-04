import PeriodicHighFirstInputParentFloorStage
import PeriodicAffineUniformCutoffRegistry

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical ContDiff ENNReal FourierTransform Topology

namespace NavierStokes
namespace RecurrentBlockBandExit
namespace RegeneratedRetest

local notation "Register" => Finset FloorTaylorEvent
local notation "CellLabel" => Bool × (WaveVector × WaveVector × WaveVector)
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "MatrixMap" => (C³ →L[ℂ] C³)
noncomputable local instance : NormedSpace ℝ MatrixMap := NormedSpace.complexToReal
local instance : IsScalarTower ℝ ℂ MatrixMap := IsScalarTower.restrictScalars ℝ ℂ MatrixMap

variable {T ν r : ℝ}
variable {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
/-- The saturated stage with one source registry and a bound fixed before
    the subsequent source tests. -/
def HighFirstRegisteredStageWithFloor (hu : SolvesOn (before T) ν u₀ u p) (r charge bound : ℝ) : Prop :=
    let d := charge / (4 * bound)
    ∃ level > (0 : ℝ), ∃ Λ ≥ (1 : ℝ), ∀ scale ≥ Λ, ∀ s < T,
    ∃ J : Finset OwnershipSpatialSourceIndex, ∃ events : Register,
      UnrestrictedPhysicalL2SourceCoverage hu s charge bound J ∧
      SupportedPhysicalL2SourceCoverage hu s charge bound J ∧
      HighFirstInputPhysicalL2SourceCoverage hu s charge bound J ∧
      (∀ x ∈ events, r < x.2 ∧ ∀ n ∈ ownershipInputClusterModes x.1, heatInputFloor scale ≤ frequencyMagnitude n) ∧
    ∀ (B floor exitCharge detector testConstant aboveTestConstant b payment : ℝ)
      (seeds : Finset WaveVector)
      (exit : RecurrentBlockBandExit hu r s scale B floor exitCharge detector testConstant aboveTestConstant seeds)
      (regs : exit.RegeneratedInputRegistries b payment) (basePoint : Space),
    ∀ (ret : RegeneratedRetest regs basePoint) (N : ℕ) (M radius τ : ℝ), 0 < M →
      let wide := ret.addSourceEvents events
      ∀ (queue : FlexibleFloorWorkRegistries hu r s M radius τ N)
        (split : FlexibleFloorWorkSplitRegistry queue) (chart : FloorTaylorChart r s radius),
      ∀ (A : ℝ) (hA : 0 ≤ A) (shells : Register → Finset ℕ) (hshells : ∀ active, shells active ⊆ Finset.range N),
      ∀ (cells : Finset CellLabel) (hit : Register → CellLabel → ℝ → Prop) (H : ℝ),
        0 < H → 0 < τ →
        (∀ active ⊆ wide.events ∪ split.expandedEvents, ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit active i q) →
      ∀ initial ⊆ wide.events ∪ split.expandedEvents,
      ∃ final : Register, initial ⊆ final ∧ final ⊆ wide.events ∪ split.expandedEvents ∧
        split.DynamicWitnessedHistory wide chart A hA shells hshells cells hit H
          (fun _ q x => RegisteredWindowParentWitness (reset := r) (rootScale := scale)
            (d := d / Real.sqrt 2) (level := level) hu J events q x) initial final ∧
        ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit final i q ∧
        (∀ j ∈ periodicTransitionLabels wide.width N, ∀ part : Option FloorChartContribution, ∀ t ∈ Icc r q,
          |queue.work chart (wide.receiverCellTestAt N split.expandedEvents final A hA (shells final) (hshells final) j)
            final part t| ≤ τ) ∧
        (∀ x ∈ final, x ∈ queue.contactEvents → x.2 ∈ Ico r q → split.SideResolved H final x q) ∧
        RegisteredHighWindowResolution (reset := r) (scale := scale) (d := d / Real.sqrt 2)
          (level := level) hu J events final q ∧
        ∀ start finish : ℝ, r ≤ start → start < finish → finish ≤ q →
        ∀ (G : ℝ → PhysicalPeriodicSource) (hG : MemLp G 2 (ownershipTimeMeasure start finish)),
          ‖hG.toLp G‖ ≤ bound →
          (∀ t ∈ Ioc start finish, ∀ i : PeriodicSourceIndex,
            frequencyMagnitude i.1.1 < 4 * heatInputFloor scale →
              physicalPeriodicSourceBasis.repr (G t) i = 0) →
          charge ≤ |∫ t in Ioc start finish, (⟪G t, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re| →
          ∃ packets : Finset OwnershipInteractionPacketIndex,
            (∀ j ∈ packets, j.2 ∈ J ∧ ownershipInputPacketAboveFloor (heatInputFloor scale) j.2.1) ∧
            d ^ 2 ≤ affineBundleChargeSq hu start finish packets ∧
            ∃ second : Bool, ∃ P ⊆ packets,
              d ^ 2 / 4 ≤ affineBundleChargeSq hu start finish P ∧
              ∃ x ∈ events, x ∈ final ∧ x.1 = P.image (fun j => if second then j.2.2 else j.2.1) ∧
                AffineStrictParentAtLevel hu r finish level x ∧
                ∀ n ∈ ownershipInputClusterModes x.1, heatInputFloor scale ≤ frequencyMagnitude n

set_option synthInstance.maxHeartbeats 1000000 in
set_option maxHeartbeats 12000000 in
/-- One cutoff-source constant and norm bound can be chosen before the
    dynamically saturated high-input registry and its tests. -/
theorem exists_uniform_cutoff_highFirst_stage_with_parent_floor
    {K : Set V} (hK : IsCompact K) {radius E κ charge : ℝ}
    (hradius : 0 ≤ radius) (hball : K ⊆ Metric.closedBall (0 : V) radius)
    (hE : 0 ≤ E) (hκ : 0 < κ) (hν : 0 < ν) (hrreg : r ∈ Ico 0 T)
    (hcharge : 0 < charge) (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    let C₀ := 1 + ((‖complexAffineOperator‖ * ‖spatialTranspose‖) * E) ^ 2
    ∃ sourceC ≥ (0 : ℝ), CutoffAdjointHighSourceBound K E χ sourceC ∧
      ∃ bound > (0 : ℝ), sourceC * (C₀ ^ 2 / (2 * κ)) ≤ bound ^ 2 ∧
        HighFirstRegisteredStageWithFloor hu r charge bound := by
  intro C₀
  obtain ⟨sourceC, hC, hsource⟩ := exists_cutoffAdjointHighSourceBound hK hradius hball hE χ hχ hc
  let N := sourceC * (C₀ ^ 2 / (2 * κ))
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  let bound := 1 + Real.sqrt N
  have hbound : 0 < bound := by dsimp only [bound]; positivity
  have hbudget : N ≤ bound ^ 2 := by
    have hsq := Real.sq_sqrt hN
    have hsqrt := Real.sqrt_nonneg N
    dsimp only [bound]
    nlinarith
  exact ⟨sourceC, hC, hsource, bound, hbound, hbudget,
    exists_recurrent_highFirst_source_stage_history_with_parent_floor (hu := hu) hν hrreg hcharge hbound⟩

end RegeneratedRetest
end RecurrentBlockBandExit
end NavierStokes
