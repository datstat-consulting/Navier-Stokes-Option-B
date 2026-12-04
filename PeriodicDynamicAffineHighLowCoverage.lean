import PeriodicDynamicAffineHighLowParents
import PeriodicDynamicReceiverSaturation

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

/-- Packet charge on a physical interval for the finite interaction bundle. -/
noncomputable def affineBundleChargeSq {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (origin hit : ℝ) (P : Finset OwnershipInteractionPacketIndex) : ℝ :=
  ∑ z ∈ P, ‖∫ q in Ioc origin hit,
    ⟪ownershipInteractionPacketAtom (r := origin) (s := hit) z q,
      normalizedFourierSourceAt hu zero_lt_one 0 q⟫_ℂ‖ ^ 2

/-- A charged affine source keeps its exact input parent, and either an
    active above-floor parent or a charged low-pair remainder. -/
def AffineHighLowWitness {T ν origin hit M d bound floor : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (S : Finset WaveVector) (J : Finset OwnershipSpatialSourceIndex)
    (events highEvents active : Finset FloorTaylorEvent) : Prop :=
  ∃ P : Finset OwnershipInteractionPacketIndex, P.Nonempty ∧
    (∀ z ∈ P, z.2 ∈ J ∧ (ownershipInputPacketModes z.2.1 ∩ annularCutoffModes M).Nonempty ∧
      (ownershipInputPacketModes z.2.2 ∩ S).Nonempty) ∧
    (d / (2 * bound)) ^ 2 ≤ affineBundleChargeSq hu origin hit P ∧
    (∃ x ∈ events, x.1 = recurrentOwnershipInputs P ∧ AffineGlobalParent hu origin hit x) ∧
    ((∃ second : Bool, ∃ Q ⊆ P, (d / (2 * bound)) ^ 2 / 4 ≤ affineBundleChargeSq hu origin hit Q ∧
      ∃ x ∈ highEvents, x.1 = Q.image (fun z => if second then z.2.2 else z.2.1) ∧
        AffineGlobalParent hu origin hit x ∧ x ∈ active) ∨
     (∃ Q ⊆ P, (∀ z ∈ Q, ¬ ownershipInputPacketAboveFloor floor z.2.1 ∧
        ¬ ownershipInputPacketAboveFloor floor z.2.2) ∧
      (d / (2 * bound)) ^ 2 / 2 ≤ affineBundleChargeSq hu origin hit Q))

/-- Dynamic tests are covered at a time when every crossing has either
    an active high parent or an explicitly charged low-pair remainder. -/
def DynamicAffineHighLowCoverage {ι : Type*} {T ν origin M duration floor q d bound : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (scale : ℝˣ) (center : ℝ → Space) (frame : ℝ → Space ≃L[ℝ] Space)
    (S : Finset WaveVector) (J : Finset OwnershipSpatialSourceIndex)
    (labels : Finset ι) (Ψ : Finset FloorTaylorEvent → ι → ℝ → Space → Space)
    (events highEvents active : Finset FloorTaylorEvent) : Prop :=
  ∀ i ∈ labels, ∀ t ∈ Icc 0 duration, physicalTime scale origin t ≤ q →
    2 * d < |∫ z in (0 : ℝ)..t, parabolicAffineMovingLowSourceTrace scale origin M u center frame (Ψ active i) z| →
    AffineHighLowWitness (origin := origin) (hit := physicalTime scale origin t)
      (M := M) (d := d) (bound := bound) (floor := floor) hu S J events highEvents active

end NavierStokes
