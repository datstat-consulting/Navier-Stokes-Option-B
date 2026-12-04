import PeriodicCoreRegisteredParent
import PeriodicHighLowEnergyBudget

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

/-- The initial energy controls the input-parent construction for a
    charged bundle on a backward core window. -/
theorem SolvesOn.exists_energyBounded_parent_of_backward_core_packets
    {T ν scale origin r s ρ d : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hscale : 0 < scale)
    (hr : 0 ≤ r) (hs : s < T) (hρ : 0 < ρ) (hd : 0 < d)
    (O : Finset WaveVector) (hlo : ∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k)
    (q : ℝ) (hq : q ∈ Ioo (normalizedTime scale origin r) (normalizedTime scale origin s))
    (packets : Finset OwnershipInteractionPacketIndex)
    (hcontact : ∀ j ∈ packets, (ownershipInputPacketModes j.2.1 ∩ O).Nonempty ∧
      (ownershipInputPacketModes j.2.2 ∩ O).Nonempty)
    (hmass : d ^ 2 ≤ ∑ j ∈ packets, ‖∫ t in Ioc (physicalTime scale origin q) s,
      ⟪ownershipInteractionPacketAtom (r := physicalTime scale origin q) (s := s) j t,
        normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2) :
    let start := physicalTime scale origin q
    ∃ second : Bool, ∃ P ⊆ packets,
      (∀ j ∈ P, ownershipInputPacketAboveFloor (ρ * scale / 16) (if second then j.2.2 else j.2.1)) ∧
      d ^ 2 / 2 ≤ ∑ j ∈ P, ‖∫ t in Ioc start s,
        ⟪ownershipInteractionPacketAtom (r := start) (s := s) j t,
          normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2 ∧
      ∃ v : ℝ, let H := P.image fun j => if second then j.2.2 else j.2.1
        (∀ n ∈ ownershipInputClusterModes H, ρ * scale / 16 ≤ frequencyMagnitude n) ∧
        AffineGlobalParent hu start s (H, v) := by
  intro start
  have hstart : 0 ≤ start := hr.trans ((physicalTime_normalizedTime hscale.ne' origin r).symm.trans_le
    (physicalTime_monotone scale origin hq.1.le))
  have hstart_lt : start < s := by
    have hfactor : 0 < scale⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hscale)
    calc
      start < physicalTime scale origin (normalizedTime scale origin s) := by
        dsimp only [start, physicalTime]
        linarith [mul_lt_mul_of_pos_left hq.2 hfactor]
      _ = s := physicalTime_normalizedTime hscale.ne' origin s
  let W := 1 + (cellEnergy 0 u₀ / 2) / ν
  have hW : 0 < W := by
    have henergy := cellEnergy_nonneg 0 u₀
    dsimp only [W]
    positivity
  have hbudget : (∫ t in Ioc start s, cellIntegral 0 (gradientSquared (fun x => u (x, t)))) ≤ W :=
    (hu.integral_gradientSquared_le_initial_budget hν hstart hstart_lt.le hs).trans
      (le_add_of_nonneg_left zero_le_one)
  exact hu.exists_aboveFloor_parent_of_charged_core_pairs hstart hstart_lt hs hd hW
    (mul_pos hρ hscale) O hlo packets hcontact hbudget hmass

end NavierStokes
