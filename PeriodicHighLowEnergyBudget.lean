import PeriodicUniformHighLowParentSplit

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

/-- One initial-energy budget controls every later physical gradient
    integral on the regular solution interval. -/
theorem SolvesOn.integral_gradientSquared_le_initial_budget
    {T ν r q : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν)
    (hr : 0 ≤ r) (hrq : r ≤ q) (hq : q < T) :
    (∫ t in Ioc r q, cellIntegral 0 (gradientSquared (fun x => u (x, t)))) ≤
      (cellEnergy 0 u₀ / 2) / ν := by
  have hμ : (dissipationMeasure T ν 0 u (Ioc r q)).toReal ≤ cellEnergy 0 u₀ / 2 :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((measure_mono (subset_univ (Ioc r q))).trans (dissipationMeasure_univ_le hu hν.le 0))).trans_eq
      (ENNReal.toReal_ofReal (by have h := cellEnergy_nonneg 0 u₀; positivity))
  apply (le_div_iff₀ hν).mpr
  rw [mul_comm, hu.viscosity_mul_integral_slice_gradientSquared hν.le hr hrq hq 0]
  exact hμ

set_option maxHeartbeats 5000000 in
/-- The high-parent versus charged low-pair split can be fixed using only
    the initial energy and viscosity for its physical gradient budget. -/
theorem SolvesOn.exists_energyBounded_highParent_or_lowPair_charge
    {T ν r horizon d floor : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hr : 0 ≤ r) (hh : horizon < T)
    (hd : 0 < d) (U : Finset OwnershipInputPacketIndex) :
    ∃ events : Finset FloorTaylorEvent,
      (∀ x ∈ events, ∀ n ∈ ownershipInputClusterModes x.1, floor ≤ frequencyMagnitude n) ∧
      ∀ q ∈ Ioc r horizon, ∀ Q : Finset OwnershipInteractionPacketIndex,
      (∀ z ∈ Q, z.2.1 ∈ U ∧ z.2.2 ∈ U) →
      d ^ 2 ≤ ∑ z ∈ Q, ‖∫ t in Ioc r q,
        ⟪ownershipInteractionPacketAtom (r := r) (s := q) z t,
          normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2 →
      (∃ second : Bool, ∃ P ⊆ Q,
        d ^ 2 / 4 ≤ ∑ z ∈ P, ‖∫ t in Ioc r q,
          ⟪ownershipInteractionPacketAtom (r := r) (s := q) z t,
            normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2 ∧
        ∃ x ∈ events, x.1 = P.image (fun z => if second then z.2.2 else z.2.1) ∧
          AffineGlobalParent hu r q x) ∨
      (∃ P ⊆ Q,
        (∀ z ∈ P, ¬ ownershipInputPacketAboveFloor floor z.2.1 ∧
          ¬ ownershipInputPacketAboveFloor floor z.2.2) ∧
        d ^ 2 / 2 ≤ ∑ z ∈ P, ‖∫ t in Ioc r q,
          ⟪ownershipInteractionPacketAtom (r := r) (s := q) z t,
            normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2) := by
  let W := 1 + (cellEnergy 0 u₀ / 2) / ν
  have henergy : 0 ≤ cellEnergy 0 u₀ := cellEnergy_nonneg 0 u₀
  have hW : 0 < W := by dsimp only [W]; positivity
  have hbudget (q : ℝ) (hq : q ∈ Ioc r horizon) :
      (∫ t in Ioc r q, cellIntegral 0 (gradientSquared (fun x => u (x, t)))) ≤ W :=
    (hu.integral_gradientSquared_le_initial_budget hν hr hq.1.le (hq.2.trans_lt hh)).trans
      (le_add_of_nonneg_left zero_le_one)
  exact hu.exists_uniform_highParent_or_lowPair_charge hr hh hd hW U hbudget

end NavierStokes
