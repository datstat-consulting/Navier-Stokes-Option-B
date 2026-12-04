import PeriodicCoreExteriorPacketBudget

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

set_option maxHeartbeats 4000000 in
/-- On the actual backward crossing interval, either exterior residual
    emits a packet bundle with a detector-independent constant. -/
theorem SolvesOn.periodicCoreExteriorResidual_at_crossing_packets
    {T ν scale origin r s q δ R S : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hscale : 0 < scale) (hr : 0 ≤ r) (hs : s < T)
    (hδ : 0 < δ) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (O : Finset WaveVector) (hO : 0 ∉ O)
    (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale)
    (P P' : ℝ → ModeState O →L[ℝ] ModeState O) (z : ℝ → PeriodicCoreEnergySpace O) (j : Fin 8) :
    let a := normalizedTime scale origin r
    let b := normalizedTime scale origin s
    let I := Icc a b
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, physicalTime scale origin t))
    let E := periodicCoreEnergyTransport O scale
    q ∈ Ioo a b → (j = 6 ∨ j = 7) → ContinuousOn P I → ContinuousOn z I →
    (∀ t ∈ I, ‖periodicCoreEnergyMap O (P t)‖ ≤ 1) →
    (∫ t in q..b, ‖z t‖ ^ 2) ≤ S →
    δ ≤ |∫ t in q..b, ⟪E (periodicCoreResidualModes ν scale (P t) (P' t) (c t) j), z t⟫_ℝ| →
    ∃ packets : Finset OwnershipInteractionPacketIndex,
      δ ^ 2 / 2 ≤ (360 * R * S) * affineBundleChargeSq hu (physicalTime scale origin q) s packets := by
  intro a b I c E hq hj hP hz hbound hbudget hcharge
  let start := physicalTime scale origin q
  have hstart : 0 ≤ start := hr.trans ((physicalTime_normalizedTime hscale.ne' origin r).symm.trans_le
    (physicalTime_monotone scale origin hq.1.le))
  have hstarts : start < s := by
    have hfactor : 0 < scale⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hscale)
    calc
      start < physicalTime scale origin b := by
        dsimp only [start, physicalTime]
        linarith [mul_lt_mul_of_pos_left hq.2 hfactor]
      _ = s := physicalTime_normalizedTime hscale.ne' origin s
  have hclock : normalizedTime scale origin start = q := by
    dsimp only [start, normalizedTime, physicalTime]
    field_simp [hscale.ne']
    <;> ring
  have hsub : Icc q b ⊆ I := Icc_subset_Icc_left hq.1.le
  have hPsub : ContinuousOn P (Icc (normalizedTime scale origin start) b) := by
    rw [hclock]
    exact hP.mono hsub
  have hzsub : ContinuousOn z (Icc (normalizedTime scale origin start) b) := by
    rw [hclock]
    exact hz.mono hsub
  have hboundsub : ∀ t ∈ Icc (normalizedTime scale origin start) b,
      ‖periodicCoreEnergyMap O (P t)‖ ≤ 1 := by
    rw [hclock]
    exact fun t ht => hbound t (hsub ht)
  have hbudgetsub : (∫ t in (normalizedTime scale origin start)..b, ‖z t‖ ^ 2) ≤ S := by
    rw [hclock]
    exact hbudget
  rcases hj with rfl | rfl
  · have hc : δ ≤ |∫ t in (normalizedTime scale origin start)..b,
        ⟪E (periodicCoreResidualModes ν scale (P t) (P' t) (c t) 6), z t⟫_ℝ| := by
      rw [hclock]
      exact hcharge
    exact hu.periodicCoreExteriorSix_emits_packets_of_detector_budget (origin := origin)
      hν hmean hscale hstart hstarts hs hδ hR hS O hO hhi P P' z hPsub hzsub hboundsub hbudgetsub hc
  · have hc : δ ≤ |∫ t in (normalizedTime scale origin start)..b,
        ⟪E (periodicCoreResidualModes ν scale (P t) (P' t) (c t) 7), z t⟫_ℝ| := by
      rw [hclock]
      exact hcharge
    exact hu.periodicCoreExteriorSeven_emits_packets_of_detector_budget (origin := origin)
      hν hmean hscale hstart hstarts hs hδ hR hS O hO hhi P P' z hPsub hzsub hboundsub hbudgetsub hc

end NavierStokes
