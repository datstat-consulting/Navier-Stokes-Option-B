import PeriodicCoreExteriorRegisteredPackets
import PeriodicCoreLinearRegisteredPackets

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

set_option maxHeartbeats 6000000 in
/-- A charged exterior residual on a backward crossing selects packets from
    the common preassigned spatial list. -/
theorem SolvesOn.periodicCoreExteriorResidual_at_crossing_registered_packets
    {T ν scale origin r s horizon q δ R S bound : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hscale : 0 < scale) (hr : 0 ≤ r) (hs : s < T) (hshorizon : s ≤ horizon)
    (hR : 0 ≤ R) (hS : 0 ≤ S) (hbound : 0 ≤ bound) (hbudgetBound : 360 * R * S ≤ bound ^ 2)
    (O : Finset WaveVector) (hO : 0 ∉ O) (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale)
    (P P' : ℝ → ModeState O →L[ℝ] ModeState O) (z : ℝ → PeriodicCoreEnergySpace O) (j : Fin 8)
    (J : Finset OwnershipSpatialSourceIndex) (hcoverage : UnrestrictedPhysicalL2SourceCoverage hu horizon δ bound J) :
    let a := normalizedTime scale origin r
    let b := normalizedTime scale origin s
    let I := Icc a b
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, physicalTime scale origin t))
    let E := periodicCoreEnergyTransport O scale
    q ∈ Ioo a b → (j = 6 ∨ j = 7) → ContinuousOn P I → ContinuousOn z I →
    (∀ t ∈ I, ‖periodicCoreEnergyMap O (P t)‖ ≤ 1) → (∫ t in q..b, ‖z t‖ ^ 2) ≤ S →
    δ ≤ |∫ t in q..b, ⟪E (periodicCoreResidualModes ν scale (P t) (P' t) (c t) j), z t⟫_ℝ| →
    ∃ packets : Finset OwnershipInteractionPacketIndex,
      (∀ k ∈ packets, k.2 ∈ J) ∧ (δ / (4 * bound)) ^ 2 ≤
        affineBundleChargeSq hu (physicalTime scale origin q) s packets := by
  intro a b I c E hq hj hP hz hboundP hbudget hcharge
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
    exact fun t ht => hboundP t (hsub ht)
  have hbudgetsub : (∫ t in (normalizedTime scale origin start)..b, ‖z t‖ ^ 2) ≤ S := by
    rw [hclock]
    exact hbudget
  rcases hj with rfl | rfl
  · have hc : δ ≤ |∫ t in (normalizedTime scale origin start)..b,
        ⟪E (periodicCoreResidualModes ν scale (P t) (P' t) (c t) 6), z t⟫_ℝ| := by
      rw [hclock]
      exact hcharge
    exact hu.periodicCoreExteriorSix_emits_registered_packets (origin := origin)
      hν hmean hscale hstart hstarts hs hshorizon hR hS hbound hbudgetBound O hO hhi P P' z J hcoverage
        hPsub hzsub hboundsub hbudgetsub hc
  · have hc : δ ≤ |∫ t in (normalizedTime scale origin start)..b,
        ⟪E (periodicCoreResidualModes ν scale (P t) (P' t) (c t) 7), z t⟫_ℝ| := by
      rw [hclock]
      exact hcharge
    exact hu.periodicCoreExteriorSeven_emits_registered_packets (origin := origin)
      hν hmean hscale hstart hstarts hs hshorizon hR hS hbound hbudgetBound O hO hhi P P' z J hcoverage
        hPsub hzsub hboundsub hbudgetsub hc

set_option maxHeartbeats 6000000 in
/-- The linear residual on a backward crossing gives a reset endpoint or
    packets from the common preassigned spatial list. -/
theorem SolvesOn.periodicCoreLinearResidual_at_crossing_registered_packets
    {T ν scale origin r s horizon q δ ρ R M S bound : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hscale : 0 < scale) (hr : 0 ≤ r) (hs : s < T) (hshorizon : s ≤ horizon)
    (hδ : 0 < δ) (hρ : 0 < ρ) (hR : 0 ≤ R) (hM : 0 ≤ M) (hS : 0 ≤ S) (hbound : 0 ≤ bound)
    (hbudgetBound : (360 * R) * (ν * ρ ^ 2)⁻¹ ^ 2 * (M + 2 * (ν * R ^ 2)) ^ 2 * S ≤ bound ^ 2)
    (O : Finset WaveVector) (hO : 0 ∉ O)
    (hlo : ∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k) (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale)
    (P P' : ℝ → ModeState O →L[ℝ] ModeState O) (φ : ℝ → PeriodicCoreEnergySpace O) (j : Fin 2)
    (J : Finset OwnershipSpatialSourceIndex) (hcoverage : UnrestrictedPhysicalL2SourceCoverage hu horizon (δ / 2) bound J) :
    let a := normalizedTime scale origin r
    let b := normalizedTime scale origin s
    let I := Icc a b
    let W := Icc q b
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, physicalTime scale origin t))
    let E := periodicCoreEnergyTransport O scale
    let A := periodicCoreEnergyViscosity O ν scale
    let x (t : ℝ) := E (fun k => c t k)
    let B (t : ℝ) := periodicCoreLinearResidualOperator O ν scale (P t) (P' t) j
    let g (t : ℝ) := (B t).adjoint (φ t)
    let Rj (t : ℝ) := E (periodicCoreResidualModes ν scale (P t) (P' t) (c t)
      (periodicCoreLinearResidualIndex j))
    let κ := ν * ρ ^ 2
    let C := M + 2 * (ν * R ^ 2)
    q ∈ Ioo a b → ContinuousOn P I → ContinuousOn P' I → ContinuousOn φ I →
    (∀ t ∈ I, ‖periodicCoreEnergyMap O (P t)‖ ≤ 1 ∧ ‖periodicCoreEnergyMap O (P' t)‖ ≤ M) →
    (∫ t in q..b, ‖φ t‖ ^ 2) ≤ S → δ ≤ |∫ t in q..b, ⟪Rj t, φ t⟫_ℝ| →
    ∃ z : ℝ → PeriodicCoreEnergySpace O,
      z b = 0 ∧ (∀ t ∈ W, HasDerivWithinAt z (A.adjoint (z t) - g t) W t) ∧
      (∀ t ∈ W, ‖z t‖ ^ 2 ≤ κ⁻¹ * C ^ 2 * ∫ v in q..b, ‖φ v‖ ^ 2) ∧
      (δ / 2 ≤ |⟪x q, z q⟫_ℝ| ∨
        ∃ packets : Finset OwnershipInteractionPacketIndex,
          (∀ k ∈ packets, k.2 ∈ J) ∧ ((δ / 2) / (4 * bound)) ^ 2 ≤
            affineBundleChargeSq hu (physicalTime scale origin q) s packets) := by
  intro a b I W c E A x B g Rj κ C hq hP hP' hφ hboundP hbudget hcharge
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
  have hsub : W ⊆ I := Icc_subset_Icc_left hq.1.le
  have hPsub : ContinuousOn P (Icc (normalizedTime scale origin start) b) := by
    rw [hclock]
    exact hP.mono hsub
  have hP'sub : ContinuousOn P' (Icc (normalizedTime scale origin start) b) := by
    rw [hclock]
    exact hP'.mono hsub
  have hφsub : ContinuousOn φ (Icc (normalizedTime scale origin start) b) := by
    rw [hclock]
    exact hφ.mono hsub
  have hboundsub : ∀ t ∈ Icc (normalizedTime scale origin start) b,
      ‖periodicCoreEnergyMap O (P t)‖ ≤ 1 ∧ ‖periodicCoreEnergyMap O (P' t)‖ ≤ M := by
    rw [hclock]
    exact fun t ht => hboundP t (hsub ht)
  have hbudgetsub : (∫ t in (normalizedTime scale origin start)..b, ‖φ t‖ ^ 2) ≤ S := by
    rw [hclock]
    exact hbudget
  have hchargesub : δ ≤ |∫ t in (normalizedTime scale origin start)..b, ⟪Rj t, φ t⟫_ℝ| := by
    rw [hclock]
    exact hcharge
  have h := hu.periodicCoreLinearResidual_endpoint_or_registered_packets (origin := origin)
    hν hmean hscale hstart hstarts hs hshorizon hδ hρ hR hM hS hbound hbudgetBound
      O hO hlo hhi P P' φ j J hcoverage hPsub hP'sub hφsub hboundsub hbudgetsub hchargesub
  simpa only [hclock] using h

end NavierStokes
