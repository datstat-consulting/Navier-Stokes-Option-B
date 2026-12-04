import PeriodicCoreLinearPacketConversion

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

set_option maxHeartbeats 4000000 in
/-- Apply the linear-residual endpoint-or-packet conversion on the actual
    backward crossing window. -/
theorem SolvesOn.periodicCoreLinearResidual_at_crossing_endpoint_or_packets
    {T ν scale origin r s q δ ρ R M S : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hscale : 0 < scale) (hr : 0 ≤ r) (hs : s < T)
    (hδ : 0 < δ) (hρ : 0 < ρ) (hR : 0 ≤ R) (hM : 0 ≤ M) (hS : 0 ≤ S)
    (O : Finset WaveVector) (hO : 0 ∉ O)
    (hlo : ∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k) (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale)
    (P P' : ℝ → ModeState O →L[ℝ] ModeState O) (φ : ℝ → PeriodicCoreEnergySpace O) (j : Fin 2) :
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
    let bound := Real.sqrt (360 * R) * κ⁻¹ * C * Real.sqrt S
    q ∈ Ioo a b → ContinuousOn P I → ContinuousOn P' I → ContinuousOn φ I →
    (∀ t ∈ I, ‖periodicCoreEnergyMap O (P t)‖ ≤ 1 ∧ ‖periodicCoreEnergyMap O (P' t)‖ ≤ M) →
    (∫ t in q..b, ‖φ t‖ ^ 2) ≤ S →
    δ ≤ |∫ t in q..b, ⟪Rj t, φ t⟫_ℝ| →
    ∃ z : ℝ → PeriodicCoreEnergySpace O,
      z b = 0 ∧ (∀ t ∈ W, HasDerivWithinAt z (A.adjoint (z t) - g t) W t) ∧
      (∀ t ∈ W, ‖z t‖ ^ 2 ≤ κ⁻¹ * C ^ 2 * ∫ v in q..b, ‖φ v‖ ^ 2) ∧
      (δ / 2 ≤ |⟪x q, z q⟫_ℝ| ∨
        ∃ packets : Finset OwnershipInteractionPacketIndex,
          (δ / 2) ^ 2 / 2 ≤ bound ^ 2 * affineBundleChargeSq hu (physicalTime scale origin q) s packets) := by
  intro a b I W c E A x B g Rj κ C bound hq hP hP' hφ hbound hbudget hcharge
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
    exact fun t ht => hbound t (hsub ht)
  have hchargesub : δ ≤ |∫ t in (normalizedTime scale origin start)..b, ⟪Rj t, φ t⟫_ℝ| := by
    rw [hclock]
    exact hcharge
  have h := hu.exists_periodicCoreLinearResidual_endpoint_or_packets (origin := origin)
    hν hmean hscale hstart hstarts hs hδ hρ hR hM O hO hlo hhi P P' φ j
      hPsub hP'sub hφsub hboundsub hchargesub
  simp only [hclock] at h
  obtain ⟨z, hzterm, hzder, hzbound, hchoice⟩ := h
  refine ⟨z, hzterm, hzder, hzbound, ?_⟩
  rcases hchoice with hreset | ⟨packets, hpackets⟩
  · exact Or.inl hreset
  · right
    refine ⟨packets, ?_⟩
    have hκ : 0 < κ := by dsimp only [κ]; positivity
    have hC : 0 ≤ C := by dsimp only [C]; positivity
    have hactual : 0 ≤ Real.sqrt (360 * R) * κ⁻¹ * C * Real.sqrt (∫ t in q..b, ‖φ t‖ ^ 2) := by positivity
    have htest : Real.sqrt (360 * R) * κ⁻¹ * C * Real.sqrt (∫ t in q..b, ‖φ t‖ ^ 2) ≤ bound := by
      dsimp only [bound]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hbudget) (by positivity)
    have hmass : 0 ≤ affineBundleChargeSq hu (physicalTime scale origin q) s packets := by
      unfold affineBundleChargeSq
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact hpackets.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hactual htest 2) hmass)

end NavierStokes
