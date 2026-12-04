import PeriodicRecurrentBandExit

open MeasureTheory Set

namespace NavierStokes

set_option maxHeartbeats 2000000 in
/-- At a fixed regular reset, every cluster supported sufficiently high
    in frequency has input power below any prescribed positive frontier. -/
theorem SolvesOn.exists_highInput_reset_power_lt
    {T ν r frontier : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hr : r ∈ Ico 0 T) (hfrontier : 0 < frontier) :
    ∃ R ≥ (1 : ℝ), ∀ P : Finset OwnershipInputPacketIndex,
      (∀ n ∈ ownershipInputClusterModes P, R ≤ frequencyMagnitude n) →
      hu.ownershipInputClusterPower P r < frontier := by
  obtain ⟨C, hC, hdecay⟩ := hu.exists_high_bandGradient_decay_on_prefix hr.2 1
  let R := max 1 (C / frontier + 1)
  have hR : 1 ≤ R := le_max_left _ _
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hCsmall : C < frontier * R := by
    have hquot : C / frontier < R := (lt_add_of_pos_right _ zero_lt_one).trans_le (le_max_right _ _)
    simpa only [mul_comm] using (div_lt_iff₀ hfrontier).mp hquot
  refine ⟨R, hR, ?_⟩
  intro P hP
  have hpower := hu.ownershipInputClusterPower_le_bandGradient hr P
  have hdecayP := hdecay r ⟨hr.1, le_rfl⟩ hRpos (ownershipInputClusterModes P) hP
  have hbound : R ^ 2 * hu.ownershipInputClusterPower P r ≤ C := by
    calc
      _ ≤ R ^ 2 * (∑ n ∈ ownershipInputClusterModes P,
          frequencyMagnitude n ^ 2 * velocityModeEnergy (fun x => u (x, r)) n) :=
        mul_le_mul_of_nonneg_left hpower (sq_nonneg R)
      _ ≤ C := by simpa using hdecayP
  by_contra hnot
  have hfrontierPower : frontier ≤ hu.ownershipInputClusterPower P r := le_of_not_gt hnot
  have hRsq : R ≤ R ^ 2 := by nlinarith
  have hcompare : frontier * R ≤ R ^ 2 * frontier := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hfrontierPower (sq_nonneg R)
  linarith

end NavierStokes
