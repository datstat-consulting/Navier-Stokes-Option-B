import PeriodicReceiverPaddedSourceVelocityParent

open MeasureTheory Set

namespace NavierStokes

set_option maxHeartbeats 3600000 in
/-- Transpose the complete above-floor velocity test through the heat
    window. Its normalized reset pairing retains the same threshold;
    otherwise the heat window pays or produces a strictly earlier registry
    child above the physical input floor. -/
theorem SolvesOn.HasRegisteredOneSidedVelocityParent.exists_heatParent
    {T ν r s t gap H floor cutoff frontier payment : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {labels : Finset OwnershipInputPacketIndex} {records : Finset FloorTaylorEvent}
    (h : hu.HasRegisteredOneSidedVelocityParent r t gap (16 * H) floor cutoff frontier labels records)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hr : 0 ≤ r) (hs : s < T)
    (ht : t ≤ s) (hgap : 0 < gap) (hH : 0 < H) (hcutoff : 0 < cutoff)
    (hfrontier : 0 < frontier) (hpayment : 0 < payment)
    (heatInputs : TransportHeatInputRegistry hu r s (4 * cutoff) (Real.sqrt frontier / (4 * cutoff)) payment) :
    ∃ P ⊆ labels, P.Nonempty ∧ ∃ a ∈ Icc r (t - gap),
      ((a = r ∧ frontier ≤ hu.ownershipInputClusterPower P r) ∨ (P, a) ∈ records) ∧
      (HeatInputVelocityParent
          (fun z => periodicLowFrequencyVelocity (8 * floor) (fun x => u (x, z.2)) z.1)
          r a (2 * floor) frontier P ∨
        let D := ownershipInputClusterModes P
        let R := 4 * cutoff
        let A := Real.sqrt frontier / R
        let lower := 16 * H
        (∀ k ∈ D, lower ≤ frequencyMagnitude k ∧ frequencyMagnitude k ≤ R) ∧
        HeatInputVelocityParent u r a cutoff frontier P ∧
        (a = r ∨ ∃ v : WaveVector → ComplexVelocity,
          (∀ k ∉ D, v k = 0) ∧ (∀ k, waveDot k (v k) = 0) ∧
            (∑ k ∈ D, ∑ i : Fin 3, ‖v k i‖ ^ 2) = 1 ∧
            A ≤ (periodicBandPairing D v (velocityFourierCoeff (fun x => u (x, a)))).re ∧
            (A / 2 < ‖periodicBandPairing D (fun k => heatFactor ν (a - r) k • v k)
              (velocityFourierCoeff (fun x => u (x, r)))‖ ∨
              hu.HasTransportHeatPackets D v lower R A r a ∧
              let b := ownershipHeatWindowStart ν lower A (max 1 (Real.sqrt (cellEnergy 0 u₀))) 1 r a
              (payment ≤ (dissipationMeasure T ν 0 u (Ioc b a)).toReal ∨
                hu.HasTransportHighInputRecord D lower R A r a payment (heatInputs.packets : Set OwnershipSpatialSourceIndex) ∧
                ∃ x ∈ heatInputs.queueEvents, x.1.Nonempty ∧ x.2 ∈ Ico r a ∧ x.2 < t ∧
                  (∀ k ∈ ownershipInputClusterModes x.1, H ≤ frequencyMagnitude k) ∧
                  HeatInputVelocityParent u r x.2 (transportHeatInputCutoff ν R A payment)
                    (transportHeatInputLevel ν (T - r) R A payment) x.1)))) := by
  obtain ⟨P, hP, hne, a, ha, hreg, hlow | ⟨habove, hvel⟩⟩ := h
  · exact ⟨P, hP, hne, a, ha, hreg, Or.inl hlow⟩
  let D := ownershipInputClusterModes P
  let R := 4 * cutoff
  let A := Real.sqrt frontier / R
  let lower := 16 * H
  have hband (k : WaveVector) (hk : k ∈ D) : lower ≤ frequencyMagnitude k ∧ frequencyMagnitude k ≤ R :=
    ⟨habove k hk, hvel.1 k hk⟩
  refine ⟨P, hP, hne, a, ha, hreg, Or.inr ⟨hband, hvel, ?_⟩⟩
  by_cases hresetTime : a = r
  · exact Or.inl hresetTime
  have hra := ha.1.lt_of_ne (fun he => hresetTime he.symm)
  have hat := ha.2.trans_lt (sub_lt_self _ hgap)
  have has := hat.le.trans ht
  have haT := has.trans_lt hs
  have hR : 0 < R := by dsimp only [R]; positivity
  have hA : 0 < A := div_pos (Real.sqrt_pos.mpr hfrontier) hR
  have hlower : 0 < lower := by dsimp only [lower]; positivity
  obtain ⟨_, _, v, hv, hsol, hunit, hhit, _⟩ := hvel
  refine Or.inr ⟨v, hv, hsol, hunit, hhit, ?_⟩
  by_cases hreset : A / 2 < ‖periodicBandPairing D (fun k => heatFactor ν (a - r) k • v k)
      (velocityFourierCoeff (fun x => u (x, r)))‖
  · exact Or.inl hreset
  have hpackets := hu.hasTransportHeatPackets_of_small_reset_pairing hν hmean hr hra haT hA hlower hR D
    (fun k hk => (hband k hk).1) (fun k hk => (hband k hk).2) v
    (fun k _ => hsol k) hunit (le_of_not_gt hreset) hhit
  refine Or.inr ⟨hpackets, ?_⟩
  rcases hpackets.payment_or_highInputRecord_in_registry hν hmean hlower hA hr haT hpayment hband
    (fun k _ => hsol k) hunit (fun hlo hhi => heatInputs.extracts hlo hhi has) with hpay | hinput
  · exact Or.inl hpay
  · obtain ⟨x, hx, hxne, hxt, hxlow, hxparent⟩ := SolvesOn.HasTransportHighInputRecord.exists_queueParentBefore
      heatInputs hinput hν hA hpayment hr has hs
    have hxFloor (k : WaveVector) (hk : k ∈ ownershipInputClusterModes x.1) : H ≤ frequencyMagnitude k := by
      simpa only [lower, mul_div_cancel_left₀ _ (by norm_num : (16 : ℝ) ≠ 0)] using hxlow k hk
    exact Or.inr ⟨hinput, x, hx, hxne, hxt, hxt.2.trans hat, hxFloor, hxparent⟩

#print axioms SolvesOn.HasRegisteredOneSidedVelocityParent.exists_heatParent

end NavierStokes
