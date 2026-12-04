import AnnularRecurrentParent

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NavierStokes

/-- Keep the exact packet-input cluster at its earlier first crossing. -/
theorem SolvesOn.earlier_velocity_cluster_crossing_of_short_band_packets {T ν r a q scale ratio d duration : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hscale : 0 < scale) (hratio : 0 < ratio) (hr : 0 ≤ r) (hra : r ≤ a) (haq : a < q) (hq : q < T)
    (hd : 0 < d) (hduration : 0 < duration) (hlen : scale ^ 2 * (q - a) ≤ duration)
    (P : Finset OwnershipInteractionPacketIndex)
    (hP : ∀ z ∈ P, (ownershipInputPacketModes z.2.1 ∩ annularCutoffModes (ratio * scale)).Nonempty ∧
      (ownershipInputPacketModes z.2.2 ∩ annularCutoffModes (ratio * scale)).Nonempty)
    (hpack : d ^ 2 ≤ ∑ z ∈ P, ‖∫ t in Ioc a q, ⟪ownershipInteractionPacketAtom (r := a) (s := q) z t,
      normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2) :
    let frontier := d / (4 * Real.sqrt duration)
    cellIntegral 0 (gradientSquared (fun x => u (x, r))) < scale * frontier →
    ∃ p ∈ Ioo r q,
      hu.ownershipInputClusterPower (recurrentOwnershipInputs P) p = scale * frontier ∧
      (∀ t ∈ Ico r p, hu.ownershipInputClusterPower (recurrentOwnershipInputs P) t < scale * frontier) ∧
      AnnularVelocityTestAt u (ownershipInputClusterModes (recurrentOwnershipInputs P))
        r p scale ratio (Real.sqrt frontier / (4 * ratio)) frontier := by
  intro frontier hreset
  let S := recurrentOwnershipInputs P
  let D := ownershipInputClusterModes S
  have hband (n : WaveVector) (hn : n ∈ D) : frequencyMagnitude n ≤ 4 * ratio * scale := by
    simpa only [mul_assoc] using frequencyMagnitude_le_of_mem_recurrentOwnershipInputModes hP hn
  obtain ⟨t, ht, hforce⟩ := hu.earlier_inputCluster_of_short_ownership_charge (C := 1)
    (hr.trans hra) haq hq hd zero_lt_one hscale hduration hlen P
      (by simpa only [Complex.ofReal_one, one_smul] using hpack)
  have hhit : scale * frontier ≤ hu.ownershipInputClusterPower S t := by simpa only [div_one] using hforce
  have hresetS : hu.ownershipInputClusterPower S r < scale * frontier :=
    (hu.ownershipInputClusterPower_le_gradientSquared ⟨hr, hra.trans_lt (haq.trans hq)⟩ S 0).trans_lt hreset
  obtain ⟨p, hp, hpEq, hfirst⟩ := exists_first_crossing (hra.trans ht.1.le)
    ((hu.continuousOn_ownershipInputClusterPower (ht.2.trans hq) S).mono (Icc_subset_Icc_left hr)) hresetS hhit
  have hpq := hp.2.trans_lt ht.2
  have hfrontier : 0 < frontier := by dsimp only [frontier]; positivity
  exact ⟨p, ⟨hp.1, hpq⟩, hpEq, hfirst, hu.annularVelocityTestAt_of_inputClusterFirstCrossing
    hscale hratio hfrontier hr hp.1.le (hpq.trans hq) S hband hpEq hfirst⟩


end NavierStokes
