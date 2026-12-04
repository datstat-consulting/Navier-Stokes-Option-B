import PeriodicAffineStrictParentCutoff
import PeriodicFiniteClusterRegistry

open Set
open scoped Classical

namespace NavierStokes

set_option maxHeartbeats 2700000 in
/-- An active local cluster uses the record for those same labels.
    Its crossing comes at or before the observation and is strict
    before the charged window ends. -/
theorem SolvesOn.localAnnular_strictParent_of_recorded_activity
    {T ν reset horizon finish w level floor M R : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hr : 0 ≤ reset) (hhorizon : horizon < T)
    (hlevel : 0 < level) (hR : 1 ≤ R) (hFloor : floor ≤ M / 16)
    (U H : Finset OwnershipInputPacketIndex) (hHU : H ⊆ U)
    (records : Finset FloorTaylorEvent)
    (hRec : ∀ x ∈ records, x.1 ⊆ U ∧ x.2 ∈ Ioc reset horizon ∧
      hu.ownershipInputClusterPower x.1 x.2 = level ∧
      ∀ τ ∈ Ico reset x.2, hu.ownershipInputClusterPower x.1 τ < level)
    (hFind : ∀ Q ⊆ U, ∀ τ ∈ Ioc reset horizon,
      hu.ownershipInputClusterPower Q reset < level → level ≤ hu.ownershipInputClusterPower Q τ →
      ∃ v ∈ Ioc reset τ, (Q, v) ∈ records)
    (hfinish : finish ≤ horizon) (hw : w ∈ Ioo reset finish)
    (hReset : hu.ownershipInputClusterPower H reset < level)
    (hActivity : level ≤ hu.ownershipInputClusterPower H w)
    (hAnnular : ∀ n ∈ ownershipInputClusterModes H, M / 16 ≤ frequencyMagnitude n ∧ frequencyMagnitude n ≤ 4 * R) :
    let events := records.filter (fun x => ∀ n ∈ ownershipInputClusterModes x.1, floor ≤ frequencyMagnitude n)
    ∃ v ∈ Ioc reset w, (H, v) ∈ events ∧
      AffineStrictParentAtLevel hu reset finish level (H, v) ∧
      HeatInputVelocityParent u reset v R level H := by
  intro events
  have hObs : w ∈ Ioc reset horizon := ⟨hw.1, hw.2.le.trans hfinish⟩
  obtain ⟨v, hv, hrecord⟩ := hFind H hHU w hObs hReset hActivity
  obtain ⟨_, _, hValue, hFirst⟩ := hRec (H, v) hrecord
  have hne : H.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, SolvesOn.ownershipInputClusterPower, Finset.sum_empty] at hActivity
    exact hlevel.not_ge hActivity
  have hvFinish : v < finish := hv.2.trans_lt hw.2
  have hvT : v < T := (hvFinish.trans_le hfinish).trans hhorizon
  have hBand (n : WaveVector) (hn : n ∈ ownershipInputClusterModes H) : frequencyMagnitude n ≤ 4 * R :=
    (hAnnular n hn).2
  obtain ⟨test, hSupport, hSol, hUnit, hTest, hTestFirst⟩ :=
    hu.exists_velocity_test_at_input_cluster_first_crossing hr hv.1.le hvT hlevel
      (by positivity : 0 < 4 * R) H hBand hValue hFirst
  have hParent : HeatInputVelocityParent u reset v R level H :=
    ⟨hBand, hValue.ge.trans (hu.ownershipInputClusterPower_le_bandGradient ⟨hr.trans hv.1.le, hvT⟩ H),
      test, hSupport, hSol, hUnit, hTest, hTestFirst⟩
  have hFloor' : ∀ n ∈ ownershipInputClusterModes H, floor ≤ frequencyMagnitude n :=
    fun n hn => hFloor.trans (hAnnular n hn).1
  exact ⟨v, hv, Finset.mem_filter.mpr ⟨hrecord, hFloor'⟩,
    ⟨hne, ⟨hv.1, hvFinish⟩, hlevel, hValue, hFirst, R, hR, hParent⟩, hParent⟩

set_option maxHeartbeats 2900000 in
/-- The finite event registry is fixed before selecting the local
    cluster, its activity time, and its annular cutoff. -/
theorem SolvesOn.exists_preassigned_localAnnular_strictParentRegistry
    {T ν reset horizon level floor : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hr : 0 ≤ reset) (hhorizon : horizon < T)
    (hlevel : 0 < level) (U : Finset OwnershipInputPacketIndex) :
    ∃ events : Finset FloorTaylorEvent, events.card ≤ 2 ^ U.card ∧
      (∀ x ∈ events, x.1 ⊆ U ∧ x.2 ∈ Ioc reset horizon ∧
        ∀ n ∈ ownershipInputClusterModes x.1, floor ≤ frequencyMagnitude n) ∧
      ∀ {finish w M R : ℝ}, finish ≤ horizon → w ∈ Ioo reset finish →
      1 ≤ R → floor ≤ M / 16 → ∀ H ⊆ U,
      hu.ownershipInputClusterPower H reset < level →
      level ≤ hu.ownershipInputClusterPower H w →
      (∀ n ∈ ownershipInputClusterModes H, M / 16 ≤ frequencyMagnitude n ∧ frequencyMagnitude n ≤ 4 * R) →
      ∃ v ∈ Ioc reset w, (H, v) ∈ events ∧
        AffineStrictParentAtLevel hu reset finish level (H, v) ∧
        HeatInputVelocityParent u reset v R level H := by
  obtain ⟨records, hCard, hRec, hFind⟩ :=
    hu.exists_finite_input_cluster_crossing_registry (frontier := level) hr hhorizon U
  let events := records.filter (fun x => ∀ n ∈ ownershipInputClusterModes x.1, floor ≤ frequencyMagnitude n)
  refine ⟨events, (Finset.card_le_card (Finset.filter_subset _ _)).trans hCard, ?_, ?_⟩
  · intro x hx
    obtain ⟨hx', hFloor⟩ := Finset.mem_filter.mp hx
    exact ⟨(hRec x hx').1, (hRec x hx').2.1, hFloor⟩
  · intro finish w M R hfinish hw hR hFloor H hHU hReset hActivity hAnnular
    exact hu.localAnnular_strictParent_of_recorded_activity hr hhorizon hlevel hR hFloor
      U H hHU records hRec hFind hfinish hw hReset hActivity hAnnular

#print axioms SolvesOn.localAnnular_strictParent_of_recorded_activity
#print axioms SolvesOn.exists_preassigned_localAnnular_strictParentRegistry

end NavierStokes
