import PeriodicAffineStrictHighParents
import PeriodicCoreStopping

open Filter MeasureTheory Set

namespace NavierStokes

/-- A strict cluster parent with a high, bounded frequency support forces a
    paid annular first hit before its marked crossing. The annular frontier
    and the reset estimate remain explicit. -/
theorem SolvesOn.strictParent_has_paid_annular_interval
    {T ν reset hit level cutoff lower δ : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν)
    (hmean : velocityFourierCoeff u₀ 0 = 0) (hreset : 0 ≤ reset) (hhit : hit < T)
    (hlower : 1 ≤ lower) (hδ : 0 < δ) (base : Space)
    (x : FloorTaylorEvent) (hparent : AffineStrictParentAtLevel hu reset hit level x)
    (hfloor : ∀ k ∈ ownershipInputClusterModes x.1, 4 * lower ≤ frequencyMagnitude k)
    (hcutoff : ∀ k ∈ ownershipInputClusterModes x.1, frequencyMagnitude k ≤ 4 * cutoff)
    (hcharge : 128 * cutoff * δ ^ 2 < level)
    (hsmall : ∀ j : ℤ, lower ≤ periodicDyadicScale j →
      4 * (periodicDyadicScale j * ∑ k ∈ periodicDyadicBandModes j,
        velocityModeEnergy (fun y => u (y, reset)) k) < δ ^ 2) :
    ∃ j : ℤ, ∃ w : PaidStoppingInterval (dissipationMeasure T ν base u) T (annularCorePayment ν δ),
      reset < w.left ∧ w.right ≤ x.2 ∧ w.right < hit ∧
      lower ≤ w.scale ∧ w.scale ≤ 4 * cutoff ∧ w.scale = periodicDyadicScale j ∧
      δ ^ 2 = w.scale * ∑ k ∈ periodicDyadicBandModes j,
        velocityModeEnergy (fun y => u (y, w.right)) k := by
  obtain ⟨_hne, hx, hlevel, _hcross, _hfirst, oldCutoff, _hold, hvelocity⟩ := hparent
  have hpower : level ≤ ∑ k ∈ ownershipInputClusterModes x.1,
      frequencyMagnitude k ^ 2 * velocityModeEnergy (fun y => u (y, x.2)) k := hvelocity.2.1
  have hnonempty : (ownershipInputClusterModes x.1).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at hpower
    simp only [Finset.sum_empty] at hpower
    linarith
  obtain ⟨k, hk⟩ := hnonempty
  have hLU : 4 * lower ≤ 4 * cutoff := (hfloor k hk).trans (hcutoff k hk)
  have hgradient : 2 * (4 * cutoff) * (16 * δ ^ 2) <
      ∑ k ∈ ownershipInputClusterModes x.1,
        frequencyMagnitude k ^ 2 * velocityModeEnergy (fun y => u (y, x.2)) k := by
    nlinarith only [hcharge, hpower]
  obtain ⟨j, hjlower, hjupper, hjhit⟩ := exists_dyadicBand_energy_of_gradient
    hlower hLU (ownershipInputClusterModes x.1) (fun k hk => ⟨hfloor k hk, hcutoff k hk⟩) hgradient
  obtain ⟨w, hwleft, hwright, hwscale, hwfrontier⟩ :=
    hu.exists_paid_annular_core_interval_of_small_reset hmean hν (periodicDyadicScale_pos j) hδ
      hreset hx.1.le (hx.2.trans hhit) (periodicDyadicBandModes j) (periodicDyadicBandModes_zero_notMem j)
      (fun k hk => (mem_periodicDyadicBandModes.mp hk).1.le)
      (fun k hk => (mem_periodicDyadicBandModes.mp hk).2.le) base (hsmall j hjlower) hjhit
  exact ⟨j, w, hwleft, hwright, hwright.trans_lt hx.2,
    hjlower.trans_eq hwscale.symm, hwscale.trans_le hjupper, hwscale, by simpa only [hwscale] using hwfrontier⟩

/-- For a fixed positive annular frontier, the small-reset condition can be
    fixed before the parent and its detector are selected. -/
theorem SolvesOn.exists_resetCutoff_strictParent_paid_annular_interval
    {T ν reset δ : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν)
    (hmean : velocityFourierCoeff u₀ 0 = 0) (hreset : reset ∈ Ico 0 T) (hδ : 0 < δ) (base : Space) :
    ∃ lower ≥ (1 : ℝ), ∀ {hit level cutoff : ℝ}, hit < T →
    ∀ x : FloorTaylorEvent, AffineStrictParentAtLevel hu reset hit level x →
      (∀ k ∈ ownershipInputClusterModes x.1, 4 * lower ≤ frequencyMagnitude k) →
      (∀ k ∈ ownershipInputClusterModes x.1, frequencyMagnitude k ≤ 4 * cutoff) →
      128 * cutoff * δ ^ 2 < level →
      ∃ j : ℤ, ∃ w : PaidStoppingInterval (dissipationMeasure T ν base u) T (annularCorePayment ν δ),
        reset < w.left ∧ w.right ≤ x.2 ∧ w.right < hit ∧
        lower ≤ w.scale ∧ w.scale ≤ 4 * cutoff ∧ w.scale = periodicDyadicScale j ∧
        δ ^ 2 = w.scale * ∑ k ∈ periodicDyadicBandModes j,
          velocityModeEnergy (fun y => u (y, w.right)) k := by
  obtain ⟨lower, hlower, htail⟩ := hu.exists_small_band_reset hreset (sq_pos_of_pos hδ)
  refine ⟨lower, hlower, ?_⟩
  intro hit level cutoff hhit x hparent hfloor hcutoff hcharge
  apply hu.strictParent_has_paid_annular_interval hν hmean hreset.1 hhit hlower hδ base
    x hparent hfloor hcutoff hcharge
  intro j hj
  have hjone : 1 ≤ periodicDyadicScale j := hlower.trans hj
  exact (htail (periodicDyadicScale j) (periodicDyadicBandModes j) hj
    (fun k hk => (mem_periodicDyadicBandModes.mp hk).1.le)).trans_le
      (div_le_self (sq_nonneg δ) hjone)

end NavierStokes
