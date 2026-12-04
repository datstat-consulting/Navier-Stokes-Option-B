import PeriodicCoreStopping

open MeasureTheory Set

namespace NavierStokes

/-- Above the cutoff fixed at the regular reset, either every intermediate
    dyadic shell stays under the normalized energy frontier throughout the
    block or the actual solution pays for a first hit inside that block. -/
theorem SolvesOn.exists_intermediate_dyadic_energyCap_or_paid_interval
    {T ν reset δ : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hreset : reset ∈ Ico 0 T) (hδ : 0 < δ) (base : Space) :
    ∃ P₀ ≥ (1 : ℝ), ∀ {P M q : ℝ}, P₀ ≤ P → reset ≤ q → q < T →
      (∀ t ∈ Icc reset q, ∀ j : ℤ, P ≤ periodicDyadicScale j → periodicDyadicScale j < M →
        periodicDyadicScale j * ∑ k ∈ periodicDyadicBandModes j,
          velocityModeEnergy (fun x => u (x, t)) k ≤ δ ^ 2) ∨
        ∃ j : ℤ, ∃ w : PaidStoppingInterval (dissipationMeasure T ν base u) T (annularCorePayment ν δ),
          P ≤ periodicDyadicScale j ∧ periodicDyadicScale j < M ∧
          reset < w.left ∧ w.right ≤ q ∧ w.scale = periodicDyadicScale j ∧
          δ ^ 2 = w.scale * ∑ k ∈ periodicDyadicBandModes j,
            velocityModeEnergy (fun x => u (x, w.right)) k := by
  obtain ⟨P₀, hP₀, hsmall⟩ := hu.exists_small_band_reset hreset (sq_pos_of_pos hδ)
  refine ⟨P₀, hP₀, ?_⟩
  intro P M q hP _hq hqT
  by_cases hcap : ∀ t ∈ Icc reset q, ∀ j : ℤ, P ≤ periodicDyadicScale j → periodicDyadicScale j < M →
      periodicDyadicScale j * ∑ k ∈ periodicDyadicBandModes j,
        velocityModeEnergy (fun x => u (x, t)) k ≤ δ ^ 2
  · exact Or.inl hcap
  push Not at hcap
  obtain ⟨t, ht, j, hjP, hjM, hjhit⟩ := hcap
  have hj₀ := hP.trans hjP
  have hjone : 1 ≤ periodicDyadicScale j := hP₀.trans hj₀
  have hjlo : ∀ k ∈ periodicDyadicBandModes j, periodicDyadicScale j ≤ frequencyMagnitude k :=
    fun k hk => (mem_periodicDyadicBandModes.mp hk).1.le
  have hjreset := (hsmall (periodicDyadicScale j) (periodicDyadicBandModes j) hj₀ hjlo).trans_le
    (div_le_self (sq_nonneg δ) hjone)
  obtain ⟨w, hwleft, hwright, hwscale, hwenergy⟩ := hu.exists_paid_annular_core_interval_of_small_reset
    hmean hν (periodicDyadicScale_pos j) hδ hreset.1 ht.1 (ht.2.trans_lt hqT) (periodicDyadicBandModes j)
    (periodicDyadicBandModes_zero_notMem j) hjlo (fun k hk => (mem_periodicDyadicBandModes.mp hk).2.le)
    base hjreset hjhit.le
  exact Or.inr ⟨j, w, hjP, hjM, hwleft, hwright.trans ht.2, hwscale, by simpa only [hwscale] using hwenergy⟩

end NavierStokes
