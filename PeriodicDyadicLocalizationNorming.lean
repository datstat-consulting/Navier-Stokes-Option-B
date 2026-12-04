import PeriodicLocalizationNorming
import PeriodicDyadicBands

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace NavierStokes

/-- The dyadic Gaussian localization acting on mean-zero periodic signals. -/
noncomputable def periodicDyadicMeanZeroAntiWick
    (a : PeriodicFramePhase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1) :
    PeriodicMeanZeroL2 →L[ℂ] PeriodicMeanZeroL2 :=
  periodicMultiscaleAntiWick (fun k => periodicGaussianWindow (periodicDyadicScale k))
    periodicDyadicBandModes periodicDyadicBand
    (fun k => lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k))
    (fun _ h => tsum_periodicDyadicBandWeight_eq_one h) a ha ha₁

/-- Positive localization on a finite collection of dyadic bands yields
    a unit norming test in the localization's range. If those bands lie in
    one annulus, every nonzero Fourier coefficient of the test does too. -/
theorem exists_periodicDyadic_annular_norming_test
    (a : PeriodicFramePhase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (ha₀ : ∀ z, 0 ≤ a z) (K : Finset ℤ)
    (hvanish : ∀ k ∉ K, ∀ z : PacketTorus × WaveVector, a (k, z) = 0)
    (lo hi : ℝ) (hband : ∀ k ∈ K, lo ≤ periodicDyadicScale k ∧ 4 * periodicDyadicScale k ≤ hi)
    (f : PeriodicMeanZeroL2) {δ : ℝ} (hδ : 0 < δ)
    (hcharge : δ ^ 2 ≤ (⟪periodicDyadicMeanZeroAntiWick a ha ha₁ f, f⟫_ℂ).re) :
    ∃ φ : PeriodicMeanZeroL2,
      (∃ v : PeriodicMeanZeroL2, periodicDyadicMeanZeroAntiWick a ha ha₁ v = φ) ∧
      ‖φ‖ = 1 ∧ δ ≤ (⟪φ, f⟫_ℂ).re ∧
      ∀ n : WaveVector, UnitAddTorus.mFourierCoeff (φ : PeriodicSignalL2) n ≠ 0 →
        lo < frequencyMagnitude n ∧ frequencyMagnitude n < hi := by
  classical
  let E := K.biUnion periodicDyadicBandModes
  have hE : ∀ k ∈ (K : Set ℤ), periodicDyadicBandModes k ⊆ E := by
    intro k hk n hn
    exact Finset.mem_biUnion.mpr ⟨k, hk, hn⟩
  obtain ⟨φ, ⟨c, hc⟩, hrange, hnorm, hpair⟩ :=
    exists_periodicMultiscale_norming_test
      (fun k => periodicGaussianWindow (periodicDyadicScale k))
      periodicDyadicBandModes periodicDyadicBand
      (fun k => lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k))
      (fun _ h => tsum_periodicDyadicBandWeight_eq_one h)
      a ha ha₁ ha₀ (K : Set ℤ) hvanish E hE f hδ hcharge
  refine ⟨φ, hrange, hnorm, hpair, ?_⟩
  intro n hn
  have hnE : n ∈ E := by
    by_contra h
    apply hn
    rw [hc, mFourierCoeff_periodicModeSynthesis, if_neg h]
  obtain ⟨k, hk, hnk⟩ := Finset.mem_biUnion.mp hnE
  have hfreq := mem_periodicDyadicBandModes.mp hnk
  exact ⟨(hband k hk).1.trans_lt hfreq.1, hfreq.2.trans_le (hband k hk).2⟩

end NavierStokes
