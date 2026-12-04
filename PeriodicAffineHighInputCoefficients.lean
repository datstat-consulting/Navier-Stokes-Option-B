import PeriodicAffineHighVelocityThreshold
import PeriodicAffineTwoSeriesIntegral

open Filter MeasureTheory Set

namespace NavierStokes

/-- The selected first input and a fixed vector coordinate. -/
noncomputable def affineHighFirstInputCoefficient
    (c : WaveVector → ComplexVelocity) (S : Set WaveVector) (j : Fin 3)
    (p : WaveVector × Fin 3) : ℂ := by
  classical
  exact if p.1 ∈ S ∧ p.2 = j then c p.1 p.2 else 0

/-- The unrestricted second input at a fixed vector coordinate. -/
noncomputable def affineHighSecondInputCoefficient
    (c : WaveVector → ComplexVelocity) (i : Fin 3) (p : WaveVector × Fin 3) : ℂ := by
  classical
  exact if p.2 = i then c p.1 p.2 else 0

/-- The two coordinate-indexed inputs inherit absolute Fourier summability. -/
theorem affineHighInputCoefficients_summable
    {u : Space → Space} (hu : SmoothPeriodicSolenoidal u) (S : Set WaveVector) (j i : Fin 3) :
    Summable (fun p => ‖affineHighFirstInputCoefficient (velocityFourierCoeff u) S j p‖) ∧
    Summable (fun p => ‖affineHighSecondInputCoefficient (velocityFourierCoeff u) i p‖) := by
  classical
  let c := velocityFourierCoeff u
  let M (p : WaveVector × Fin 3) := ‖c p.1‖
  have hc : Summable (fun n => ‖c n‖) := by
    simpa only [c, waveWeight, pow_zero, one_mul] using summable_weighted_velocityFourierCoeff hu 0
  have hM : Summable M := by
    refine (summable_prod_of_nonneg (fun p => norm_nonneg (c p.1))).mpr
      ⟨fun n => (hasSum_fintype _).summable, ?_⟩
    simpa only [M, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hc.mul_left 3
  constructor
  · apply hM.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro p
    by_cases h : p.1 ∈ S ∧ p.2 = j
    · simpa [affineHighFirstInputCoefficient, h, M, c] using norm_le_pi_norm (c p.1) p.2
    · simp [affineHighFirstInputCoefficient, h, M]
  · apply hM.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro p
    by_cases h : p.2 = i
    · simpa [affineHighSecondInputCoefficient, h, M, c] using norm_le_pi_norm (c p.1) p.2
    · simp [affineHighSecondInputCoefficient, h, M]

/-- The selected coordinate-indexed series is the same scalar Fourier
    series written over the physical frequency lattice. -/
theorem affineHighFirstInput_series_eq
    {u : Space → Space} (hu : SmoothPeriodicSolenoidal u)
    (S : Set WaveVector) (j : Fin 3) (x : Space) :
    (∑' p : WaveVector × Fin 3, affineHighFirstInputCoefficient (velocityFourierCoeff u) S j p *
      modeCharacter p.1 x) =
      ∑' n : WaveVector, (S.indicator (fun n => velocityFourierCoeff u n j * modeCharacter n x)) n := by
  classical
  let a := affineHighFirstInputCoefficient (velocityFourierCoeff u) S j
  have ha : Summable (fun p => ‖a p‖) := (affineHighInputCoefficients_summable hu S j 0).1
  have hsum : Summable (fun p => a p * modeCharacter p.1 x) := Summable.of_norm (by
    simpa only [norm_mul, norm_modeCharacter, mul_one] using ha)
  rw [hsum.tsum_prod]
  apply tsum_congr
  intro n
  rw [tsum_fintype]
  by_cases hn : n ∈ S <;> simp [a, affineHighFirstInputCoefficient, hn]

/-- The unrestricted coordinate-indexed series recovers the corresponding
    physical velocity component. -/
theorem affineHighSecondInput_series_eq
    {u : Space → Space} (hu : SmoothPeriodicSolenoidal u) (i : Fin 3) (x : Space) :
    (∑' p : WaveVector × Fin 3, affineHighSecondInputCoefficient (velocityFourierCoeff u) i p *
      modeCharacter p.1 x) = (u x i : ℂ) := by
  classical
  let b := affineHighSecondInputCoefficient (velocityFourierCoeff u) i
  have hb : Summable (fun p => ‖b p‖) := (affineHighInputCoefficients_summable hu ∅ 0 i).2
  have hsum : Summable (fun p => b p * modeCharacter p.1 x) := Summable.of_norm (by
    simpa only [norm_mul, norm_modeCharacter, mul_one] using hb)
  rw [hsum.tsum_prod]
  have heq : (∑' n : WaveVector, ∑' k : Fin 3, b (n, k) * modeCharacter n x) =
      ∑' n : WaveVector, velocityFourierCoeff u n i * modeCharacter n x := by
    apply tsum_congr
    intro n
    rw [tsum_fintype]
    simp [b, affineHighSecondInputCoefficient]
  rw [heq]
  have h := congrFun (velocityFourierSeries_initial hu x) i
  simpa only [velocityFourierSeries, scalarFourierSeries, complexifyVelocity_apply] using h

end NavierStokes
