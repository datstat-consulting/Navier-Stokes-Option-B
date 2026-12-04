import PeriodicEuclideanConvolution
import PeriodicRecordedAffineAnnularSolenoidalProjection
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

open Filter MeasureTheory
open scoped FourierTransform InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

private theorem modeCharacter_affine_euclidean (L : V →L[ℝ] V) (c : Space)
    (k : WaveVector) (y : V) :
    modeCharacter k (c + chart (L y)) =
      modeCharacter k c * (↑(𝐞 ⟪y, L.adjoint (euclideanWaveVector k)⟫_ℝ) : ℂ) := by
  have hNeg : euclideanWaveVector (-k) = -euclideanWaveVector k := by
    ext i
    exact Int.cast_neg _
  have hChar : modeCharacter k (chart (L y)) =
      (↑(𝐞 ⟪y, L.adjoint (euclideanWaveVector k)⟫_ℝ) : ℂ) := by
    simpa only [neg_neg, hNeg, inner_neg_right, ContinuousLinearMap.adjoint_inner_right] using
      modeCharacter_neg_euclideanWaveVector (-k) (L y)
  rw [show modeCharacter k (c + chart (L y)) =
      modeCharacter k c * modeCharacter k (chart (L y)) by
      simp only [modeCharacter, map_add, Complex.exp_add], hChar]

/-- Modulating a Euclidean cutoff by a physical torus mode shifts its
    Fourier transform by the affine image of that mode's frequency. -/
theorem integral_cutoff_affine_mode
    (χ : 𝓢(V, ℂ)) (L : V →L[ℝ] V) (c : Space) (k : WaveVector) (ξ : V) :
    (∫ y : V, (↑(𝐞 (-⟪y, ξ⟫_ℝ)) : ℂ) * (χ y * modeCharacter k (c + chart (L y)))) =
      modeCharacter k c * (𝓕 χ : 𝓢(V, ℂ)) (ξ - L.adjoint (euclideanWaveVector k)) := by
  let f (y : V) := 𝐞 (-⟪y, ξ - L.adjoint (euclideanWaveVector k)⟫_ℝ) • χ y
  calc
    _ = ∫ y, modeCharacter k c * f y := by
      apply integral_congr_ae
      refine .of_forall fun y => ?_
      change (↑(𝐞 (-⟪y, ξ⟫_ℝ)) : ℂ) * (χ y * modeCharacter k (c + chart (L y))) =
        modeCharacter k c * (𝐞 (-⟪y, ξ - L.adjoint (euclideanWaveVector k)⟫_ℝ) • χ y)
      rw [modeCharacter_affine_euclidean]
      have hPhase :
          (↑(𝐞 (-⟪y, ξ - L.adjoint (euclideanWaveVector k)⟫_ℝ)) : ℂ) =
            (↑(𝐞 (-⟪y, ξ⟫_ℝ)) : ℂ) * (↑(𝐞 ⟪y, L.adjoint (euclideanWaveVector k)⟫_ℝ) : ℂ) := by
        rw [inner_sub_right, neg_sub, sub_eq_neg_add, AddChar.map_add_eq_mul, Circle.coe_mul]
      simp only [Circle.smul_def, smul_eq_mul, hPhase]
      ring
    _ = modeCharacter k c * (∫ y, f y) := integral_const_mul _ _
    _ = _ := by rw [SchwartzMap.fourier_coe, Real.fourier_eq]

set_option maxHeartbeats 2500000 in
/-- The Euclidean transform of a cut-off periodic Fourier synthesis is
    the series of shifted cutoff transforms in the actual affine chart. -/
theorem fourier_cutoff_affine_periodicSeries
    (χ : 𝓢(V, ℂ)) (L : V →L[ℝ] V) (c : Space)
    (a : WaveVector → ℂ) (ha : Summable (fun k => ‖a k‖)) (ξ : V) :
    𝓕 (fun y : V => χ y * ∑' k, a k * modeCharacter k (c + chart (L y))) ξ =
      ∑' k, a k * modeCharacter k c * (𝓕 χ : 𝓢(V, ℂ)) (ξ - L.adjoint (euclideanWaveVector k)) := by
  let g (k : WaveVector) (y : V) := (↑(𝐞 (-⟪y, ξ⟫_ℝ)) : ℂ) *
    (χ y * modeCharacter k (c + chart (L y))) * a k
  have hgNorm (k : WaveVector) (y : V) : ‖g k y‖ = ‖χ y‖ * ‖a k‖ := by
    simp only [g, norm_mul, Circle.norm_coe, norm_modeCharacter, mul_one, one_mul]
  have hgi (k : WaveVector) : Integrable (g k) := by
    refine (χ.integrable.norm.mul_const ‖a k‖).mono' ?_ (.of_forall fun y => (hgNorm k y).le)
    apply Continuous.aestronglyMeasurable
    exact ((continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      ((continuous_id.inner continuous_const).neg))).mul
      (χ.continuous.mul ((smooth_modeCharacter k).continuous.comp
        (continuous_const.add (chart.continuous.comp L.continuous))))).mul continuous_const
  have hgSum : Summable (fun k => ∫ y, ‖g k y‖) := by
    simp_rw [hgNorm, integral_mul_const]
    exact ha.mul_left _
  have hgSeries (y : V) :
      (∑' k, g k y) = (↑(𝐞 (-⟪y, ξ⟫_ℝ)) : ℂ) *
        (χ y * ∑' k, a k * modeCharacter k (c + chart (L y))) := by
    simp_rw [g, show ∀ k : WaveVector,
      (↑(𝐞 (-⟪y, ξ⟫_ℝ)) : ℂ) * (χ y * modeCharacter k (c + chart (L y))) * a k =
        ((↑(𝐞 (-⟪y, ξ⟫_ℝ)) : ℂ) * χ y) * (a k * modeCharacter k (c + chart (L y))) from
          fun _ => by ring, tsum_mul_left, mul_assoc]
  have hgInt (k : WaveVector) :
      (∫ y, g k y) = a k * modeCharacter k c *
        (𝓕 χ : 𝓢(V, ℂ)) (ξ - L.adjoint (euclideanWaveVector k)) := by
    rw [show (∫ y, g k y) =
        (∫ y : V, (↑(𝐞 (-⟪y, ξ⟫_ℝ)) : ℂ) *
          (χ y * modeCharacter k (c + chart (L y)))) * a k from integral_mul_const _ _,
      integral_cutoff_affine_mode]
    ring
  calc
    _ = ∫ y, ∑' k, g k y := by
      rw [Real.fourier_eq]
      apply integral_congr_ae
      exact .of_forall fun y => by simpa only [Circle.smul_def, smul_eq_mul] using (hgSeries y).symm
    _ = ∑' k, ∫ y, g k y := (integral_tsum_of_summable_integral_norm hgi hgSum).symm
    _ = _ := tsum_congr hgInt

private theorem summable_norm_velocityComponent {w : Space → Space}
    (hw : SmoothPeriodicSolenoidal w) (i : Fin 3) :
    Summable (fun k => ‖velocityFourierCoeff w k i‖) := by
  have hs : Summable (fun k => ‖velocityFourierCoeff w k‖) := by
    simpa only [waveWeight, pow_zero, one_mul] using summable_weighted_velocityFourierCoeff hw 0
  exact hs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => norm_le_pi_norm (velocityFourierCoeff w k) i)

set_option maxHeartbeats 2500000 in
/-- Cutting off the physical velocity minus its symmetric annular
    section leaves precisely the discarded lattice modes in the shifted
    cutoff transform. The formula holds for any affine root slice. -/
theorem fourier_cutoff_affine_annularExterior
    (χ : 𝓢(V, ℂ)) (L : V →L[ℝ] V) (c : Space)
    {w : Space → Space} (hw : SmoothPeriodicSolenoidal w)
    (O : Finset WaveVector) (hsym : ∀ k, -k ∈ O ↔ k ∈ O) (i : Fin 3) (ξ : V) :
    let wO := periodicTerminalAnnularVelocity O w
    let a (k : WaveVector) := if k ∈ O then 0 else velocityFourierCoeff w k i
    𝓕 (fun y : V => χ y * ((w (c + chart (L y)) i : ℂ) - (wO (c + chart (L y)) i : ℂ))) ξ =
      ∑' k, a k * modeCharacter k c * (𝓕 χ : 𝓢(V, ℂ)) (ξ - L.adjoint (euclideanWaveVector k)) := by
  classical
  intro wO a
  have hwO := smoothPeriodicSolenoidal_periodicTerminalAnnularVelocity hw O
  have hComp (k : WaveVector) : a k = velocityFourierCoeff w k i - velocityFourierCoeff wO k i := by
    rw [show velocityFourierCoeff wO k = _ from velocityFourierCoeff_periodicTerminalAnnularVelocity hw O hsym k]
    by_cases hk : k ∈ O <;> simp [a, hk]
  have ha : Summable (fun k => ‖a k‖) := by
    refine (summable_norm_velocityComponent hw i).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    intro k
    by_cases hk : k ∈ O <;> simp [a, hk]
  have hseries (x : Space) :
      (∑' k, a k * modeCharacter k x) = (w x i : ℂ) - (wO x i : ℂ) := by
    have hs {v : Space → Space} (hv : SmoothPeriodicSolenoidal v) :
        Summable (fun k => velocityFourierCoeff v k i * modeCharacter k x) := by
      apply Summable.of_norm
      simpa only [norm_mul, norm_modeCharacter, mul_one] using summable_norm_velocityComponent hv i
    simp_rw [hComp, sub_mul]
    rw [(hs hw).tsum_sub (hs hwO)]
    exact congrArg₂ (· - ·) (congrFun (velocityFourierSeries_initial hw x) i)
      (congrFun (velocityFourierSeries_initial hwO x) i)
  simpa only [hseries] using fourier_cutoff_affine_periodicSeries χ L c a ha ξ

end NavierStokes
