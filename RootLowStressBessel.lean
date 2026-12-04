import AffineIntegrableStress
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "L¹" F:max => Lp F 1 vol
local notation "L²" F:max => Lp F 2 vol

private theorem norm_root_fourier_L1_le (q : L¹ C³) (ξ : V) :
    ‖(𝓕 (q : V → C³)) ξ‖ ≤ ‖q‖ := by
  rw [Real.fourier_eq, Lp.norm_def, eLpNorm_one_eq_lintegral_enorm,
    ← integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable q)]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall fun x => ?_))
  change ‖(↑(𝐞 (-⟪x, ξ⟫_ℝ)) : ℂ) • q x‖ = ‖q x‖
  rw [norm_smul, Circle.norm_coe, one_mul]

private theorem norm_root_derivativeSymbol_le (i : Fin 3) (ξ : V) :
    ‖besselPartialDerivativeSymbol i ξ‖ ≤ (2 * Real.pi) * ‖ξ‖ := by
  have h := norm_inner_le_norm (𝕜 := ℝ) ξ (EuclideanSpace.basisFun (Fin 3) ℝ i)
  rw [besselPartialDerivativeSymbol, norm_mul, norm_mul, Complex.norm_I, mul_one,
    norm_mul, Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_real]
  norm_num only [Complex.norm_ofNat]
  exact mul_le_mul_of_nonneg_left (by simpa only [OrthonormalBasis.norm_eq_one, mul_one] using h) (by positivity)

private theorem ae_root_stress_sum (I : Finset (Fin 3)) (f : Fin 3 → L² C³) :
    ((∑ i ∈ I, f i : L² C³) : V → C³) =ᵐ[vol] fun ξ => ∑ i ∈ I, f i ξ := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Lp.coeFn_zero (μ := vol) (p := 2) (E := C³))
  | insert i I hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [ih, Lp.coeFn_add (f i) (∑ j ∈ I, f j)] with ξ hξ hsum
    simpa only [Finset.sum_insert hi, Pi.add_apply, hξ] using hsum

private theorem ae_norm_root_weightedStressL1_le {s : ℝ} (hs : 0 ≤ s)
    (S : L¹ ComplexPressureStress) :
    ∀ᵐ ξ ∂vol,
      ‖(annularSobolevWeight (3 - s) ξ : ℂ) • besselStressDivergenceL1 S ξ‖ ≤
        3 * ((2 * Real.pi) * ‖S‖ * ‖ξ‖) := by
  let P (i : Fin 3) := (affineStressColumn i).compLpL 1 vol
  let d (i : Fin 3) := besselFluxDerivativeL1 i (P i S)
  let w (ξ : V) := annularSobolevWeight (3 - s) ξ
  have hd (i : Fin 3) : ∀ᵐ ξ ∂vol, w ξ * ‖d i ξ‖ ≤ (2 * Real.pi) * ‖S‖ * ‖ξ‖ := by
    have hp : ‖P i‖ ≤ 1 :=
      (affineStressColumn i).norm_compLpL_le.trans (norm_affineStressColumn_le i)
    have hPS : ‖P i S‖ ≤ ‖S‖ := by simpa only [one_mul] using (P i).le_of_opNorm_le hp S
    filter_upwards [coeFn_besselFluxDerivativeL1 i (P i S)] with ξ hξ
    change d i ξ = _ at hξ
    rw [hξ, norm_smul, norm_mul, Complex.norm_of_nonneg (annularSobolevWeight_pos _ _).le]
    have hw : w ξ * annularSobolevWeight (-3) ξ ≤ 1 := by
      dsimp only [w]
      rw [← annularSobolevWeight_add, show 3 - s + -3 = -s by ring, ← annularSobolevWeight_zero ξ]
      exact annularSobolevWeight_mono (neg_nonpos.mpr hs) ξ
    calc
      _ = (w ξ * annularSobolevWeight (-3) ξ) *
          (‖besselPartialDerivativeSymbol i ξ‖ * ‖(𝓕 (P i S : V → C³)) ξ‖) := by ring
      _ ≤ ‖besselPartialDerivativeSymbol i ξ‖ * ‖(𝓕 (P i S : V → C³)) ξ‖ :=
        mul_le_of_le_one_left (by positivity) hw
      _ ≤ ((2 * Real.pi) * ‖ξ‖) * ‖S‖ :=
        mul_le_mul (norm_root_derivativeSymbol_le i ξ)
          ((norm_root_fourier_L1_le (P i S) ξ).trans hPS) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hall : ∀ᵐ ξ ∂vol, ∀ i, w ξ * ‖d i ξ‖ ≤ (2 * Real.pi) * ‖S‖ * ‖ξ‖ := ae_all_iff.mpr hd
  have hsum : besselStressDivergenceL1 S = ∑ i, d i := by
    simp only [besselStressDivergenceL1, ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply, d, P]
  rw [hsum]
  filter_upwards [ae_root_stress_sum Finset.univ d, hall] with ξ hξ h
  rw [hξ, norm_smul, Complex.norm_of_nonneg (annularSobolevWeight_pos _ _).le]
  change w ξ * ‖∑ i, d i ξ‖ ≤ _
  calc
    _ ≤ w ξ * (∑ i, ‖d i ξ‖) :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (annularSobolevWeight_pos _ _).le
    _ ≤ ∑ _i : Fin 3, (2 * Real.pi) * ‖S‖ * ‖ξ‖ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp

set_option maxHeartbeats 3500000 in
/-- On the root ball of radius `r`, an integrable stress has a projected
    divergence in every negative Bessel coordinate. The two frame norms
    control the affine Leray operator. -/
theorem exists_root_lowBesselStressDivergence_of_integrable
    {s : ℝ} (hs : 0 ≤ s) {r : ℝ} (hr : 0 ≤ r)
    (G : C³ ≃L[ℂ] C³) (S : L¹ ComplexPressureStress) :
    ∃ z : L² C³,
      (z : V → C³) =ᵐ[vol] (Metric.ball (0 : V) r).indicator
        (fun ξ => (annularSobolevWeight (3 - s) ξ : ℂ) • affineBesselStressDivergenceL1 G S ξ) ∧
      ‖z‖ ≤ (‖G.symm.toContinuousLinearMap‖ * ‖G.toContinuousLinearMap‖) *
        (3 * ((2 * Real.pi) * Real.sqrt (4 * Real.pi / 3))) * (r ^ (5 / 2 : ℝ)) * ‖S‖ := by
  let B := Metric.ball (0 : V) r
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hfinite : vol B ≠ ∞ := measure_ball_ne_top
  let q := besselStressDivergenceL1 S
  let g (ξ : V) := (annularSobolevWeight (3 - s) ξ : ℂ) • q ξ
  let M := 3 * ((2 * Real.pi) * ‖S‖ * r)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  haveI : IsFiniteMeasure (Measure.restrict vol B) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hfinite.lt_top⟩
  have hg : ∀ᵐ ξ ∂(Measure.restrict vol B), ‖g ξ‖ ≤ M := by
    filter_upwards [ae_restrict_mem hB,
      ae_restrict_of_ae (ae_norm_root_weightedStressL1_le hs S)] with ξ hξ hd
    have hξr : ‖ξ‖ ≤ r :=
      (show ‖ξ‖ < r by simpa only [B, Metric.mem_ball, dist_zero_right] using hξ).le
    exact hd.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hξr (by positivity)) (by positivity))
  have hmeas : AEStronglyMeasurable g (Measure.restrict vol B) :=
    (Complex.continuous_ofReal.comp (continuous_annularSobolevWeight (3 - s))).aestronglyMeasurable.smul
      ((Lp.aestronglyMeasurable q).mono_measure Measure.restrict_le_self)
  have hgLp : MemLp g 2 (Measure.restrict vol B) := MemLp.of_bound hmeas M hg
  have hcut : MemLp (B.indicator g) 2 vol := (memLp_indicator_iff_restrict hB).2 hgLp
  let v := hcut.toLp (B.indicator g)
  let z := affineBesselLerayCoordinate G v
  have hVsq : ‖v‖ ^ 2 = ∫ ξ in B, ‖g ξ‖ ^ 2 := by
    rw [← integral_sq_norm_lp_eq, ← integral_indicator hB]
    apply integral_congr_ae
    filter_upwards [hcut.coeFn_toLp] with ξ hξ
    change v ξ = _ at hξ
    rw [hξ]
    by_cases h : ξ ∈ B <;> simp [h]
  have hnorm : ‖v‖ ≤ Real.sqrt (vol B).toReal * M := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hM)).1
    rw [hVsq, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
    calc
      _ ≤ ∫ _ξ in B, M ^ 2 := integral_mono_ae
        ((memLp_two_iff_integrable_sq_norm hmeas).1 hgLp)
        (integrableOn_const hfinite) (hg.mono fun _ hξ => pow_le_pow_left₀ (norm_nonneg _) hξ 2)
      _ = _ := by simp [smul_eq_mul, Measure.real]
  refine ⟨z, ?_, ?_⟩
  · have hq : (affineBesselStressDivergenceL1 G S : V → C³) =ᵐ[vol]
        fun ξ => affineBesselLeraySymbol G ξ (q ξ) := coeFn_affineBesselLerayCoordinate G q
    filter_upwards [coeFn_affineBesselLerayCoordinate G v, hcut.coeFn_toLp, hq] with ξ hz hv hq'
    change z ξ = _ at hz
    change v ξ = _ at hv
    rw [hz, hv]
    by_cases h : ξ ∈ B
    · rw [indicator_of_mem h, indicator_of_mem (show ξ ∈ Metric.ball (0 : V) r from h), hq']
      dsimp only [g]
      rw [map_smul]
    · rw [indicator_of_notMem h, indicator_of_notMem h, map_zero]
  · let K := ‖G.symm.toContinuousLinearMap‖ * ‖G.toContinuousLinearMap‖
    have hK : 0 ≤ K := by dsimp only [K]; positivity
    have hvol : (vol B).toReal = (4 * Real.pi / 3) * r ^ 3 := by
      rw [show B = Metric.ball (0 : V) r from rfl, EuclideanSpace.volume_ball_fin_three,
        ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr,
        ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
      ring
    have hpow : Real.sqrt (r ^ 3) * r = r ^ (5 / 2 : ℝ) := by
      rcases hr.eq_or_lt with he | hp
      · subst r
        norm_num
      have hsqrt : Real.sqrt (r ^ 3) = r ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hp.le]
        norm_num
      calc
        _ = r ^ (3 / 2 : ℝ) * r ^ (1 : ℝ) := by rw [hsqrt, Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hp]; norm_num
    calc
      ‖z‖ ≤ K * ‖v‖ :=
        (affineBesselLerayCoordinate G).le_of_opNorm_le (norm_affineBesselLerayCoordinate_le G) v
      _ ≤ K * (Real.sqrt (vol B).toReal * M) := mul_le_mul_of_nonneg_left hnorm hK
      _ = _ := by
        rw [hvol, Real.sqrt_mul (by positivity : 0 ≤ 4 * Real.pi / 3)]
        dsimp only [M, K]
        calc
          _ = (‖G.symm.toContinuousLinearMap‖ * ‖G.toContinuousLinearMap‖) *
              (3 * ((2 * Real.pi) * Real.sqrt (4 * Real.pi / 3))) *
              (Real.sqrt (r ^ 3) * r) * ‖S‖ := by ring
          _ = _ := by rw [hpow]

end NavierStokes
