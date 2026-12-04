import AnnularCutoffTail
import ShortTimeFourierAdjointIntegral
import ShortTimeFourierAtomKernel

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Signal" => Lp ℂ 2 vol
private noncomputable abbrev phaseVol := Measure.prod vol vol

set_option maxHeartbeats 1350000 in
/-- An atom localized to a compact spatial cutoff has an integrable
    majorant in its center, uniform in modulation. -/
theorem exists_integrable_shortTimeLocalizedAtom_majorant
    (χ ψ : 𝓢(V, ℂ)) (hχ : HasCompactSupport χ) :
    ∃ B : V → ℝ, Integrable B vol ∧ (∀ y, 0 ≤ B y) ∧
      ∀ z : V × V, ‖schwartzCutoffL2 χ (shortTimeFourierAtom ψ z)‖ ≤ B z.1 := by
  obtain ⟨R, hR⟩ := hχ.exists_bound_of_continuousOn continuous_id.continuousOn
  let M := max 0 R
  let C := (1 + M) ^ (4 : ℕ) * 2 ^ (4 : ℕ) *
    (SchwartzMap.seminorm ℂ 0 0 ψ + SchwartzMap.seminorm ℂ 4 0 ψ)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  let b (y : V) := C * ((1 + ‖y‖)⁻¹ ^ (4 : ℕ))
  let u := (χ.memLp 2 vol).toLp χ
  have hB (y : V) : 0 ≤ b y := by dsimp only [b]; positivity
  have hDim : (Module.finrank ℝ V : ℝ) < 4 := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
    norm_num
  have hDecay : Integrable (fun y : V => (1 + ‖y‖)⁻¹ ^ (4 : ℕ)) vol := by
    have he (y : V) : (1 + ‖y‖) ^ (-(4 : ℝ)) = (1 + ‖y‖)⁻¹ ^ (4 : ℕ) := by
      rw [Real.rpow_neg (by positivity), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, inv_pow]
    simpa only [he] using (integrable_one_add_norm (μ := vol) (r := 4) hDim)
  refine ⟨fun y => ‖u‖ * b y, (hDecay.const_mul C).const_mul ‖u‖,
    fun y => mul_nonneg (norm_nonneg u) (hB y), ?_⟩
  intro z
  let w := schwartzCutoffL2 χ (shortTimeFourierAtom ψ z)
  have hPoint : ∀ᵐ x ∂vol, ‖w x‖ ≤ ‖((b z.1 : ℂ) • (u : V → ℂ)) x‖ := by
    filter_upwards [coeFn_schwartzCutoffL2 χ (shortTimeFourierAtom ψ z), ae_norm_shortTimeFourierAtom ψ z,
      (χ.memLp 2 vol).coeFn_toLp] with x hcut hAtom hu
    change ‖w x‖ ≤ ‖(b z.1 : ℂ) • u x‖
    rw [hcut, norm_smul, hAtom, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hB z.1), hu]
    by_cases hz : χ x = 0
    · simp [hz]
    have hx : x ∈ tsupport χ := subset_tsupport χ hz
    have hX : ‖x‖ ≤ M := (hR x hx).trans (le_max_right _ _)
    have hDisp := cutoff_weight_displacement_le 4 (le_max_left 0 R) (x := z.1) (y := x) hX
    rw [norm_sub_rev] at hDisp
    have hψ : (1 + ‖x - z.1‖ ^ (4 : ℕ)) * ‖ψ (x - z.1)‖ ≤
        SchwartzMap.seminorm ℂ 0 0 ψ + SchwartzMap.seminorm ℂ 4 0 ψ := by
      rw [add_mul, one_mul]
      exact add_le_add (SchwartzMap.norm_le_seminorm ℂ ψ _) (SchwartzMap.norm_pow_mul_le_seminorm ℂ ψ 4 _)
    have hb : ‖ψ (x - z.1)‖ ≤ b z.1 := by
      have hk : 0 < (1 + ‖z.1‖) ^ (4 : ℕ) := by positivity
      change ‖ψ (x - z.1)‖ ≤ C * ((1 + ‖z.1‖)⁻¹ ^ (4 : ℕ))
      rw [inv_pow, ← div_eq_mul_inv]
      apply (le_div_iff₀ hk).2
      calc
        _ = (1 + ‖z.1‖) ^ (4 : ℕ) * ‖ψ (x - z.1)‖ := mul_comm _ _
        _ ≤ (1 + M) ^ (4 : ℕ) * 2 ^ (4 : ℕ) * (1 + ‖x - z.1‖ ^ (4 : ℕ)) * ‖ψ (x - z.1)‖ :=
          mul_le_mul_of_nonneg_right hDisp (norm_nonneg _)
        _ ≤ C := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hψ (by positivity)
    rw [mul_comm ‖χ x‖]
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  have hCompare := ENNReal.toReal_mono ((Lp.memLp u).const_smul (b z.1 : ℂ)).eLpNorm_lt_top.ne
    (eLpNorm_mono_ae (p := (2 : ℝ≥0∞)) hPoint)
  rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (hB z.1), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (hB z.1)] at hCompare
  change ‖w‖ ≤ b z.1 * ‖u‖ at hCompare
  simpa only [w, mul_comm] using hCompare

set_option maxHeartbeats 1100000 in
/-- Compact modulation support and a coefficient frontier give a
    physical cutoff velocity bound independent of the uncut L² norm. -/
theorem exists_norm_shortTimeLocalizedVelocity_le_of_phaseFrontier
    (χ ψ : 𝓢(V, ℂ)) (hχ : HasCompactSupport χ)
    (hψ : (∫⁻ x : V, ‖ψ x‖ₑ ^ (2 : ℕ)) = 1) {K : Set V} (hK : IsCompact K) :
    ∃ C ≥ (0 : ℝ), ∀ (u : Signal) {M : ℝ}, 0 ≤ M →
      (∀ᵐ z ∂phaseVol, z.2 ∉ K → (shortTimeFourierIsometry ψ hψ u) z = 0) →
      (∀ᵐ z ∂phaseVol.restrict (univ ×ˢ K), ‖shortTimeFourierIsometry ψ hψ u z‖ ≤ M) →
      ‖schwartzCutoffL2 χ u‖ ≤ M * C := by
  obtain ⟨B, hB, hB₀, hDom⟩ := exists_integrable_shortTimeLocalizedAtom_majorant χ ψ hχ
  let L : Signal →L[ℂ] Signal := schwartzCutoffL2CLM χ
  let D : Set (V × V) := univ ×ˢ K
  have hD : MeasurableSet D := MeasurableSet.univ.prod hK.isClosed.measurableSet
  letI : IsFiniteMeasure (Measure.restrict vol K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hBound : IntegrableOn (fun z : V × V => B z.1) D phaseVol := by
    change Integrable (fun z : V × V => B z.1) ((Measure.prod vol vol).restrict (univ ×ˢ K))
    rw [← Measure.prod_restrict, Measure.restrict_univ]
    simpa only [mul_one] using hB.mul_prod (integrable_const (μ := Measure.restrict vol K) (1 : ℝ))
  have hAtom : IntegrableOn (fun z => ‖L (shortTimeFourierAtom ψ z)‖) D phaseVol :=
    hBound.mono' ((L.continuous.comp (continuous_shortTimeFourierAtom ψ)).norm.aestronglyMeasurable)
      (Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hDom z)
  refine ⟨∫ z in D, ‖L (shortTimeFourierAtom ψ z)‖ ∂phaseVol,
    integral_nonneg (fun z => norm_nonneg _), ?_⟩
  intro u M _ hSupport hCap
  exact norm_localized_shortTimeFourierVelocity_le_of_phaseFrontier ψ hψ hD L u
    (hSupport.mono fun z hz hOut => hz fun hzK => hOut ⟨mem_univ _, hzK⟩) hCap hAtom

/-- Compact bands for the input and the window give a uniform localized
    snapshot cap from the coherent coefficient frontier. -/
theorem exists_norm_shortTimeLocalizedVelocity_le_of_bandedPhaseFrontier
    (χ ψ : 𝓢(V, ℂ)) (hχ : HasCompactSupport χ)
    (hψ : (∫⁻ x : V, ‖ψ x‖ₑ ^ (2 : ℕ)) = 1) {Ku Kψ : Set V}
    (huBand : IsCompact Ku) (hψBand : IsCompact Kψ) (hWindow : ∀ ξ ∉ Kψ, (𝓕 ψ : 𝓢(V, ℂ)) ξ = 0) :
    let K := (fun x : V × V => x.1 - x.2) '' (Ku ×ˢ Kψ)
    ∃ C ≥ (0 : ℝ), ∀ (u : Signal) {M : ℝ}, 0 ≤ M →
      (∀ᵐ ξ ∂vol, ξ ∉ Ku → (𝓕 u : Signal) ξ = 0) →
      (∀ᵐ z ∂phaseVol.restrict (univ ×ˢ K), ‖shortTimeFourierIsometry ψ hψ u z‖ ≤ M) →
      ‖schwartzCutoffL2 χ u‖ ≤ M * C := by
  intro K
  have hK : IsCompact K := (huBand.prod hψBand).image (continuous_fst.sub continuous_snd)
  obtain ⟨C, hC, hBound⟩ := exists_norm_shortTimeLocalizedVelocity_le_of_phaseFrontier χ ψ hχ hψ hK
  exact ⟨C, hC, fun u _ hM hu hCap => hBound u hM
    (ae_shortTimeFourierIsometry_eq_zero_outside_modulation ψ hψ u hu hWindow) hCap⟩

end NavierStokes
