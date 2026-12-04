import AntiWick
import AnnularCutoffTail

/-!
# Frequency tails of anti-Wick masks

Fourier covariance of the short-time Fourier transform identifies the
energy seen by a mask in a fixed frequency band with a weighted Fourier
energy. The weight is the mass of the translated window spectrum in that
band.
-/

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)

private noncomputable def shortTimePhase (t : ℝ) : ℂ := (𝐞 t : Circle)

private theorem shortTimePhase_add (x y : ℝ) :
    shortTimePhase (x + y) = shortTimePhase x * shortTimePhase y := by
  simp only [shortTimePhase, AddChar.map_add_eq_mul, Circle.coe_mul]

private theorem shortTimePhase_conj (t : ℝ) :
    (starRingEnd ℂ) (shortTimePhase t) = shortTimePhase (-t) := by
  simp only [shortTimePhase, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

private theorem continuous_shortTimePhase : Continuous shortTimePhase :=
  continuous_subtype_val.comp Real.continuous_fourierChar

private theorem shortTimePhase_norm (t : ℝ) : ‖shortTimePhase t‖ = 1 :=
  Circle.norm_coe _

private theorem inverseFourier_modulated_window (ψ : 𝓢(V, ℂ)) (y ξ η : V) :
    𝓕⁻ (fun x => shortTimePhase (-⟪x, ξ⟫_ℝ) * (starRingEnd ℂ) (ψ (x - y))) η =
      (shortTimePhase (-⟪y, ξ⟫_ℝ) * shortTimePhase ⟪η, y⟫_ℝ) *
        (starRingEnd ℂ) ((𝓕 ψ : 𝓢(V, ℂ)) (η - ξ)) := by
  let J (x : V) := shortTimePhase ⟪x, η⟫_ℝ *
    (shortTimePhase (-⟪x, ξ⟫_ℝ) * (starRingEnd ℂ) (ψ (x - y)))
  let c := shortTimePhase (-⟪y, ξ⟫_ℝ) * shortTimePhase ⟪η, y⟫_ℝ
  let L (x : V) := shortTimePhase (-⟪x, η - ξ⟫_ℝ) * ψ x
  rw [Real.fourierInv_eq, SchwartzMap.fourier_coe, Real.fourier_eq]
  change (∫ x, J x) = c * (starRingEnd ℂ) (∫ x, L x)
  calc
    _ = ∫ x, J (x + y) := (integral_add_right_eq_self J y).symm
    _ = ∫ x, c * (starRingEnd ℂ) (L x) := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [J, L, c, add_sub_cancel_right, inner_add_left, inner_sub_right, neg_add_rev,
        map_mul, shortTimePhase_conj, neg_neg]
      simp only [sub_eq_add_neg, shortTimePhase_add]
      rw [show ⟪η, y⟫_ℝ = ⟪y, η⟫_ℝ from real_inner_comm _ _]
      ring
    _ = c * (∫ x, (starRingEnd ℂ) (L x)) :=
      integral_const_mul (μ := (volume : Measure V)) c (fun x => (starRingEnd ℂ) (L x))
    _ = _ := congrArg (c * ·) (integral_conj (μ := (volume : Measure V)) (f := L))

/-- Fourier transforms exchange the time and frequency variables in the
    STFT, with a unimodular factor. -/
theorem shortTimeFourier_fourier_covariance (ψ f : 𝓢(V, ℂ)) (y ξ : V) :
    shortTimeFourier ψ f (y, ξ) = (𝐞 (-⟪y, ξ⟫_ℝ) : ℂ) *
      shortTimeFourier (𝓕 ψ) (𝓕 f) (ξ, -y) := by
  let p (x : V) := shortTimePhase (-⟪x, ξ⟫_ℝ) * (starRingEnd ℂ) (ψ (x - y))
  let fHat : 𝓢(V, ℂ) := 𝓕 f
  have hψ : Integrable (fun x : V => ψ (x - y)) := by
    exact (ψ.integrable (μ := (volume : Measure V))).comp_sub_right y
  have hp : Integrable p := by
    refine hψ.norm.mono' ?_ (Eventually.of_forall fun x => ?_)
    · have hinner : Continuous (fun x : V => ⟪x, ξ⟫_ℝ) := continuous_id.inner continuous_const
      exact ((continuous_shortTimePhase.comp hinner.neg).mul
        (Complex.continuous_conj.comp (ψ.continuous.comp (continuous_id.sub continuous_const)))).aestronglyMeasurable
    · simp only [p, norm_mul, Complex.norm_conj, shortTimePhase_norm, one_mul, le_rfl]
  have hInv (x : V) : (𝓕⁻ (fHat : V → ℂ)) x = f x := by
    rw [← SchwartzMap.fourierInv_coe]
    simp [fHat]
  rw [shortTimeFourier_char_integral, shortTimeFourier_char_integral]
  calc
    _ = ∫ x, p x • (𝓕⁻ (fHat : V → ℂ)) x := by
      exact integral_congr_ae (Eventually.of_forall fun x => by
        dsimp only
        rw [hInv]
        simp only [p, shortTimePhase, smul_eq_mul, mul_assoc])
    _ = ∫ η, (𝓕⁻ p) η • fHat η :=
      integral_inverseFourier_smul_swap (fHat.integrable (μ := (volume : Measure V))) hp
    _ = ∫ η, shortTimePhase (-⟪y, ξ⟫_ℝ) *
          (shortTimePhase (-⟪η, -y⟫_ℝ) * ((starRingEnd ℂ) ((𝓕 ψ : 𝓢(V, ℂ)) (η - ξ)) * fHat η)) := by
      refine integral_congr_ae (Eventually.of_forall fun η => ?_)
      change (𝓕⁻ p) η * fHat η = _
      rw [inverseFourier_modulated_window ψ y ξ η]
      simp only [inner_neg_right, neg_neg, shortTimePhase, fHat, mul_assoc]
    _ = _ := integral_const_mul (μ := (volume : Measure V)) _ _

/-- At fixed center frequency, the STFT energy is the signal's Fourier
    energy weighted by the corresponding translate of the window spectrum. -/
theorem lintegral_sq_shortTimeFourier_frequencyFiber (ψ f : 𝓢(V, ℂ)) (ξ : V) :
    (∫⁻ y : V, ‖shortTimeFourier ψ f (y, ξ)‖ₑ ^ (2 : ℕ)) =
      ∫⁻ η : V, ‖(𝓕 f : 𝓢(V, ℂ)) η‖ₑ ^ (2 : ℕ) * ‖(𝓕 ψ : 𝓢(V, ℂ)) (η - ξ)‖ₑ ^ (2 : ℕ) := by
  let g (y : V) := ‖shortTimeFourier (𝓕 ψ) (𝓕 f) (ξ, y)‖ₑ ^ (2 : ℕ)
  have hg : Measurable g :=
    (continuous_enorm.measurable.comp
      ((measurable_shortTimeFourier (𝓕 ψ) (𝓕 f)).comp
        (measurable_const.prodMk measurable_id))).pow_const _
  calc
    _ = ∫⁻ y : V, g (-y) := by
      apply lintegral_congr
      intro y
      rw [shortTimeFourier_fourier_covariance]
      simp only [g, ← ofReal_norm, norm_mul, Circle.norm_coe, one_mul]
    _ = ∫⁻ y : V, g y :=
      (volume : Measure V).measurePreserving_neg.lintegral_comp hg
    _ = _ := lintegral_sq_shortTimeFourier_spatialFiber (𝓕 ψ) (𝓕 f) ξ

private noncomputable def phaseFrequencyIndicator (K : Set V) (z : V × V) : ℝ :=
  K.indicator (fun _ => 1) z.2

private theorem measurable_phaseFrequencyIndicator {K : Set V} (hK : MeasurableSet K) :
    Measurable (phaseFrequencyIndicator K) :=
  (measurable_const.indicator hK).comp measurable_snd

private theorem abs_phaseFrequencyIndicator_le_one (K : Set V) (z : V × V) :
    |phaseFrequencyIndicator K z| ≤ 1 := by
  by_cases h : z.2 ∈ K <;> simp [phaseFrequencyIndicator, h]

/-- The window's Fourier energy seen by the frequency mask at a given
    signal frequency. -/
noncomputable def stftWindowBandMass (ψ : 𝓢(V, ℂ)) (K : Set V) (η : V) : ℝ≥0∞ :=
  ∫⁻ ξ in K, ‖(𝓕 ψ : 𝓢(V, ℂ)) (η - ξ)‖ₑ ^ (2 : ℕ)

theorem measurable_stftWindowBandMass (ψ : 𝓢(V, ℂ)) (K : Set V) :
    Measurable (stftWindowBandMass ψ K) := by
  have hm : Measurable (Function.uncurry
      (fun η ξ : V => ‖(𝓕 ψ : 𝓢(V, ℂ)) (η - ξ)‖ₑ ^ (2 : ℕ))) :=
    ((continuous_enorm.comp (𝓕 ψ : 𝓢(V, ℂ)).continuous).measurable.comp
      (measurable_fst.sub measurable_snd)).pow_const _
  exact hm.lintegral_prod_right (ν := (volume : Measure V).restrict K)

theorem stftWindowBandMass_le_one (ψ : 𝓢(V, ℂ)) (K : Set V)
    (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1) (η : V) : stftWindowBandMass ψ K η ≤ 1 := by
  let g (z : V) := ‖(𝓕 ψ : 𝓢(V, ℂ)) z‖ₑ ^ (2 : ℕ)
  have hg : Measurable g := (continuous_enorm.comp (𝓕 ψ : 𝓢(V, ℂ)).continuous).measurable.pow_const _
  have hpres := (measurePreserving_add_left (volume : Measure V) η).comp
    (volume : Measure V).measurePreserving_neg
  calc
    _ ≤ ∫⁻ ξ : V, g (η - ξ) := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ∫⁻ z : V, g z := by simpa only [Function.comp_apply, sub_eq_add_neg] using hpres.lintegral_comp hg
    _ = 1 := (lintegral_sq_fourier_schwartz ψ).trans hψ

/-- Square root of the window mass, used as a bounded Fourier multiplier. -/
noncomputable def stftWindowBandWeight (ψ : 𝓢(V, ℂ)) (K : Set V) (η : V) : ℝ :=
  Real.sqrt (stftWindowBandMass ψ K η).toReal

theorem measurable_stftWindowBandWeight (ψ : 𝓢(V, ℂ)) (K : Set V) :
    Measurable (stftWindowBandWeight ψ K) :=
  Real.continuous_sqrt.measurable.comp (measurable_stftWindowBandMass ψ K).ennreal_toReal

theorem abs_stftWindowBandWeight_le_one (ψ : 𝓢(V, ℂ)) (K : Set V)
    (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1) (η : V) : |stftWindowBandWeight ψ K η| ≤ 1 := by
  rw [stftWindowBandWeight, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine (Real.sqrt_le_left zero_le_one).mpr ?_
  simpa only [ENNReal.toReal_one, one_pow] using
    ENNReal.toReal_mono ENNReal.one_ne_top (stftWindowBandMass_le_one ψ K hψ η)

theorem ofReal_stftWindowBandWeight_sq (ψ : 𝓢(V, ℂ)) (K : Set V)
    (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1) (η : V) :
    ENNReal.ofReal (stftWindowBandWeight ψ K η) ^ (2 : ℕ) = stftWindowBandMass ψ K η := by
  rw [stftWindowBandWeight, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _) 2,
    Real.sq_sqrt ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (stftWindowBandMass_le_one ψ K hψ η))

private theorem lintegral_sq_L2 {X : Type*} [MeasurableSpace X] {μ : Measure X} (f : Lp ℂ 2 μ) :
    (∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ) ∂μ) = ENNReal.ofReal ‖f‖ ^ (2 : ℕ) := by
  rw [ofReal_norm, Lp.enorm_def, eLpNorm_two_eq_lintegral_sq, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private theorem lintegral_sq_shortTimeFourier_frequencyBand (ψ f : 𝓢(V, ℂ)) {K : Set V}
    (hK : MeasurableSet K) :
    (∫⁻ z : V × V, ‖(phaseFrequencyIndicator K z : ℂ) * shortTimeFourier ψ f z‖ₑ ^ (2 : ℕ)
      ∂((volume : Measure V).prod volume)) =
      ∫⁻ η : V, ‖(𝓕 f : 𝓢(V, ℂ)) η‖ₑ ^ (2 : ℕ) * stftWindowBandMass ψ K η := by
  let g (z : V × V) := ‖(phaseFrequencyIndicator K z : ℂ) * shortTimeFourier ψ f z‖ₑ ^ (2 : ℕ)
  let J (ξ : V) := ∫⁻ y : V, ‖shortTimeFourier ψ f (y, ξ)‖ₑ ^ (2 : ℕ)
  have hg : Measurable g := (continuous_enorm.measurable.comp
    ((Complex.continuous_ofReal.measurable.comp (measurable_phaseFrequencyIndicator hK)).mul
      (measurable_shortTimeFourier ψ f))).pow_const _
  have hm : Measurable (Function.uncurry (fun ξ η : V =>
      ‖(𝓕 f : 𝓢(V, ℂ)) η‖ₑ ^ (2 : ℕ) * ‖(𝓕 ψ : 𝓢(V, ℂ)) (η - ξ)‖ₑ ^ (2 : ℕ))) :=
    (((continuous_enorm.comp (𝓕 f : 𝓢(V, ℂ)).continuous).measurable.comp measurable_snd).pow_const _).mul
      (((continuous_enorm.comp (𝓕 ψ : 𝓢(V, ℂ)).continuous).measurable.comp
        (measurable_snd.sub measurable_fst)).pow_const _)
  calc
    _ = ∫⁻ ξ : V, ∫⁻ y : V, g (y, ξ) := lintegral_prod_symm g hg.aemeasurable
    _ = ∫⁻ ξ : V, K.indicator J ξ := by
      apply lintegral_congr
      intro ξ
      by_cases hξ : ξ ∈ K <;> simp [g, J, phaseFrequencyIndicator, hξ]
    _ = ∫⁻ ξ in K, J ξ := lintegral_indicator hK J
    _ = ∫⁻ ξ in K, ∫⁻ η : V, ‖(𝓕 f : 𝓢(V, ℂ)) η‖ₑ ^ (2 : ℕ) *
        ‖(𝓕 ψ : 𝓢(V, ℂ)) (η - ξ)‖ₑ ^ (2 : ℕ) :=
      lintegral_congr (lintegral_sq_shortTimeFourier_frequencyFiber ψ f)
    _ = ∫⁻ η : V, ∫⁻ ξ in K, ‖(𝓕 f : 𝓢(V, ℂ)) η‖ₑ ^ (2 : ℕ) *
        ‖(𝓕 ψ : 𝓢(V, ℂ)) (η - ξ)‖ₑ ^ (2 : ℕ) := lintegral_lintegral_swap hm.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro η
      rw [stftWindowBandMass, lintegral_const_mul]
      exact (((continuous_enorm.comp (𝓕 ψ : 𝓢(V, ℂ)).continuous).comp
        (continuous_const.sub continuous_id)).measurable.pow_const _)

/-- For every `L²` signal, the energy seen by a frequency mask in phase
    space equals the Fourier energy weighted by the window's band mass. -/
theorem norm_stft_frequencyBand_eq (ψ : 𝓢(V, ℂ)) {K : Set V}
    (hK : MeasurableSet K) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1) (u : SignalL2 V) :
    ‖realL2Multiplier (phaseFrequencyIndicator K) (measurable_phaseFrequencyIndicator hK)
        (abs_phaseFrequencyIndicator_le_one K) (shortTimeFourierIsometry ψ hψ u)‖ =
      ‖realL2Multiplier (stftWindowBandWeight ψ K) (measurable_stftWindowBandWeight ψ K)
        (abs_stftWindowBandWeight_le_one ψ K hψ) (𝓕 u)‖ := by
  let P := realL2Multiplier (phaseFrequencyIndicator K) (measurable_phaseFrequencyIndicator hK)
    (abs_phaseFrequencyIndicator_le_one K) (μ := (volume : Measure V).prod volume)
  let W := realL2Multiplier (stftWindowBandWeight ψ K) (measurable_stftWindowBandWeight ψ K)
    (abs_stftWindowBandWeight_le_one ψ K hψ) (μ := (volume : Measure V))
  let A := shortTimeFourierIsometry ψ hψ
  let T := Lp.fourierTransformₗᵢ V ℂ
  have hd : DenseRange (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure V)) :=
    SchwartzMap.denseRange_toLpCLM (by simp)
  change ‖P (A u)‖ = ‖W (T u)‖
  refine hd.induction_on u (isClosed_eq (P.continuous.comp A.continuous).norm
    (W.continuous.comp T.continuous).norm) fun f => ?_
  let f₀ := f.toLp 2 (volume : Measure V)
  change ‖P (A f₀)‖ = ‖W (𝓕 f₀)‖
  have hleft : (∫⁻ z : V × V, ‖P (A f₀) z‖ₑ ^ (2 : ℕ) ∂((volume : Measure V).prod volume)) =
      ∫⁻ z : V × V, ‖(phaseFrequencyIndicator K z : ℂ) * shortTimeFourier ψ f z‖ₑ ^ (2 : ℕ)
        ∂((volume : Measure V).prod volume) := by
    apply lintegral_congr_ae
    filter_upwards [coeFn_realL2Multiplier (measurable_phaseFrequencyIndicator hK)
      (abs_phaseFrequencyIndicator_le_one K) (A f₀), shortTimeFourierIsometry_toLp ψ hψ f] with z hz₁ hz₂
    rw [hz₁, hz₂]
  have hright : (∫⁻ η : V, ‖W (𝓕 f₀) η‖ₑ ^ (2 : ℕ)) =
      ∫⁻ η : V, ‖(𝓕 f : 𝓢(V, ℂ)) η‖ₑ ^ (2 : ℕ) * stftWindowBandMass ψ K η := by
    have hf : 𝓕 f₀ = (𝓕 f : 𝓢(V, ℂ)).toLp 2 volume := SchwartzMap.toLp_fourier_eq f
    have hval := (𝓕 f : 𝓢(V, ℂ)).coeFn_toLp 2 (volume : Measure V)
    rw [← hf] at hval
    apply lintegral_congr_ae
    filter_upwards [coeFn_realL2Multiplier (measurable_stftWindowBandWeight ψ K)
      (abs_stftWindowBandWeight_le_one ψ K hψ) (𝓕 f₀), hval] with η hη hvalη
    have hpos : 0 ≤ stftWindowBandWeight ψ K η := Real.sqrt_nonneg _
    rw [hη, hvalη, ← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos,
      ENNReal.ofReal_mul hpos, mul_pow, ofReal_norm,
      ofReal_stftWindowBandWeight_sq ψ K hψ, mul_comm]
  have hs := hleft.trans ((lintegral_sq_shortTimeFourier_frequencyBand ψ f hK).trans hright.symm)
  rw [lintegral_sq_L2, lintegral_sq_L2, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _)] at hs
  have hs' := congrArg ENNReal.toReal hs
  rw [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal (sq_nonneg _)] at hs'
  nlinarith [norm_nonneg (P (A f₀)), norm_nonneg (W (𝓕 f₀))]

/-- Duality transfers the frequency-restricted analysis estimate to the
    synthesis side of the anti-Wick operator. -/
theorem norm_weighted_fourier_shortTimeAntiWick_le (ψ : 𝓢(V, ℂ)) {K : Set V}
    (hK : MeasurableSet K) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1)
    {a : V × V → ℝ} (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (haK : ∀ z, z.2 ∉ K → a z = 0)
    {b : V → ℝ} (hb : Measurable b) {B D : ℝ} (hB : 0 < B) (hbB : ∀ ξ, |b ξ| ≤ B)
    (hD : 0 ≤ D) (hbD : ∀ ξ, |b ξ| * stftWindowBandWeight ψ K ξ ≤ D) (f : SignalL2 V) :
    ‖boundedRealL2Multiplier b hb hB hbB (𝓕 (shortTimeAntiWick ψ hψ a ha ha₁ f))‖ ≤ D * ‖f‖ := by
  let A := (shortTimeFourierIsometry ψ hψ).toContinuousLinearMap
  let T := (Lp.fourierTransformₗᵢ V ℂ).toContinuousLinearEquiv.toContinuousLinearMap
  let M := realL2Multiplier (μ := (volume : Measure V).prod volume) a ha ha₁
  let P := realL2Multiplier (μ := (volume : Measure V).prod volume)
    (phaseFrequencyIndicator K) (measurable_phaseFrequencyIndicator hK)
    (abs_phaseFrequencyIndicator_le_one K)
  let W := realL2Multiplier (μ := (volume : Measure V))
    (stftWindowBandWeight ψ K) (measurable_stftWindowBandWeight ψ K)
    (abs_stftWindowBandWeight_le_one ψ K hψ)
  let U := boundedRealL2Multiplier (μ := (volume : Measure V)) b hb hB hbB
  have hmask (g : PhaseL2 V) : ‖M g‖ ≤ ‖P g‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [coeFn_realL2Multiplier ha ha₁ g,
      coeFn_realL2Multiplier (measurable_phaseFrequencyIndicator hK)
        (abs_phaseFrequencyIndicator_le_one K) g] with z hz₁ hz₂
    rw [hz₁, hz₂]
    by_cases hz : z.2 ∈ K
    · rw [phaseFrequencyIndicator, Set.indicator_of_mem hz]
      simpa only [Complex.ofReal_one, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        using mul_le_of_le_one_left (norm_nonneg (g z)) (ha₁ z)
    · rw [haK z hz, Complex.ofReal_zero, zero_mul, norm_zero]
      exact norm_nonneg _
  have hbounded (g : SignalL2 V) : ‖W (U g)‖ ≤ D * ‖g‖ := by
    have hlp : ‖W (U g)‖ ≤ ‖(D : ℂ) • g‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [coeFn_realL2Multiplier (measurable_stftWindowBandWeight ψ K)
        (abs_stftWindowBandWeight_le_one ψ K hψ) (U g), coeFn_boundedRealL2Multiplier b hb hB hbB g,
        Lp.coeFn_smul (D : ℂ) g] with ξ hξ₁ hξ₂ hξ₃
      have hpos : 0 ≤ stftWindowBandWeight ψ K ξ := Real.sqrt_nonneg _
      rw [show W (U g) ξ = (stftWindowBandWeight ψ K ξ : ℂ) * U g ξ from hξ₁,
        show U g ξ = (b ξ : ℂ) * g ξ from hξ₂, hξ₃]
      simp only [Pi.smul_apply, norm_mul, norm_smul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hpos, abs_of_nonneg hD, ← mul_assoc]
      rw [mul_comm (stftWindowBandWeight ψ K ξ)]
      exact mul_le_mul_of_nonneg_right (hbD ξ) (norm_nonneg (g ξ))
    simpa only [norm_smul, Complex.norm_real, Real.norm_of_nonneg hD] using hlp
  have hfourier (g : SignalL2 V) : 𝓕 (T.adjoint g) = g := by
    change T (T.adjoint g) = g
    exact (congrArg (fun S : SignalL2 V →L[ℂ] SignalL2 V => T (S g))
      (Lp.fourierTransformₗᵢ V ℂ).adjoint_eq_symm).trans ((Lp.fourierTransformₗᵢ V ℂ).apply_symm_apply g)
  let L := U.comp (T.comp (A.adjoint.comp M))
  have hL : L.adjoint = M.comp (A.comp (T.adjoint.comp U)) := by
    have hM : M.adjoint = M := realL2Multiplier_adjoint_eq a ha ha₁
    have hU : U.adjoint = U := boundedRealL2Multiplier_adjoint_eq b hb hB hbB
    simp only [L, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint, hM, hU]
    rfl
  have hnorm : ‖L‖ ≤ D := by
    rw [← ContinuousLinearMap.adjoint.norm_map L, hL]
    apply ContinuousLinearMap.opNorm_le_bound _ hD
    intro v
    change ‖M (A (T.adjoint (U v)))‖ ≤ _
    calc
      _ ≤ ‖P (A (T.adjoint (U v)))‖ := hmask _
      _ = ‖W (𝓕 (T.adjoint (U v)))‖ := norm_stft_frequencyBand_eq ψ hK hψ _
      _ = ‖W (U v)‖ := by rw [hfourier]
      _ ≤ D * ‖v‖ := hbounded v
  change ‖L (A f)‖ ≤ D * ‖f‖
  exact (L.le_opNorm (A f)).trans (by
    change ‖L‖ * ‖shortTimeFourierIsometry ψ hψ f‖ ≤ _
    rw [LinearIsometry.norm_map]
    exact mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))

/-- The analysis bound also controls an unbounded Fourier weight. Bounded
    multipliers on an increasing sequence of measurable sets give the
    full weighted norm by monotone convergence. -/
theorem memLp_weighted_fourier_shortTimeAntiWick_le (ψ : 𝓢(V, ℂ)) {K : Set V}
    (hK : MeasurableSet K) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1)
    {a : V × V → ℝ} (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (haK : ∀ z, z.2 ∉ K → a z = 0)
    {b : V → ℝ} (hb : Measurable b) {D : ℝ} (hD : 0 ≤ D)
    (hbD : ∀ ξ, |b ξ| * stftWindowBandWeight ψ K ξ ≤ D) (f : SignalL2 V) :
    let v := 𝓕 (shortTimeAntiWick ψ hψ a ha ha₁ f)
    let g (ξ : V) := (b ξ : ℂ) * v ξ
    MemLp g 2 (volume : Measure V) ∧ (eLpNorm g 2 volume).toReal ≤ D * ‖f‖ := by
  classical
  let v := 𝓕 (shortTimeAntiWick ψ hψ a ha ha₁ f)
  let v₀ := (Lp.aestronglyMeasurable v).mk (v : V → ℂ)
  have hv₀ : Measurable v₀ := (Lp.aestronglyMeasurable v).stronglyMeasurable_mk.measurable
  have hvrep : (v : V → ℂ) =ᵐ[volume] v₀ := (Lp.aestronglyMeasurable v).ae_eq_mk
  let g (ξ : V) := (b ξ : ℂ) * v ξ
  let G (ξ : V) := ‖(b ξ : ℂ) * v₀ ξ‖ₑ ^ (2 : ℕ)
  let U (n : ℕ) : Set V := {ξ | |b ξ| ≤ (n : ℝ) + 1}
  have hG : Measurable G := (continuous_enorm.measurable.comp
    ((Complex.continuous_ofReal.measurable.comp hb).mul hv₀)).pow_const _
  have hU (n : ℕ) : MeasurableSet (U n) :=
    measurableSet_le (continuous_abs.measurable.comp hb) measurable_const
  have hmono : Monotone U := by
    intro m n hmn ξ hξ
    have hmn' : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
    change |b ξ| ≤ (n : ℝ) + 1
    exact (show |b ξ| ≤ (m : ℝ) + 1 from hξ).trans (by linarith)
  have hsmall (n : ℕ) : (∫⁻ ξ in U n, G ξ) ≤ ENNReal.ofReal (D * ‖f‖) ^ (2 : ℕ) := by
    let q := (U n).indicator b
    have hB : 0 < (n : ℝ) + 1 := by positivity
    have hq : Measurable q := hb.indicator (hU n)
    have hqB (ξ : V) : |q ξ| ≤ (n : ℝ) + 1 := by
      by_cases hξ : ξ ∈ U n
      · simpa only [q, Set.indicator_of_mem hξ] using (show |b ξ| ≤ (n : ℝ) + 1 from hξ)
      · simp only [q, Set.indicator_of_notMem hξ, abs_zero]
        exact hB.le
    have hqD (ξ : V) : |q ξ| * stftWindowBandWeight ψ K ξ ≤ D := by
      by_cases hξ : ξ ∈ U n
      · simpa only [q, Set.indicator_of_mem hξ] using hbD ξ
      · simp only [q, Set.indicator_of_notMem hξ, abs_zero, zero_mul]
        exact hD
    let w := boundedRealL2Multiplier q hq hB hqB v
    have hw : ‖w‖ ≤ D * ‖f‖ :=
      norm_weighted_fourier_shortTimeAntiWick_le ψ hK hψ ha ha₁ haK hq hB hqB hD hqD f
    rw [← lintegral_indicator (hU n)]
    calc
      _ = ∫⁻ ξ : V, ‖w ξ‖ₑ ^ (2 : ℕ) := by
        apply lintegral_congr_ae
        filter_upwards [coeFn_boundedRealL2Multiplier q hq hB hqB v, hvrep] with ξ hξ hrep
        rw [hξ, hrep]
        by_cases hs : ξ ∈ U n <;> simp [q, G, hs]
      _ = ENNReal.ofReal ‖w‖ ^ (2 : ℕ) := lintegral_sq_L2 w
      _ ≤ _ := pow_le_pow_left' (ENNReal.ofReal_le_ofReal hw) 2
  have hsup : (fun ξ => ⨆ n, (U n).indicator G ξ) = G := by
    funext ξ
    obtain ⟨n, hn⟩ := exists_nat_gt |b ξ|
    have hξ : ξ ∈ U n := hn.le.trans (le_add_of_nonneg_right zero_le_one)
    refine le_antisymm (iSup_le fun i => ?_) ?_
    · exact (Set.indicator_le_self' (s := U i) (f := G) fun _ _ => zero_le _) ξ
    · exact le_iSup_of_le n (by rw [Set.indicator_of_mem hξ])
  have hglobal : (∫⁻ ξ, G ξ) ≤ ENNReal.ofReal (D * ‖f‖) ^ (2 : ℕ) := by
    rw [← hsup, lintegral_iSup (fun n => hG.indicator (hU n))]
    · exact iSup_le fun n => by rw [lintegral_indicator (hU n)]; exact hsmall n
    · intro m n hmn ξ
      exact indicator_le_indicator_of_subset (hmono hmn) (fun _ => zero_le _) ξ
  have hGG : (∫⁻ ξ, ‖g ξ‖ₑ ^ (2 : ℕ)) = ∫⁻ ξ, G ξ := by
    apply lintegral_congr_ae
    filter_upwards [hvrep] with ξ hξ
    simp only [g, G, hξ]
  have hLp : eLpNorm g 2 (volume : Measure V) ≤ ENNReal.ofReal (D * ‖f‖) := by
    rw [eLpNorm_two_eq_lintegral_sq, hGG]
    refine (ENNReal.rpow_le_rpow hglobal (by norm_num)).trans_eq ?_
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hgm : AEStronglyMeasurable g volume :=
    (Complex.continuous_ofReal.measurable.comp hb).aestronglyMeasurable.mul (Lp.aestronglyMeasurable v)
  exact ⟨⟨hgm, hLp.trans_lt ENNReal.ofReal_lt_top⟩,
    by simpa only [ENNReal.toReal_ofReal (mul_nonneg hD (norm_nonneg _))] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hLp⟩

/-- The Schwartz decay of the window bounds the weighted frequency
    leakage uniformly over outer multipliers with the stated band gap. -/
theorem stftWindowBandWeight_annular_tail (ψ : 𝓢(V, ℂ)) {K : Set V} (hK : IsCompact K)
    (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1) {B : ℝ} (hB : 0 ≤ B) (N : ℕ) (s : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ (d : ℝ), 0 < d → ∀ p : V → ℝ, (∀ ξ, |1 - p ξ| ≤ B) →
      (∀ ξ η, η ∈ K → 1 - p ξ ≠ 0 → d ≤ ‖ξ - η‖) → ∀ ξ,
      |annularSobolevWeight s ξ * (1 - p ξ)| * stftWindowBandWeight ψ K ξ ≤ C * d⁻¹ ^ N := by
  obtain ⟨m, hm⟩ := annularSobolevWeight_le_pow s
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (continuous_id : Continuous (id : V → V)).continuousOn
  let φ : 𝓢(V, ℂ) := 𝓕 ψ
  let A := B * ((1 + max M 0) ^ m * 2 ^ m)
  let S := SchwartzMap.seminorm ℂ N 0 φ + SchwartzMap.seminorm ℂ (N + m) 0 φ
  let vol := ((volume : Measure V) K).toReal
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hS : 0 ≤ S := add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
  let C := A * S * Real.sqrt vol
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, fun d hd p hp hgap ξ => ?_⟩
  let r := |annularSobolevWeight s ξ * (1 - p ξ)|
  let L := A * S * d⁻¹ ^ N
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hr : 0 ≤ r := abs_nonneg _
  have hpoint (η : V) (hη : η ∈ K) : r * ‖φ (ξ - η)‖ ≤ L := by
    by_cases hz : 1 - p ξ = 0
    · simpa only [r, hz, mul_zero, abs_zero, zero_mul] using hL
    have hηM : ‖η‖ ≤ max M 0 := (hM η hη).trans (le_max_left _ _)
    have hnonneg : 0 ≤ annularSobolevWeight s ξ := by unfold annularSobolevWeight; positivity
    have hweight : r ≤ A * (1 + ‖ξ - η‖ ^ m) := by
      change |annularSobolevWeight s ξ * (1 - p ξ)| ≤ _
      rw [abs_mul, abs_of_nonneg hnonneg, mul_comm (annularSobolevWeight s ξ)]
      refine (mul_le_mul_of_nonneg_right (hp ξ) hnonneg).trans ?_
      unfold A
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hm ξ).trans
        (cutoff_weight_displacement_le m (le_max_right M 0) hηM)) hB
    have hfactor : 1 ≤ d⁻¹ ^ N * ‖ξ - η‖ ^ N := by
      rw [← mul_pow, ← one_pow (n := N)]
      apply pow_le_pow_left₀ zero_le_one
      exact (le_inv_mul_iff₀ hd).mpr (by simpa only [mul_one] using hgap ξ η hη hz)
    have hSchwartz : ‖ξ - η‖ ^ N * (1 + ‖ξ - η‖ ^ m) * ‖φ (ξ - η)‖ ≤ S := by
      calc
        _ = ‖ξ - η‖ ^ N * ‖φ (ξ - η)‖ + ‖ξ - η‖ ^ (N + m) * ‖φ (ξ - η)‖ := by
          rw [pow_add]
          ring
        _ ≤ _ := add_le_add (SchwartzMap.norm_pow_mul_le_seminorm ℂ φ N (ξ - η))
          (SchwartzMap.norm_pow_mul_le_seminorm ℂ φ (N + m) (ξ - η))
    calc
      _ ≤ A * (1 + ‖ξ - η‖ ^ m) * ‖φ (ξ - η)‖ := mul_le_mul_of_nonneg_right hweight (norm_nonneg _)
      _ ≤ A * (1 + ‖ξ - η‖ ^ m) * ‖φ (ξ - η)‖ * (d⁻¹ ^ N * ‖ξ - η‖ ^ N) :=
        le_mul_of_one_le_right (by positivity) hfactor
      _ = A * d⁻¹ ^ N * (‖ξ - η‖ ^ N * (1 + ‖ξ - η‖ ^ m) * ‖φ (ξ - η)‖) := by ring
      _ ≤ A * d⁻¹ ^ N * S := mul_le_mul_of_nonneg_left hSchwartz (by positivity)
      _ = L := by dsimp [L]; ring
  have hvol : (volume : Measure V) K ≠ ∞ := hK.measure_lt_top.ne
  have hvol_sq : ENNReal.ofReal (Real.sqrt vol) ^ (2 : ℕ) = (volume : Measure V) K := by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _) 2, Real.sq_sqrt ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal hvol
  let w := stftWindowBandWeight ψ K ξ
  have hw : 0 ≤ w := Real.sqrt_nonneg _
  have hsq : ENNReal.ofReal (r * w) ^ (2 : ℕ) ≤ ENNReal.ofReal (L * Real.sqrt vol) ^ (2 : ℕ) := by
    calc
      _ = ENNReal.ofReal r ^ (2 : ℕ) * stftWindowBandMass ψ K ξ := by
        rw [ENNReal.ofReal_mul hr, mul_pow, ofReal_stftWindowBandWeight_sq ψ K hψ]
      _ = ∫⁻ η in K, ENNReal.ofReal r ^ (2 : ℕ) * ‖φ (ξ - η)‖ₑ ^ (2 : ℕ) := by
        rw [stftWindowBandMass, lintegral_const_mul]
        exact (((continuous_enorm.comp φ.continuous).comp
          (continuous_const.sub continuous_id)).measurable.pow_const _)
      _ ≤ ∫⁻ η in K, ENNReal.ofReal L ^ (2 : ℕ) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with η hη
        rw [← mul_pow, ← ofReal_norm, ← ENNReal.ofReal_mul hr]
        exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (hpoint η hη)) 2
      _ = _ := by
        rw [lintegral_const, Measure.restrict_apply_univ, ← hvol_sq, ← mul_pow, ← ENNReal.ofReal_mul hL]
  have hsq' : (r * w) ^ 2 ≤ (L * Real.sqrt vol) ^ 2 := by
    rw [← ENNReal.ofReal_pow (mul_nonneg hr hw), ← ENNReal.ofReal_pow (mul_nonneg hL (Real.sqrt_nonneg _))]
      at hsq
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hsq
  have hle : r * w ≤ L * Real.sqrt vol :=
    (sq_le_sq₀ (mul_nonneg hr hw) (mul_nonneg hL (Real.sqrt_nonneg _))).mp hsq'
  exact hle.trans_eq (by dsimp [L, C]; ring)

/-- The complete anti-Wick synthesis tail from a frequency-supported mask
    has rapid decay in the spectral collar width in every real Sobolev order. -/
theorem shortTimeAntiWick_fourier_tail (ψ : 𝓢(V, ℂ)) {K : Set V} (hK : IsCompact K)
    (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1) {B : ℝ} (hB : 0 ≤ B) (N : ℕ) (s : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ (d : ℝ), 0 < d → ∀ (p : V → ℝ), Continuous p → (∀ ξ, |1 - p ξ| ≤ B) →
      (∀ ξ η, η ∈ K → 1 - p ξ ≠ 0 → d ≤ ‖ξ - η‖) →
      ∀ (a : V × V → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
        (∀ z, z.2 ∉ K → a z = 0) → ∀ f : SignalL2 V,
          let g (ξ : V) := ((annularSobolevWeight s ξ * (1 - p ξ) : ℝ) : ℂ) *
            (𝓕 (shortTimeAntiWick ψ hψ a ha ha₁ f)) ξ
          MemLp g 2 (volume : Measure V) ∧ (eLpNorm g 2 volume).toReal ≤ C * d⁻¹ ^ N * ‖f‖ := by
  obtain ⟨C, hC, h⟩ := stftWindowBandWeight_annular_tail ψ hK hψ hB N s
  refine ⟨C, hC, fun d hd p hp hpB hgap a ha ha₁ haK f => ?_⟩
  exact memLp_weighted_fourier_shortTimeAntiWick_le ψ hK.isClosed.measurableSet hψ ha ha₁ haK
    ((continuous_annularSobolevWeight s).mul (continuous_const.sub hp)).measurable
    (by positivity) (h d hd p hpB hgap) f

/-- The synthesis bound applies to the spatially cut off projected
    velocity with constants independent of the cutoff radius. -/
theorem shortTimeAntiWick_projected_cutoff_fourier_tail
    (ψ χ q : 𝓢(V, ℂ)) {K : Set V} (hK : IsCompact K)
    (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1) {B : ℝ} (hB : 0 ≤ B) (N : ℕ) (s : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ (d : ℝ), 0 < d → ∀ (p : V → ℝ), Continuous p → (∀ ξ, |1 - p ξ| ≤ B) →
      (∀ ξ η, η ∈ K → 1 - p ξ ≠ 0 → d ≤ ‖ξ - η‖) →
      ∀ (a : V × V → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
        (∀ z, z.2 ∉ K → a z = 0) → ∀ (R : ℝ) (hR : 1 ≤ R) (f : SignalL2 V),
          let u := schwartzCutoffL2 (dilatedSpatialCutoff χ R (zero_lt_one.trans_le hR).ne')
            (𝓕⁻ (schwartzCutoffL2 q (𝓕 f)))
          let g (ξ : V) := ((annularSobolevWeight s ξ * (1 - p ξ) : ℝ) : ℂ) *
            (𝓕 (shortTimeAntiWick ψ hψ a ha ha₁ u)) ξ
          MemLp g 2 (volume : Measure V) ∧ (eLpNorm g 2 volume).toReal ≤ C * d⁻¹ ^ N * ‖f‖ := by
  obtain ⟨C, hC, htail⟩ := shortTimeAntiWick_fourier_tail ψ hK hψ hB N s
  let Cχ := SchwartzMap.seminorm ℂ 0 0 χ
  let Cq := SchwartzMap.seminorm ℂ 0 0 q
  have hχ : 0 ≤ Cχ := apply_nonneg _ _
  have hq : 0 ≤ Cq := apply_nonneg _ _
  refine ⟨C * Cχ * Cq, by positivity, fun d hd p hp hpB hgap a ha ha₁ haK R hR f => ?_⟩
  let χR := dilatedSpatialCutoff χ R (zero_lt_one.trans_le hR).ne'
  let v : SignalL2 V := 𝓕⁻ (schwartzCutoffL2 q (𝓕 f))
  let u := schwartzCutoffL2 χR v
  have hv : ‖v‖ ≤ Cq * ‖f‖ := by
    change ‖(Lp.fourierTransformₗᵢ V ℂ).symm (schwartzCutoffL2 q (𝓕 f))‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    simpa only [Lp.norm_fourier_eq] using norm_schwartzCutoffL2_le q (𝓕 f)
  have hu : ‖u‖ ≤ Cχ * ‖v‖ := by
    have hle : ‖u‖ ≤ ‖(Cχ : ℂ) • v‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [coeFn_schwartzCutoffL2 χR v, Lp.coeFn_smul (Cχ : ℂ) v] with x hx hCx
      rw [show u x = χR x • v x from hx, hCx, Pi.smul_apply, norm_smul, norm_smul,
        Complex.norm_real, Real.norm_of_nonneg hχ]
      exact mul_le_mul_of_nonneg_right
        (by simpa only [χR, dilatedSpatialCutoff_apply] using
          SchwartzMap.norm_le_seminorm ℂ χ (R⁻¹ • x)) (norm_nonneg _)
    simpa only [norm_smul, Complex.norm_real, Real.norm_of_nonneg hχ] using hle
  have h := htail d hd p hp hpB hgap a ha ha₁ haK u
  refine ⟨h.1, h.2.trans ?_⟩
  calc
    C * d⁻¹ ^ N * ‖u‖ ≤ C * d⁻¹ ^ N * (Cχ * (Cq * ‖f‖)) :=
      mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_left hv hχ)) (by positivity)
    _ = (C * Cχ * Cq) * d⁻¹ ^ N * ‖f‖ := by ring

end NavierStokes
