import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# The short-time Fourier transform on Euclidean space

The frequency variable is measured in cycles, so the Fourier phase is
`exp (-2π i ⟪x, ξ⟫)` and the phase-space measure is product Lebesgue measure.
The Moyal identity is first proved for Schwartz signals and windows.
-/

open MeasureTheory
open scoped ENNReal FourierTransform SchwartzMap InnerProductSpace

namespace NavierStokes

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [SecondCountableTopology E]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [SecondCountableTopology E] in
private theorem window_hasTemperateGrowth (ψ : 𝓢(E, ℂ)) (y : E) :
    Function.HasTemperateGrowth (fun x => (starRingEnd ℂ) (ψ (x - y))) := by
  have hshift : Function.HasTemperateGrowth (fun x : E => x - y) :=
    Function.HasTemperateGrowth.id.sub (Function.HasTemperateGrowth.const y)
  exact Complex.conjCLE.toContinuousLinearMap.hasTemperateGrowth.comp
    (ψ.hasTemperateGrowth.comp hshift)

private noncomputable def windowedSignal (ψ : 𝓢(E, ℂ)) (y : E) : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x => (starRingEnd ℂ) (ψ (x - y)))

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [SecondCountableTopology E] in
private theorem windowedSignal_apply (ψ f : 𝓢(E, ℂ)) (y x : E) :
    windowedSignal ψ y f x = (starRingEnd ℂ) (ψ (x - y)) * f x :=
  SchwartzMap.smulLeftCLM_apply_apply (window_hasTemperateGrowth ψ y) f x

/-- Multiply a Schwartz signal by the conjugate of a translated window. -/
noncomputable abbrev shortTimeFourierWindowedSignal (ψ : 𝓢(E, ℂ)) (y : E) :
    𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ) :=
  windowedSignal ψ y

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [SecondCountableTopology E] in
theorem shortTimeFourierWindowedSignal_apply (ψ f : 𝓢(E, ℂ)) (y x : E) :
    shortTimeFourierWindowedSignal ψ y f x = (starRingEnd ℂ) (ψ (x - y)) * f x :=
  windowedSignal_apply ψ f y x

noncomputable def shortTimeFourier (ψ f : 𝓢(E, ℂ)) (z : E × E) : ℂ :=
  (𝓕 (windowedSignal ψ z.1 f)) z.2

omit [SecondCountableTopology E] in
theorem shortTimeFourier_char_integral (ψ f : 𝓢(E, ℂ)) (y ξ : E) :
    shortTimeFourier ψ f (y, ξ) = ∫ x : E,
      (𝐞 (-⟪x, ξ⟫_ℝ) : ℂ) * ((starRingEnd ℂ) (ψ (x - y)) * f x) := by
  rw [shortTimeFourier, SchwartzMap.fourier_coe, Real.fourier_eq]
  simp only [windowedSignal_apply, Circle.smul_def, smul_eq_mul]

omit [SecondCountableTopology E] in
theorem shortTimeFourier_integral (ψ f : 𝓢(E, ℂ)) (z : E × E) :
    shortTimeFourier ψ f z = ∫ x : E,
      Complex.exp (↑(-2 * Real.pi * ⟪x, z.2⟫_ℝ) * Complex.I) *
        ((starRingEnd ℂ) (ψ (x - z.1)) * f x) := by
  rw [shortTimeFourier, SchwartzMap.fourier_coe, Real.fourier_eq']
  simp only [windowedSignal_apply, smul_eq_mul]

theorem measurable_shortTimeFourier (ψ f : 𝓢(E, ℂ)) : Measurable (shortTimeFourier ψ f) := by
  let J (p : (E × E) × E) := Complex.exp (↑(-2 * Real.pi * ⟪p.2, p.1.2⟫_ℝ) * Complex.I) *
    ((starRingEnd ℂ) (ψ (p.2 - p.1.1)) * f p.2)
  have hexp : Continuous (fun p : (E × E) × E =>
      Complex.exp (↑(-2 * Real.pi * ⟪p.2, p.1.2⟫_ℝ) * Complex.I)) := by fun_prop
  have hshift : Continuous (fun p : (E × E) × E => p.2 - p.1.1) := by fun_prop
  have hJ : Continuous J := hexp.mul
    ((Complex.continuous_conj.comp (ψ.continuous.comp hshift)).mul (f.continuous.comp continuous_snd))
  have hmeas : Measurable (fun z => ∫ x, J (z, x) ∂(volume : Measure E)) :=
    hJ.measurable.stronglyMeasurable.integral_prod_right.measurable
  rw [show shortTimeFourier ψ f = (fun z => ∫ x, J (z, x) ∂(volume : Measure E)) from
    funext (shortTimeFourier_integral ψ f)]
  exact hmeas

omit [SecondCountableTopology E] in
/-- A volume-preserving linear change of coordinates transports the signal
    and the window, with the inverse adjoint acting on frequency. -/
theorem shortTimeFourier_comp_volumePreserving (ψ f : 𝓢(E, ℂ)) (F : E ≃L[ℝ] E)
    (hF : MeasurePreserving F (volume : Measure E) volume) (y ξ : E) :
    shortTimeFourier ψ f (F y, F.symm.toContinuousLinearMap.adjoint ξ) =
      shortTimeFourier (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ F ψ)
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ F f) (y, ξ) := by
  let η := F.symm.toContinuousLinearMap.adjoint ξ
  let J (x : E) := Complex.exp (↑(-2 * Real.pi * ⟪x, η⟫_ℝ) * Complex.I) *
    ((starRingEnd ℂ) (ψ (x - F y)) * f x)
  rw [shortTimeFourier_integral, shortTimeFourier_integral]
  change (∫ x : E, J x) = _
  rw [← hF.integral_comp F.toHomeomorph.measurableEmbedding J]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  have hw : ⟪F x, η⟫_ℝ = ⟪x, ξ⟫_ℝ := by
    rw [show ⟪F x, η⟫_ℝ = ⟪F.symm (F x), ξ⟫_ℝ from F.symm.toContinuousLinearMap.adjoint_inner_right (F x) ξ,
      F.symm_apply_apply]
  simp only [J, hw, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, map_sub]

omit [SecondCountableTopology E] in
theorem lintegral_sq_fourier_schwartz (g : 𝓢(E, ℂ)) :
    (∫⁻ ξ : E, ‖(𝓕 g) ξ‖ₑ ^ (2 : ℕ)) = ∫⁻ x : E, ‖g x‖ₑ ^ (2 : ℕ) := by
  have hg := (memLp_two_iff_integrable_sq_norm g.continuous.aestronglyMeasurable).mp (g.memLp 2 volume)
  have hF := (memLp_two_iff_integrable_sq_norm (𝓕 g).continuous.aestronglyMeasurable).mp
    ((𝓕 g).memLp 2 volume)
  have hf := congrArg ENNReal.ofReal (g.integral_norm_sq_fourier)
  rw [ofReal_integral_eq_lintegral_ofReal hF (Filter.Eventually.of_forall fun _ => sq_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hg (Filter.Eventually.of_forall fun _ => sq_nonneg _)] at hf
  simpa only [ENNReal.ofReal_pow (norm_nonneg _) _, ofReal_norm] using hf

omit [SecondCountableTopology E] in
theorem lintegral_sq_shortTimeFourier_spatialFiber (ψ f : 𝓢(E, ℂ)) (y : E) :
    (∫⁻ ξ : E, ‖shortTimeFourier ψ f (y, ξ)‖ₑ ^ (2 : ℕ)) =
      ∫⁻ x : E, ‖f x‖ₑ ^ (2 : ℕ) * ‖ψ (x - y)‖ₑ ^ (2 : ℕ) := by
  change (∫⁻ ξ : E, ‖(𝓕 (windowedSignal ψ y f)) ξ‖ₑ ^ (2 : ℕ)) = _
  rw [lintegral_sq_fourier_schwartz]
  apply lintegral_congr
  intro x
  simp only [windowedSignal_apply, ← ofReal_norm, norm_mul, Complex.norm_conj,
    ENNReal.ofReal_mul (norm_nonneg _), mul_pow, mul_comm]

/-- Moyal's identity with an arbitrary Schwartz window. -/
theorem lintegral_sq_shortTimeFourier (ψ f : 𝓢(E, ℂ)) :
    (∫⁻ z : E × E, ‖shortTimeFourier ψ f z‖ₑ ^ (2 : ℕ) ∂(volume.prod volume)) =
      (∫⁻ x : E, ‖f x‖ₑ ^ (2 : ℕ)) * (∫⁻ y : E, ‖ψ y‖ₑ ^ (2 : ℕ)) := by
  have hψ : Measurable (fun y : E => ‖ψ y‖ₑ ^ (2 : ℕ)) :=
    (continuous_enorm.comp ψ.continuous).measurable.pow_const _
  have hf : Measurable (fun x : E => ‖f x‖ₑ ^ (2 : ℕ)) :=
    (continuous_enorm.comp f.continuous).measurable.pow_const _
  have hswap : Measurable (Function.uncurry (fun y x : E => ‖f x‖ₑ ^ (2 : ℕ) * ‖ψ (x - y)‖ₑ ^ (2 : ℕ))) :=
    (hf.comp measurable_snd).mul (hψ.comp (measurable_snd.sub measurable_fst))
  have htranslate (x : E) : (∫⁻ y : E, ‖ψ (x - y)‖ₑ ^ (2 : ℕ)) = ∫⁻ y : E, ‖ψ y‖ₑ ^ (2 : ℕ) := by
    have hpres := (measurePreserving_add_left (volume : Measure E) x).comp
      (volume : Measure E).measurePreserving_neg
    simpa only [Function.comp_apply, sub_eq_add_neg] using hpres.lintegral_comp hψ
  calc
    _ = ∫⁻ y : E, ∫⁻ ξ : E, ‖shortTimeFourier ψ f (y, ξ)‖ₑ ^ (2 : ℕ) :=
      lintegral_prod _ (((continuous_enorm.measurable.comp (measurable_shortTimeFourier ψ f)).pow_const _).aemeasurable)
    _ = ∫⁻ y : E, ∫⁻ x : E, ‖windowedSignal ψ y f x‖ₑ ^ (2 : ℕ) := by
      exact lintegral_congr fun y => lintegral_sq_fourier_schwartz (windowedSignal ψ y f)
    _ = ∫⁻ y : E, ∫⁻ x : E, ‖f x‖ₑ ^ (2 : ℕ) * ‖ψ (x - y)‖ₑ ^ (2 : ℕ) := by
      apply lintegral_congr
      intro y
      apply lintegral_congr
      intro x
      simp only [windowedSignal_apply, ← ofReal_norm, norm_mul, Complex.norm_conj,
        ENNReal.ofReal_mul (norm_nonneg _), mul_pow, mul_comm]
    _ = ∫⁻ x : E, ∫⁻ y : E, ‖f x‖ₑ ^ (2 : ℕ) * ‖ψ (x - y)‖ₑ ^ (2 : ℕ) :=
      lintegral_lintegral_swap hswap.aemeasurable
    _ = _ := by
      have hd (x : E) : (∫⁻ y : E, ‖f x‖ₑ ^ (2 : ℕ) * ‖ψ (x - y)‖ₑ ^ (2 : ℕ)) =
          ‖f x‖ₑ ^ (2 : ℕ) * (∫⁻ y : E, ‖ψ y‖ₑ ^ (2 : ℕ)) := by
        have hm : Measurable (fun y : E => ‖ψ (x - y)‖ₑ ^ (2 : ℕ)) :=
          hψ.comp (continuous_const.sub continuous_id).measurable
        rw [lintegral_const_mul _ hm, htranslate]
      simp only [hd]
      exact lintegral_mul_const _ hf

abbrev SignalL2 (E : Type*) [MeasureSpace E] : Type _ := ↥(Lp ℂ 2 (volume : Measure E))

abbrev PhaseL2 (E : Type*) [MeasureSpace E] : Type _ :=
  ↥(Lp ℂ 2 ((volume : Measure E).prod (volume : Measure E)))

theorem eLpNorm_two_eq_lintegral_sq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (f : X → ℂ) :
    eLpNorm f 2 μ = (∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ) ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) (by simp)]
  simp only [ENNReal.toReal_ofNat]
  simp_rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]

theorem memLp_shortTimeFourier (ψ f : 𝓢(E, ℂ)) :
    MemLp (shortTimeFourier ψ f) 2 ((volume : Measure E).prod volume) := by
  refine ⟨(measurable_shortTimeFourier ψ f).aestronglyMeasurable, ?_⟩
  rw [eLpNorm_two_eq_lintegral_sq, lintegral_sq_shortTimeFourier]
  apply ENNReal.rpow_lt_top_of_nonneg (by norm_num)
  have hfin (g : 𝓢(E, ℂ)) : (∫⁻ x, ‖g x‖ₑ ^ (2 : ℕ) ∂(volume : Measure E)) < ∞ := by
    have hi := (memLp_two_iff_integrable_sq_norm g.continuous.aestronglyMeasurable).mp (g.memLp 2 volume)
    simpa only [ENNReal.ofReal_pow (norm_nonneg _) _, ofReal_norm] using hi.lintegral_lt_top
  exact (ENNReal.mul_lt_top (hfin f) (hfin ψ)).ne

private noncomputable def schwartzPhaseAnalysis (ψ : 𝓢(E, ℂ)) : 𝓢(E, ℂ) →ₗ[ℂ] PhaseL2 E where
  toFun f := (memLp_shortTimeFourier ψ f).toLp (shortTimeFourier ψ f)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(memLp_shortTimeFourier ψ (f + g)).coeFn_toLp,
      (memLp_shortTimeFourier ψ f).coeFn_toLp, (memLp_shortTimeFourier ψ g).coeFn_toLp,
      Lp.coeFn_add ((memLp_shortTimeFourier ψ f).toLp (shortTimeFourier ψ f))
        ((memLp_shortTimeFourier ψ g).toLp (shortTimeFourier ψ g))] with z hfg hf hg hadd
    rw [hfg, hadd]
    change shortTimeFourier ψ (f + g) z =
      ((memLp_shortTimeFourier ψ f).toLp (shortTimeFourier ψ f)) z +
      ((memLp_shortTimeFourier ψ g).toLp (shortTimeFourier ψ g)) z
    rw [hf, hg]
    simp only [shortTimeFourier, ← SchwartzMap.fourierTransformCLM_apply ℂ, map_add, SchwartzMap.add_apply]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(memLp_shortTimeFourier ψ (c • f)).coeFn_toLp, (memLp_shortTimeFourier ψ f).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_shortTimeFourier ψ f).toLp (shortTimeFourier ψ f))] with z hcf hf hsmul
    simp only [RingHom.id_apply]
    rw [hcf, hsmul]
    change shortTimeFourier ψ (c • f) z = c • ((memLp_shortTimeFourier ψ f).toLp (shortTimeFourier ψ f)) z
    rw [hf]
    simp only [shortTimeFourier, ← SchwartzMap.fourierTransformCLM_apply ℂ, map_smul, SchwartzMap.smul_apply]

private theorem norm_schwartzPhaseAnalysis (ψ : 𝓢(E, ℂ))
    (hψ : (∫⁻ y : E, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1) (f : 𝓢(E, ℂ)) :
    ‖schwartzPhaseAnalysis ψ f‖ = ‖f.toLp 2 (volume : Measure E)‖ := by
  change ‖(memLp_shortTimeFourier ψ f).toLp (shortTimeFourier ψ f)‖ = _
  rw [Lp.norm_toLp, SchwartzMap.norm_toLp, eLpNorm_two_eq_lintegral_sq, eLpNorm_two_eq_lintegral_sq,
    lintegral_sq_shortTimeFourier, hψ, mul_one]

omit [SecondCountableTopology E] in
private theorem denseRange_schwartzSignal :
    DenseRange (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure E)) :=
  SchwartzMap.denseRange_toLpCLM (by simp)

private noncomputable def shortTimeFourierL2Map (ψ : 𝓢(E, ℂ)) : SignalL2 E →L[ℂ] PhaseL2 E :=
  (schwartzPhaseAnalysis ψ).extendOfNorm (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure E)).toLinearMap

private theorem shortTimeFourierL2Map_toLp (ψ : 𝓢(E, ℂ))
    (hψ : (∫⁻ y : E, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1) (f : 𝓢(E, ℂ)) :
    shortTimeFourierL2Map ψ (f.toLp 2 (volume : Measure E)) = schwartzPhaseAnalysis ψ f :=
  LinearMap.extendOfNorm_eq denseRange_schwartzSignal
    ⟨1, fun g => by simpa only [one_mul] using (norm_schwartzPhaseAnalysis ψ hψ g).le⟩ f

/-- The isometric extension of the short-time Fourier transform to all of `L²`. -/
noncomputable def shortTimeFourierIsometry (ψ : 𝓢(E, ℂ))
    (hψ : (∫⁻ y : E, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1) : SignalL2 E →ₗᵢ[ℂ] PhaseL2 E where
  toLinearMap := (shortTimeFourierL2Map ψ).toLinearMap
  norm_map' f := denseRange_schwartzSignal.induction_on f
    (isClosed_eq (shortTimeFourierL2Map ψ).continuous.norm continuous_norm) fun g => by
    change ‖shortTimeFourierL2Map ψ (g.toLp 2 (volume : Measure E))‖ = _
    rw [shortTimeFourierL2Map_toLp ψ hψ, norm_schwartzPhaseAnalysis ψ hψ]
    rfl

theorem shortTimeFourierIsometry_toLp (ψ : 𝓢(E, ℂ))
    (hψ : (∫⁻ y : E, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1) (f : 𝓢(E, ℂ)) :
    shortTimeFourierIsometry ψ hψ (f.toLp 2 (volume : Measure E)) =ᶠ[ae ((volume : Measure E).prod volume)]
      shortTimeFourier ψ f := by
  change (shortTimeFourierL2Map ψ (f.toLp 2 (volume : Measure E)) : E × E → ℂ) =ᶠ[_] _
  rw [shortTimeFourierL2Map_toLp ψ hψ]
  exact (memLp_shortTimeFourier ψ f).coeFn_toLp

omit [SecondCountableTopology E] in
theorem affine_measurePreserving_of_det_one (F : E ≃L[ℝ] E)
    (hdet : LinearMap.det F.toLinearEquiv.toLinearMap = 1) :
    MeasurePreserving F (volume : Measure E) volume := by
  refine ⟨F.continuous.measurable, ?_⟩
  have hn : LinearMap.det F.toLinearEquiv.toLinearMap ≠ 0 := hdet.trans_ne one_ne_zero
  have hm := (volume : Measure E).map_linearMap_addHaar_eq_smul_addHaar hn
  simpa [hdet] using hm

omit [SecondCountableTopology E] in
theorem affine_inverse_adjoint_measurePreserving_of_det_one (F : E ≃L[ℝ] E)
    (hdet : LinearMap.det F.toLinearEquiv.toLinearMap = 1) :
    MeasurePreserving F.symm.toContinuousLinearMap.adjoint (volume : Measure E) volume := by
  let A := F.toLinearEquiv.toLinearMap
  let Ainv := F.symm.toLinearEquiv.toLinearMap
  have hcomp : A.comp Ainv = LinearMap.id := by
    ext x
    exact F.apply_symm_apply x
  have hinv := congrArg LinearMap.det hcomp
  change LinearMap.det A = 1 at hdet
  rw [LinearMap.det_comp, hdet, one_mul, LinearMap.det_id] at hinv
  let B := stdOrthonormalBasis ℝ E
  have hadj : LinearMap.det Ainv.adjoint = 1 := by
    rw [← LinearMap.det_toMatrix B.toBasis Ainv.adjoint, LinearMap.toMatrix_adjoint,
      Matrix.det_conjTranspose, LinearMap.det_toMatrix, hinv, star_one]
  have hAinv : Ainv.toContinuousLinearMap = F.symm.toContinuousLinearMap := by ext x; rfl
  rw [← hAinv, ← LinearMap.adjoint_toContinuousLinearMap]
  refine ⟨Ainv.adjoint.toContinuousLinearMap.continuous.measurable, ?_⟩
  have hm := (volume : Measure E).map_linearMap_addHaar_eq_smul_addHaar (hadj.trans_ne one_ne_zero)
  simpa [hadj] using hm

omit [SecondCountableTopology E] in
theorem lintegral_sq_schwartz_pullback (ψ : 𝓢(E, ℂ)) (F : E ≃L[ℝ] E)
    (hF : MeasurePreserving F (volume : Measure E) volume) :
    (∫⁻ y : E, ‖SchwartzMap.compCLMOfContinuousLinearEquiv ℂ F ψ y‖ₑ ^ (2 : ℕ)) =
      ∫⁻ y : E, ‖ψ y‖ₑ ^ (2 : ℕ) := by
  rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
  exact hF.lintegral_comp ((continuous_enorm.comp ψ.continuous).measurable.pow_const _)

/-- The covariant phase analysis identity extends from Schwartz signals to
    the entire Hilbert space. Both pullbacks use their invariant measures. -/
theorem shortTimeFourierIsometry_pullback (ψ : 𝓢(E, ℂ))
    (hψ : (∫⁻ y : E, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1) (F : E ≃L[ℝ] E)
    (hF : MeasurePreserving F (volume : Measure E) volume)
    (hη : MeasurePreserving F.symm.toContinuousLinearMap.adjoint (volume : Measure E) volume)
    (f : SignalL2 E) :
    let ψF := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ F ψ
    shortTimeFourierIsometry ψF ((lintegral_sq_schwartz_pullback ψ F hF).trans hψ)
        (Lp.compMeasurePreserving F hF f) =
      Lp.compMeasurePreserving (Prod.map F F.symm.toContinuousLinearMap.adjoint) (hF.prod hη)
        (shortTimeFourierIsometry ψ hψ f) := by
  intro ψF
  let hψF : (∫⁻ y : E, ‖ψF y‖ₑ ^ (2 : ℕ)) = 1 := (lintegral_sq_schwartz_pullback ψ F hF).trans hψ
  let U : SignalL2 E →ₗᵢ[ℂ] SignalL2 E := Lp.compMeasurePreservingₗᵢ ℂ F hF
  let κ : E × E → E × E := Prod.map F F.symm.toContinuousLinearMap.adjoint
  let hκ : MeasurePreserving κ ((volume : Measure E).prod volume) (volume.prod volume) := hF.prod hη
  let P : PhaseL2 E →ₗᵢ[ℂ] PhaseL2 E := Lp.compMeasurePreservingₗᵢ ℂ κ hκ
  let VF := shortTimeFourierIsometry ψF hψF
  let V := shortTimeFourierIsometry ψ hψ
  change VF (U f) = P (V f)
  refine denseRange_schwartzSignal.induction_on (p := fun w : SignalL2 E => VF (U w) = P (V w)) f
    (isClosed_eq (VF.continuous.comp U.continuous) (P.continuous.comp V.continuous)) ?_
  intro g
  let gF := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ F g
  have hU : U (g.toLp 2 (volume : Measure E)) = gF.toLp 2 (volume : Measure E) := by
    change Lp.compMeasurePreserving F hF ((g.memLp 2 volume).toLp g) = _
    rw [Lp.toLp_compMeasurePreserving (g.memLp 2 volume) hF]
    apply Lp.ext
    have h1 := ((g.memLp 2 volume).comp_measurePreserving hF).coeFn_toLp
    have h2 := (gF.memLp 2 volume).coeFn_toLp
    have he : (⇑g ∘ ⇑F) =ᶠ[ae (volume : Measure E)] ⇑gF :=
      Filter.Eventually.of_forall fun x => by simp [gF, SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
    exact h1.trans (he.trans h2.symm)
  change VF (U (g.toLp 2 (volume : Measure E))) = P (V (g.toLp 2 (volume : Measure E)))
  rw [hU]
  apply Lp.ext
  have h1 := shortTimeFourierIsometry_toLp ψF hψF gF
  have h2 := Lp.coeFn_compMeasurePreserving (V (g.toLp 2 (volume : Measure E))) hκ
  have h3 := (shortTimeFourierIsometry_toLp ψ hψ g).comp_tendsto hκ.quasiMeasurePreserving.tendsto_ae
  have he : shortTimeFourier ψF gF =ᶠ[ae ((volume : Measure E).prod (volume : Measure E))]
      shortTimeFourier ψ g ∘ κ := Filter.Eventually.of_forall fun z =>
    (shortTimeFourier_comp_volumePreserving ψ g F hF z.1 z.2).symm
  exact h1.trans (he.trans (h3.symm.trans h2.symm))

end

end NavierStokes
