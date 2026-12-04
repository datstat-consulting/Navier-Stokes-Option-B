import GradientPlancherel
import AntiWick

/-!
# Periodic packet analysis on the physical torus

The phase measure is normalized torus Haar measure times counting measure.
The packet coefficient is the actual Fourier coefficient of the windowed
signal, with the character convention of the periodic Navier–Stokes model.
-/

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace

namespace NavierStokes

abbrev PacketTorus := UnitAddTorus (Fin 3)

private noncomputable def torusHaar : Measure PacketTorus := volume

private instance : IsFiniteMeasure torusHaar := by unfold torusHaar; infer_instance
private instance : torusHaar.IsAddLeftInvariant := by unfold torusHaar; infer_instance
private instance : torusHaar.IsNegInvariant := by unfold torusHaar; infer_instance

private theorem unitCircleHaar_eq_volume : @volume UnitAddCircle instMeasureSpaceUnitAddCircle =
    @volume UnitAddCircle (AddCircle.measureSpace 1) := by
  change AddCircle.haarAddCircle = _
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  norm_num

attribute [local instance] instMeasureSpaceUnitAddCircle

private theorem packetTorusVolume_eq_haar : (volume : Measure PacketTorus) = torusHaar := by
  change Measure.pi (fun _ : Fin 3 => @volume UnitAddCircle instMeasureSpaceUnitAddCircle) =
    Measure.pi (fun _ : Fin 3 => @volume UnitAddCircle (AddCircle.measureSpace 1))
  simp only [unitCircleHaar_eq_volume]

local instance : IsFiniteMeasure (volume : Measure PacketTorus) := by
  rw [packetTorusVolume_eq_haar]
  infer_instance

local instance : (volume : Measure PacketTorus).IsAddLeftInvariant := by
  rw [packetTorusVolume_eq_haar]
  infer_instance

local instance : (volume : Measure PacketTorus).IsNegInvariant := by
  rw [packetTorusVolume_eq_haar]
  infer_instance

abbrev PeriodicSignalL2 : Type := ↥(Lp ℂ 2 (volume : Measure PacketTorus))

noncomputable def periodicTorusMeasure : Measure PacketTorus := volume

noncomputable def periodicPacketMeasure : Measure (PacketTorus × WaveVector) :=
  (volume : Measure PacketTorus).prod Measure.count

instance : SFinite periodicPacketMeasure := by
  unfold periodicPacketMeasure
  infer_instance

/-- Reversing the modulation preserves the phase measure. -/
theorem periodicPacketFrequencyReflection_preserving :
    MeasurePreserving (fun z : PacketTorus × WaveVector => (z.1, -z.2)) periodicPacketMeasure periodicPacketMeasure := by
  have hneg : MeasurePreserving (fun q : WaveVector => -q) Measure.count Measure.count := by
    have hm : Measurable (fun q : WaveVector => -q) := measurable_of_countable _
    refine ⟨hm, Measure.ext_of_singleton fun q => ?_⟩
    rw [Measure.map_apply hm (measurableSet_singleton q)]
    have hset : (fun r : WaveVector => -r) ⁻¹' ({q} : Set WaveVector) = {-q} := by
      ext r
      simp only [Set.mem_preimage, Set.mem_singleton_iff, neg_eq_iff_eq_neg]
    rw [hset, Measure.count_singleton, Measure.count_singleton]
  exact (MeasurePreserving.id (volume : Measure PacketTorus)).prod hneg

abbrev PeriodicPhaseL2 : Type := ↥(Lp ℂ 2 periodicPacketMeasure)

private noncomputable def periodicWindowed (g : C(PacketTorus, ℂ)) (f : PeriodicSignalL2)
    (x y : PacketTorus) : ℂ := (starRingEnd ℂ) (g (y - x)) * f y

noncomputable def periodicPacketTransform (g : C(PacketTorus, ℂ)) (f : PeriodicSignalL2)
    (z : PacketTorus × WaveVector) : ℂ := UnitAddTorus.mFourierCoeff (periodicWindowed g f z.1) z.2

/-- The same analysis with the modulation centered at the spatial packet center.
    This is the convention used for frequency differences of the kernel. -/
noncomputable def centeredPeriodicPacketTransform (g : C(PacketTorus, ℂ)) (f : PeriodicSignalL2)
    (z : PacketTorus × WaveVector) : ℂ :=
  UnitAddTorus.mFourier z.2 z.1 * periodicPacketTransform g f z

@[simp] theorem norm_centeredPeriodicPacketTransform (g : C(PacketTorus, ℂ)) (f : PeriodicSignalL2)
    (z : PacketTorus × WaveVector) :
    ‖centeredPeriodicPacketTransform g f z‖ = ‖periodicPacketTransform g f z‖ := by
  obtain ⟨x, hx⟩ := isOpenQuotientMap_torusPoint.surjective z.1
  have hphase : ‖UnitAddTorus.mFourier z.2 z.1‖ = 1 := by
    rw [← hx]
    exact (congrArg norm (modeCharacter_eq_mFourier z.2 x)).symm.trans (norm_modeCharacter z.2 x)
  rw [centeredPeriodicPacketTransform, norm_mul, hphase, one_mul]

private theorem periodicWindowed_measurable (g : C(PacketTorus, ℂ)) (f : PeriodicSignalL2) :
    Measurable (Function.uncurry (periodicWindowed g f)) := by
  have hg : Continuous (fun p : PacketTorus × PacketTorus => (starRingEnd ℂ) (g (p.2 - p.1))) :=
    Complex.continuous_conj.comp (g.continuous.comp (continuous_snd.sub continuous_fst))
  exact hg.measurable.mul ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)

theorem measurable_periodicPacketTransform (g : C(PacketTorus, ℂ)) (f : PeriodicSignalL2) :
    Measurable (periodicPacketTransform g f) := by
  apply measurable_from_prod_countable_left
  intro n
  let J (p : PacketTorus × PacketTorus) : ℂ :=
    UnitAddTorus.mFourier (-n) p.2 • periodicWindowed g f p.1 p.2
  have hJ : Measurable J := ((UnitAddTorus.mFourier (-n)).continuous.measurable.comp measurable_snd).smul
    (periodicWindowed_measurable g f)
  have hm : Measurable (fun x => ∫ y : PacketTorus, J (x, y)) :=
    hJ.stronglyMeasurable.integral_prod_right.measurable
  simpa only [periodicPacketTransform, UnitAddTorus.mFourierCoeff, J] using hm

private theorem memLp_periodicWindowed (g : C(PacketTorus, ℂ)) (f : PeriodicSignalL2) (x : PacketTorus) :
    MemLp (periodicWindowed g f x) 2 (volume : Measure PacketTorus) := by
  have hmeas : Measurable (periodicWindowed g f x) :=
    (periodicWindowed_measurable g f).comp (measurable_const.prodMk measurable_id)
  refine (((Lp.memLp f).norm).const_smul ‖g‖).mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  change ‖(starRingEnd ℂ) (g (y - x)) * f y‖ ≤ ‖g‖ * ‖f y‖
  rw [norm_mul, Complex.norm_conj]
  exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm g _) (norm_nonneg _)

theorem periodicPacketTransform_slice_hasSum (g : C(PacketTorus, ℂ)) (f : PeriodicSignalL2)
    (x : PacketTorus) :
    HasSum (fun n => ‖periodicPacketTransform g f (x, n)‖ ^ 2)
      (∫ y : PacketTorus, ‖periodicWindowed g f x y‖ ^ 2) := by
  let F := (memLp_periodicWindowed g f x).toLp (periodicWindowed g f x)
  have hf : (F : PacketTorus → ℂ) =ᶠ[ae (volume : Measure PacketTorus)] periodicWindowed g f x :=
    (memLp_periodicWindowed g f x).coeFn_toLp
  have hcoeff (n : WaveVector) : UnitAddTorus.mFourierCoeff F n = periodicPacketTransform g f (x, n) := by
    unfold periodicPacketTransform UnitAddTorus.mFourierCoeff
    refine integral_congr_ae (Eventually.mono hf fun y hy => ?_)
    change UnitAddTorus.mFourier (-n) y • F y = UnitAddTorus.mFourier (-n) y • periodicWindowed g f x y
    rw [hy]
  have hnorm : (∫ y : PacketTorus, ‖F y‖ ^ 2) = ∫ y : PacketTorus, ‖periodicWindowed g f x y‖ ^ 2 := by
    refine integral_congr_ae (Eventually.mono hf fun y hy => ?_)
    change ‖F y‖ ^ 2 = ‖periodicWindowed g f x y‖ ^ 2
    rw [hy]
  simpa only [hcoeff, hnorm] using UnitAddTorus.hasSum_sq_mFourierCoeff F

private theorem lintegral_sq_periodicPacketTransform_slice (g : C(PacketTorus, ℂ))
    (f : PeriodicSignalL2) (x : PacketTorus) :
    (∫⁻ n : WaveVector, ‖periodicPacketTransform g f (x, n)‖ₑ ^ (2 : ℕ) ∂Measure.count) =
      ∫⁻ y : PacketTorus, ‖periodicWindowed g f x y‖ₑ ^ (2 : ℕ) := by
  have hs := periodicPacketTransform_slice_hasSum g f x
  have hw := memLp_periodicWindowed g f x
  have hi := (memLp_two_iff_integrable_sq_norm hw.1).mp hw
  rw [lintegral_count]
  have h := congrArg ENNReal.ofReal hs.tsum_eq
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs.summable,
    ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _)] at h
  simpa only [ENNReal.ofReal_pow (norm_nonneg _) _, ofReal_norm] using h

/-- Periodic Moyal identity on the actual physical period cell. For a unit
    window the last factor is one. -/
theorem lintegral_sq_periodicPacketTransform (g : C(PacketTorus, ℂ)) (f : PeriodicSignalL2) :
    (∫⁻ z, ‖periodicPacketTransform g f z‖ₑ ^ (2 : ℕ) ∂periodicPacketMeasure) =
      (∫⁻ y : PacketTorus, ‖f y‖ₑ ^ (2 : ℕ)) * (∫⁻ x : PacketTorus, ‖g x‖ₑ ^ (2 : ℕ)) := by
  have hg : Measurable (fun x : PacketTorus => ‖g x‖ₑ ^ (2 : ℕ)) :=
    (continuous_enorm.comp g.continuous).measurable.pow_const _
  have hf : Measurable (fun y : PacketTorus => ‖f y‖ₑ ^ (2 : ℕ)) :=
    (continuous_enorm.measurable.comp (Lp.stronglyMeasurable f).measurable).pow_const _
  have hshift : Measurable (fun p : PacketTorus × PacketTorus => p.2 - p.1) :=
    (continuous_snd.sub continuous_fst).measurable
  have hswap : Measurable (Function.uncurry (fun x y : PacketTorus => ‖f y‖ₑ ^ (2 : ℕ) * ‖g (y - x)‖ₑ ^ (2 : ℕ))) :=
    (hf.comp measurable_snd).mul (hg.comp hshift)
  have htranslate (y : PacketTorus) : (∫⁻ x : PacketTorus, ‖g (y - x)‖ₑ ^ (2 : ℕ)) =
      ∫⁻ x : PacketTorus, ‖g x‖ₑ ^ (2 : ℕ) := by
    have hpres := (measurePreserving_add_left (volume : Measure PacketTorus) y).comp
      (volume : Measure PacketTorus).measurePreserving_neg
    simpa only [Function.comp_apply, sub_eq_add_neg] using hpres.lintegral_comp hg
  calc
    _ = ∫⁻ x : PacketTorus, ∫⁻ n : WaveVector, ‖periodicPacketTransform g f (x, n)‖ₑ ^ (2 : ℕ) ∂Measure.count :=
      lintegral_prod _ (((continuous_enorm.measurable.comp (measurable_periodicPacketTransform g f)).pow_const _).aemeasurable)
    _ = ∫⁻ x : PacketTorus, ∫⁻ y : PacketTorus, ‖periodicWindowed g f x y‖ₑ ^ (2 : ℕ) :=
      lintegral_congr (lintegral_sq_periodicPacketTransform_slice g f)
    _ = ∫⁻ x : PacketTorus, ∫⁻ y : PacketTorus, ‖f y‖ₑ ^ (2 : ℕ) * ‖g (y - x)‖ₑ ^ (2 : ℕ) := by
      apply lintegral_congr
      intro x
      apply lintegral_congr
      intro y
      simp only [periodicWindowed, ← ofReal_norm, norm_mul, Complex.norm_conj,
        ENNReal.ofReal_mul (norm_nonneg _), mul_pow, mul_comm]
    _ = ∫⁻ y : PacketTorus, ∫⁻ x : PacketTorus, ‖f y‖ₑ ^ (2 : ℕ) * ‖g (y - x)‖ₑ ^ (2 : ℕ) :=
      lintegral_lintegral_swap hswap.aemeasurable
    _ = _ := by
      have he (y : PacketTorus) : (∫⁻ x : PacketTorus, ‖f y‖ₑ ^ (2 : ℕ) * ‖g (y - x)‖ₑ ^ (2 : ℕ)) =
          ‖f y‖ₑ ^ (2 : ℕ) * (∫⁻ x : PacketTorus, ‖g x‖ₑ ^ (2 : ℕ)) := by
        have hmeas : Measurable (fun x : PacketTorus => ‖g (y - x)‖ₑ ^ (2 : ℕ)) :=
          hg.comp (continuous_const.sub continuous_id).measurable
        rw [lintegral_const_mul _ hmeas, htranslate]
      simp only [he]
      exact lintegral_mul_const _ hf

private theorem integrable_periodicPacketIntegrand (g : C(PacketTorus, ℂ)) (f : PeriodicSignalL2)
    (x : PacketTorus) (n : WaveVector) :
    Integrable (fun y : PacketTorus => UnitAddTorus.mFourier (-n) y • periodicWindowed g f x y) := by
  let χ : C(PacketTorus, ℂ) := UnitAddTorus.mFourier (-n)
  exact ((memLp_periodicWindowed g f x).integrable (by norm_num)).bdd_smul ‖χ‖
    χ.continuous.aestronglyMeasurable (Eventually.of_forall (ContinuousMap.norm_coe_le_norm χ))

private theorem periodicPacketTransform_add (g : C(PacketTorus, ℂ)) (f h : PeriodicSignalL2)
    (z : PacketTorus × WaveVector) :
    periodicPacketTransform g (f + h) z = periodicPacketTransform g f z + periodicPacketTransform g h z := by
  unfold periodicPacketTransform UnitAddTorus.mFourierCoeff
  rw [← integral_add (integrable_periodicPacketIntegrand g f z.1 z.2) (integrable_periodicPacketIntegrand g h z.1 z.2)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add f h] with y hy
  change UnitAddTorus.mFourier (-z.2) y • ((starRingEnd ℂ) (g (y - z.1)) * (f + h) y) =
    UnitAddTorus.mFourier (-z.2) y • ((starRingEnd ℂ) (g (y - z.1)) * f y) +
      UnitAddTorus.mFourier (-z.2) y • ((starRingEnd ℂ) (g (y - z.1)) * h y)
  rw [show (f + h) y = f y + h y from hy, mul_add, smul_add]

private theorem periodicPacketTransform_smul (g : C(PacketTorus, ℂ)) (f : PeriodicSignalL2)
    (c : ℂ) (z : PacketTorus × WaveVector) :
    periodicPacketTransform g (c • f) z = c • periodicPacketTransform g f z := by
  unfold periodicPacketTransform UnitAddTorus.mFourierCoeff
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul c f] with y hy
  simp only [periodicWindowed, show (c • f) y = c * f y from hy, smul_eq_mul]
  ring

private theorem eLpNorm_two_complex {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℂ) :
    eLpNorm f 2 μ = (∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ) ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) (by simp)]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]

private theorem lintegral_sq_lt_top_of_memLp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hf : MemLp f 2 μ) : (∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ) ∂μ) < ∞ := by
  have hi := (memLp_two_iff_integrable_sq_norm hf.1).mp hf
  simpa only [ENNReal.ofReal_pow (norm_nonneg _) _, ofReal_norm] using hi.lintegral_lt_top

theorem memLp_periodicPacketTransform (g : C(PacketTorus, ℂ)) (f : PeriodicSignalL2) :
    MemLp (periodicPacketTransform g f) 2 periodicPacketMeasure := by
  refine ⟨(measurable_periodicPacketTransform g f).aestronglyMeasurable, ?_⟩
  rw [eLpNorm_two_complex, lintegral_sq_periodicPacketTransform]
  have hg : MemLp (⇑g) 2 (volume : Measure PacketTorus) :=
    MemLp.of_bound g.continuous.aestronglyMeasurable ‖g‖ (Eventually.of_forall (ContinuousMap.norm_coe_le_norm g))
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    (ENNReal.mul_lt_top (lintegral_sq_lt_top_of_memLp (Lp.memLp f)) (lintegral_sq_lt_top_of_memLp hg)).ne

/-- The normalized one-scale periodic Gabor analysis is an `L²` isometry. -/
noncomputable def periodicPacketIsometry (g : C(PacketTorus, ℂ))
    (hg : (∫⁻ y : PacketTorus, ‖g y‖ₑ ^ (2 : ℕ)) = 1) : PeriodicSignalL2 →ₗᵢ[ℂ] PeriodicPhaseL2 where
  toFun f := (memLp_periodicPacketTransform g f).toLp (periodicPacketTransform g f)
  map_add' f h := by
    let F1 := (memLp_periodicPacketTransform g f).toLp (periodicPacketTransform g f)
    let F2 := (memLp_periodicPacketTransform g h).toLp (periodicPacketTransform g h)
    apply Lp.ext
    filter_upwards [(memLp_periodicPacketTransform g (f + h)).coeFn_toLp,
      (memLp_periodicPacketTransform g f).coeFn_toLp, (memLp_periodicPacketTransform g h).coeFn_toLp,
      Lp.coeFn_add F1 F2] with z hadd hf hh hsum
    rw [hadd, hsum]
    change periodicPacketTransform g (f + h) z = F1 z + F2 z
    rw [show F1 z = _ from hf, show F2 z = _ from hh, periodicPacketTransform_add]
  map_smul' c f := by
    let F := (memLp_periodicPacketTransform g f).toLp (periodicPacketTransform g f)
    apply Lp.ext
    filter_upwards [(memLp_periodicPacketTransform g (c • f)).coeFn_toLp,
      (memLp_periodicPacketTransform g f).coeFn_toLp, Lp.coeFn_smul c F] with z hcf hf hs
    simp only [RingHom.id_apply]
    rw [hcf, hs]
    change periodicPacketTransform g (c • f) z = c • F z
    rw [show F z = _ from hf, periodicPacketTransform_smul]
  norm_map' f := by
    change ‖(memLp_periodicPacketTransform g f).toLp (periodicPacketTransform g f)‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_two_complex, eLpNorm_two_complex,
      lintegral_sq_periodicPacketTransform, hg, mul_one]

theorem coeFn_periodicPacketIsometry (g : C(PacketTorus, ℂ))
    (hg : (∫⁻ y : PacketTorus, ‖g y‖ₑ ^ (2 : ℕ)) = 1) (f : PeriodicSignalL2) :
    (periodicPacketIsometry g hg f : PacketTorus × WaveVector → ℂ) =ᶠ[ae periodicPacketMeasure]
      periodicPacketTransform g f := (memLp_periodicPacketTransform g f).coeFn_toLp

/-- The scalar positive-contraction localization for a periodic window. -/
noncomputable def periodicPacketAntiWick (g : C(PacketTorus, ℂ))
    (hg : (∫⁻ y : PacketTorus, ‖g y‖ₑ ^ (2 : ℕ)) = 1) (a : PacketTorus × WaveVector → ℝ)
    (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1) : PeriodicSignalL2 →L[ℂ] PeriodicSignalL2 :=
  antiWick (periodicPacketIsometry g hg) a ha ha₁

noncomputable def periodicModeSynthesis (S : Finset WaveVector) (c : WaveVector → ℂ) : PeriodicSignalL2 :=
  ∑ n ∈ S, c n • UnitAddTorus.mFourierBasis n

noncomputable def periodicFourierBand (S : Finset WaveVector) (p : WaveVector → ℝ)
    (f : PeriodicSignalL2) : PeriodicSignalL2 :=
  periodicModeSynthesis S (fun n => (p n : ℂ) * UnitAddTorus.mFourierCoeff f n)

theorem mFourierCoeff_periodicModeSynthesis (S : Finset WaveVector) (c : WaveVector → ℂ)
    (n : WaveVector) : UnitAddTorus.mFourierCoeff (periodicModeSynthesis S c) n = if n ∈ S then c n else 0 := by
  classical
  rw [← UnitAddTorus.mFourierBasis_repr]
  unfold periodicModeSynthesis
  simp only [map_sum, map_smul, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
    HilbertBasis.repr_self, lp.single_apply, Pi.single_apply, smul_eq_mul]
  simp [mul_ite]

theorem mFourierCoeff_eq_inner_basis (f : PeriodicSignalL2) (n : WaveVector) :
    UnitAddTorus.mFourierCoeff f n = ⟪UnitAddTorus.mFourierBasis n, f⟫_ℂ := by
  rw [← UnitAddTorus.mFourierBasis_repr, HilbertBasis.repr_apply_apply]

theorem mFourierCoeff_periodicFourierBand (S : Finset WaveVector) (p : WaveVector → ℝ)
    (f : PeriodicSignalL2) (n : WaveVector) :
    UnitAddTorus.mFourierCoeff (periodicFourierBand S p f) n =
      if n ∈ S then (p n : ℂ) * UnitAddTorus.mFourierCoeff f n else 0 :=
  mFourierCoeff_periodicModeSynthesis S _ n

theorem periodicFourierBand_inner_swap (S : Finset WaveVector) (p : WaveVector → ℝ)
    (f h : PeriodicSignalL2) :
    ⟪periodicFourierBand S p f, h⟫_ℂ = ⟪f, periodicFourierBand S p h⟫_ℂ := by
  simp only [periodicFourierBand, periodicModeSynthesis, sum_inner, inner_sum]
  apply Finset.sum_congr rfl
  intro n _
  have hf : ⟪f, UnitAddTorus.mFourierBasis n⟫_ℂ =
      (starRingEnd ℂ) (UnitAddTorus.mFourierCoeff f n) := by
    rw [mFourierCoeff_eq_inner_basis, inner_conj_symm]
  rw [inner_smul_left, inner_smul_right, hf, map_mul (starRingEnd ℂ), Complex.conj_ofReal,
    ← mFourierCoeff_eq_inner_basis]
  ring

/-- A Fourier coefficient considered as a continuous linear functional. -/
noncomputable def periodicModeFunctional (n : WaveVector) : PeriodicSignalL2 →L[ℂ] ℂ := by
  let L : PeriodicSignalL2 →ₗ[ℂ] ℂ :=
    { toFun := fun f => UnitAddTorus.mFourierCoeff f n
      map_add' := fun f h => by
        simp only [← UnitAddTorus.mFourierBasis_repr, map_add, lp.coeFn_add, Pi.add_apply]
      map_smul' := fun c f => by
        simp only [RingHom.id_apply, ← UnitAddTorus.mFourierBasis_repr, map_smul, lp.coeFn_smul, Pi.smul_apply] }
  refine L.mkContinuous 1 fun f => ?_
  change ‖UnitAddTorus.mFourierCoeff f n‖ ≤ 1 * ‖f‖
  rw [one_mul, ← UnitAddTorus.mFourierBasis_repr]
  exact (lp.norm_apply_le_norm (by norm_num) (UnitAddTorus.mFourierBasis.repr f) n).trans_eq
    (UnitAddTorus.mFourierBasis.repr.norm_map f)

@[simp] theorem periodicModeFunctional_apply (f : PeriodicSignalL2) (n : WaveVector) :
    periodicModeFunctional n f = UnitAddTorus.mFourierCoeff f n := rfl

noncomputable def periodicFourierBandCLM (S : Finset WaveVector) (p : WaveVector → ℝ) :
    PeriodicSignalL2 →L[ℂ] PeriodicSignalL2 :=
  ∑ n ∈ S, (p n : ℂ) • (periodicModeFunctional n).smulRight (UnitAddTorus.mFourierBasis n)

@[simp] theorem periodicFourierBandCLM_apply (S : Finset WaveVector) (p : WaveVector → ℝ)
    (f : PeriodicSignalL2) : periodicFourierBandCLM S p f = periodicFourierBand S p f := by
  simp only [periodicFourierBandCLM, periodicFourierBand, periodicModeSynthesis, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, periodicModeFunctional_apply, mul_smul]

noncomputable def periodicMeanZero : Submodule ℂ PeriodicSignalL2 :=
  (periodicModeFunctional 0).ker

abbrev PeriodicMeanZeroL2 : Type := ↥periodicMeanZero

theorem mem_periodicMeanZero (f : PeriodicSignalL2) :
    f ∈ periodicMeanZero ↔ UnitAddTorus.mFourierCoeff f 0 = 0 := Iff.rfl

instance periodicMeanZeroComplete : CompleteSpace PeriodicMeanZeroL2 :=
  (periodicModeFunctional 0).isClosed_ker.completeSpace_coe

noncomputable def periodicModePower (f : PeriodicSignalL2) (n : WaveVector) : ℝ≥0∞ :=
  ‖UnitAddTorus.mFourierCoeff f n‖ₑ ^ (2 : ℕ)

noncomputable def periodicContinuousSignal (f : C(PacketTorus, ℂ)) : PeriodicSignalL2 :=
  (ContinuousMap.toLp 2 volume ℂ) f

private theorem periodicCharacter_add (n : WaveVector) (x y : PacketTorus) :
    UnitAddTorus.mFourier n (x + y) = UnitAddTorus.mFourier n x * UnitAddTorus.mFourier n y := by
  obtain ⟨u, rfl⟩ := isOpenQuotientMap_torusPoint.surjective x
  obtain ⟨v, rfl⟩ := isOpenQuotientMap_torusPoint.surjective y
  have h : torusPoint (u + v) = torusPoint u + torusPoint v := by
    funext i
    exact AddCircle.coe_add 1 (u i) (v i)
  rw [← h]
  change UnitAddTorus.mFourier n (fun i => ((u + v) i : UnitAddCircle)) =
    UnitAddTorus.mFourier n (fun i => (u i : UnitAddCircle)) *
      UnitAddTorus.mFourier n (fun i => (v i : UnitAddCircle))
  rw [← modeCharacter_eq_mFourier n (u + v), ← modeCharacter_eq_mFourier n u,
    ← modeCharacter_eq_mFourier n v]
  simp only [modeCharacter, map_add, Complex.exp_add]

theorem periodicCharacter_sub (n : WaveVector) (x y : PacketTorus) :
    UnitAddTorus.mFourier n (x - y) = UnitAddTorus.mFourier n x * UnitAddTorus.mFourier (-n) y := by
  have h := periodicCharacter_add n (x - y) y
  rw [sub_add_cancel] at h
  rw [h, mul_assoc, ← UnitAddTorus.mFourier_add, add_neg_cancel]
  simp [UnitAddTorus.mFourier_zero]

/-- A periodized packet with both its window and modulation translated to
    the same phase-space center. -/
noncomputable def centeredPeriodicPacketAtom (g : C(PacketTorus, ℂ))
    (z : PacketTorus × WaveVector) : C(PacketTorus, ℂ) :=
  ⟨fun y => g (y - z.1) * UnitAddTorus.mFourier z.2 (y - z.1),
    (g.continuous.comp (continuous_id.sub continuous_const)).mul
      ((UnitAddTorus.mFourier z.2).continuous.comp (continuous_id.sub continuous_const))⟩

/-- Centering the packet makes the position phase independent of its
    modulation frequency in the Fourier coefficient formula. -/
theorem mFourierCoeff_centeredPeriodicPacketAtom (g : C(PacketTorus, ℂ))
    (z : PacketTorus × WaveVector) (n : WaveVector) :
    UnitAddTorus.mFourierCoeff (centeredPeriodicPacketAtom g z) n =
      UnitAddTorus.mFourier (-n) z.1 * UnitAddTorus.mFourierCoeff g (n - z.2) := by
  let F (y : PacketTorus) := UnitAddTorus.mFourier (-n) y * centeredPeriodicPacketAtom g z y
  let J (y : PacketTorus) := UnitAddTorus.mFourier (-(n - z.2)) y * g y
  change (∫ y, F y ∂(volume : Measure PacketTorus)) = UnitAddTorus.mFourier (-n) z.1 *
    ∫ y, J y ∂(volume : Measure PacketTorus)
  calc
    _ = ∫ y, F (z.1 + y) ∂(volume : Measure PacketTorus) := (integral_add_left_eq_self F z.1).symm
    _ = ∫ y, UnitAddTorus.mFourier (-n) z.1 * J y ∂(volume : Measure PacketTorus) := by
      apply integral_congr_ae
      refine Eventually.of_forall fun y => ?_
      change UnitAddTorus.mFourier (-n) (z.1 + y) *
          (g (z.1 + y - z.1) * UnitAddTorus.mFourier z.2 (z.1 + y - z.1)) =
        UnitAddTorus.mFourier (-n) z.1 * (UnitAddTorus.mFourier (-(n - z.2)) y * g y)
      rw [show z.1 + y - z.1 = y by abel, periodicCharacter_add,
        show -(n - z.2) = -n + z.2 by abel, UnitAddTorus.mFourier_add]
      ring
    _ = _ := integral_const_mul _ J

theorem centeredPeriodicPacketTransform_eq_inner_atom (g : C(PacketTorus, ℂ)) (f : PeriodicSignalL2)
    (z : PacketTorus × WaveVector) :
    centeredPeriodicPacketTransform g f z = ⟪periodicContinuousSignal (centeredPeriodicPacketAtom g z), f⟫_ℂ := by
  let J (y : PacketTorus) := UnitAddTorus.mFourier (-z.2) y * periodicWindowed g f z.1 y
  change UnitAddTorus.mFourier z.2 z.1 * (∫ y, J y ∂(volume : Measure PacketTorus)) = _
  rw [L2.inner_def]
  calc
    _ = ∫ y, UnitAddTorus.mFourier z.2 z.1 * J y ∂(volume : Measure PacketTorus) := (integral_const_mul _ J).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (𝕜 := ℂ) volume (centeredPeriodicPacketAtom g z)]
        with y hy
      rw [show periodicContinuousSignal (centeredPeriodicPacketAtom g z) y = _ from hy, RCLike.inner_apply']
      change UnitAddTorus.mFourier z.2 z.1 * (UnitAddTorus.mFourier (-z.2) y *
          ((starRingEnd ℂ) (g (y - z.1)) * f y)) =
        (starRingEnd ℂ) (g (y - z.1) * UnitAddTorus.mFourier z.2 (y - z.1)) * f y
      rw [map_mul (starRingEnd ℂ), ← UnitAddTorus.mFourier_neg, periodicCharacter_sub, neg_neg]
      ring

/-- The vector representing a single evaluation of the banded analysis. -/
noncomputable def periodicBandedPacketAtom (g : C(PacketTorus, ℂ)) (S : Finset WaveVector)
    (p : WaveVector → ℝ) (z : PacketTorus × WaveVector) : PeriodicSignalL2 :=
  periodicFourierBand S p (periodicContinuousSignal (centeredPeriodicPacketAtom g z))

theorem centeredPeriodicPacketTransform_band_eq_inner_atom (g : C(PacketTorus, ℂ))
    (S : Finset WaveVector) (p : WaveVector → ℝ) (f : PeriodicSignalL2) (z : PacketTorus × WaveVector) :
    centeredPeriodicPacketTransform g (periodicFourierBand S p f) z = ⟪periodicBandedPacketAtom g S p z, f⟫_ℂ := by
  rw [centeredPeriodicPacketTransform_eq_inner_atom, periodicBandedPacketAtom, periodicFourierBand_inner_swap]

/-- The kernel between two banded scale slices. Rows are analysis atoms,
    and columns are synthesis atoms. -/
noncomputable def periodicPacketKernel (g h : C(PacketTorus, ℂ)) (S T : Finset WaveVector)
    (p q : WaveVector → ℝ) (z w : PacketTorus × WaveVector) : ℂ :=
  ⟪periodicBandedPacketAtom g S p z, periodicBandedPacketAtom h T q w⟫_ℂ

/-- The interscale kernel is a finite Fourier series on the intersection of
    the two bands. The packet frequencies appear only in window coefficients. -/
theorem periodicPacketKernel_eq_sum (g h : C(PacketTorus, ℂ)) (S T : Finset WaveVector)
    (p q : WaveVector → ℝ) (z w : PacketTorus × WaveVector) :
    periodicPacketKernel g h S T p q z w =
      ∑ n ∈ S ∩ T, (p n : ℂ) * (q n : ℂ) * UnitAddTorus.mFourier n (z.1 - w.1) *
        ((starRingEnd ℂ) (UnitAddTorus.mFourierCoeff g (n - z.2)) * UnitAddTorus.mFourierCoeff h (n - w.2)) := by
  let A := periodicContinuousSignal (centeredPeriodicPacketAtom g z)
  let B := periodicContinuousSignal (centeredPeriodicPacketAtom h w)
  let G := periodicFourierBand T q B
  let a (n : WaveVector) := (p n : ℂ) * UnitAddTorus.mFourierCoeff A n
  let b (n : WaveVector) := (starRingEnd ℂ) (a n) * UnitAddTorus.mFourierCoeff G n
  have hA (n : WaveVector) : UnitAddTorus.mFourierCoeff A n =
      UnitAddTorus.mFourier (-n) z.1 * UnitAddTorus.mFourierCoeff g (n - z.2) := by
    change UnitAddTorus.mFourierCoeff (ContinuousMap.toLp 2 volume ℂ (centeredPeriodicPacketAtom g z)) n = _
    rw [UnitAddTorus.mFourierCoeff_toLp, mFourierCoeff_centeredPeriodicPacketAtom]
  have hB (n : WaveVector) : UnitAddTorus.mFourierCoeff B n =
      UnitAddTorus.mFourier (-n) w.1 * UnitAddTorus.mFourierCoeff h (n - w.2) := by
    change UnitAddTorus.mFourierCoeff (ContinuousMap.toLp 2 volume ℂ (centeredPeriodicPacketAtom h w)) n = _
    rw [UnitAddTorus.mFourierCoeff_toLp, mFourierCoeff_centeredPeriodicPacketAtom]
  calc
    _ = ∑ n ∈ S, b n := by
      change ⟪periodicModeSynthesis S a, G⟫_ℂ = _
      simp only [periodicModeSynthesis, sum_inner, inner_smul_left, ← mFourierCoeff_eq_inner_basis, b]
    _ = ∑ n ∈ S ∩ T, b n := by
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro n hn hnt
      have hnT : n ∉ T := fun h => hnt (Finset.mem_inter.mpr ⟨hn, h⟩)
      simp only [b, G, mFourierCoeff_periodicFourierBand, if_neg hnT, mul_zero]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n hn
      have hnT := (Finset.mem_inter.mp hn).2
      dsimp only [b, a, G]
      rw [hA n, mFourierCoeff_periodicFourierBand, if_pos hnT, hB n]
      simp only [map_mul, Complex.conj_ofReal, ← UnitAddTorus.mFourier_neg, neg_neg, periodicCharacter_sub]
      ring

theorem periodicModePower_periodicContinuousSignal (f : C(PacketTorus, ℂ)) (n : WaveVector) :
    periodicModePower (periodicContinuousSignal f) n = ‖UnitAddTorus.mFourierCoeff f n‖ₑ ^ (2 : ℕ) := by
  rw [periodicModePower, periodicContinuousSignal, UnitAddTorus.mFourierCoeff_toLp]

theorem lintegral_sq_periodicSignal_eq_modes (f : PeriodicSignalL2) :
    (∫⁻ y : PacketTorus, ‖f y‖ₑ ^ (2 : ℕ)) = ∑' n, periodicModePower f n := by
  have hs := UnitAddTorus.hasSum_sq_mFourierCoeff f
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have h := congrArg ENNReal.ofReal hs.tsum_eq
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs.summable,
    ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _)] at h
  simpa only [periodicModePower, ENNReal.ofReal_pow (norm_nonneg _) _, ofReal_norm] using h.symm

/-- Parseval for continuous periodized windows, with the same Haar measure
    used by the packet isometry. -/
theorem lintegral_sq_periodicContinuous_eq_modes (f : C(PacketTorus, ℂ)) :
    (∫⁻ x : PacketTorus, ‖f x‖ₑ ^ (2 : ℕ) ∂periodicTorusMeasure) =
      ∑' n, ‖UnitAddTorus.mFourierCoeff f n‖ₑ ^ (2 : ℕ) := by
  have hf := ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (𝕜 := ℂ) volume f
  calc
    _ = ∫⁻ x : PacketTorus, ‖periodicContinuousSignal f x‖ₑ ^ (2 : ℕ) := by
      apply lintegral_congr_ae
      filter_upwards [hf] with x hx
      change ‖f x‖ₑ ^ (2 : ℕ) = ‖((ContinuousMap.toLp 2 volume ℂ) f) x‖ₑ ^ (2 : ℕ)
      rw [show ((ContinuousMap.toLp 2 volume ℂ) f) x = f x from hx]
    _ = ∑' n, periodicModePower (periodicContinuousSignal f) n := lintegral_sq_periodicSignal_eq_modes _
    _ = _ := tsum_congr (periodicModePower_periodicContinuousSignal f)

/-- An absolutely summable Fourier series has the prescribed coefficients
    after synthesis in the norm of continuous periodic functions. -/
theorem mFourierCoeff_tsum_periodicModes {c : WaveVector → ℂ} (hc : Summable (fun n => ‖c n‖))
    (n : WaveVector) :
    UnitAddTorus.mFourierCoeff (⇑(∑' m, c m • UnitAddTorus.mFourier m : C(PacketTorus, ℂ))) n = c n := by
  let L := (periodicModeFunctional n).comp (ContinuousMap.toLp 2 volume ℂ)
  have hL (f : C(PacketTorus, ℂ)) : L f = UnitAddTorus.mFourierCoeff f n :=
    UnitAddTorus.mFourierCoeff_toLp f n
  have hΦ : Summable (fun m => c m • UnitAddTorus.mFourier m) := by
    apply Summable.of_norm
    simpa only [norm_smul, UnitAddTorus.mFourier_norm, mul_one] using hc
  have hmode (m : WaveVector) : L (UnitAddTorus.mFourier m) = if n = m then 1 else 0 := by
    change UnitAddTorus.mFourierCoeff (UnitAddTorus.mFourierLp 2 m) n = _
    rw [mFourierCoeff_eq_inner_basis, UnitAddTorus.coe_mFourierBasis]
    exact orthonormal_iff_ite.mp UnitAddTorus.orthonormal_mFourier n m
  rw [← hL, L.map_tsum hΦ]
  simp only [map_smul, hmode, smul_eq_mul]
  rw [tsum_eq_single n]
  · simp
  · intro m hm
    simp [Ne.symm hm]

noncomputable def periodicBandWeight (S : Finset WaveVector) (p : WaveVector → ℝ) (n : WaveVector) : ℝ≥0∞ :=
  if n ∈ S then ENNReal.ofReal ((p n) ^ 2) else 0

private theorem periodicModePower_periodicFourierBand (S : Finset WaveVector) (p : WaveVector → ℝ)
    (f : PeriodicSignalL2) (n : WaveVector) :
    periodicModePower (periodicFourierBand S p f) n = periodicBandWeight S p n * periodicModePower f n := by
  unfold periodicModePower periodicBandWeight
  rw [mFourierCoeff_periodicFourierBand]
  split
  · rw [← ofReal_norm, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, ← ENNReal.ofReal_pow (by positivity),
      mul_pow, sq_abs, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  · simp

noncomputable def periodicMultiscaleMeasure : Measure (ℤ × (PacketTorus × WaveVector)) :=
  (Measure.count : Measure ℤ).prod periodicPacketMeasure

abbrev PeriodicMultiscaleL2 : Type := ↥(Lp ℂ 2 periodicMultiscaleMeasure)

noncomputable def periodicMultiscaleTransform (g : ℤ → C(PacketTorus, ℂ)) (S : ℤ → Finset WaveVector)
    (p : ℤ → WaveVector → ℝ) (f : PeriodicSignalL2) (z : ℤ × (PacketTorus × WaveVector)) : ℂ :=
  periodicPacketTransform (g z.1) (periodicFourierBand (S z.1) (p z.1) f) z.2

private theorem measurable_periodicMultiscaleTransform (g : ℤ → C(PacketTorus, ℂ)) (S : ℤ → Finset WaveVector)
    (p : ℤ → WaveVector → ℝ) (f : PeriodicSignalL2) : Measurable (periodicMultiscaleTransform g S p f) :=
  measurable_from_prod_countable_right fun k => measurable_periodicPacketTransform (g k) (periodicFourierBand (S k) (p k) f)

private theorem lintegral_sq_periodicMultiscaleTransform_slice (g : ℤ → C(PacketTorus, ℂ))
    (S : ℤ → Finset WaveVector) (p : ℤ → WaveVector → ℝ)
    (hg : ∀ k, (∫⁻ y : PacketTorus, ‖g k y‖ₑ ^ (2 : ℕ)) = 1) (f : PeriodicSignalL2) (k : ℤ) :
    (∫⁻ z, ‖periodicMultiscaleTransform g S p f (k, z)‖ₑ ^ (2 : ℕ) ∂periodicPacketMeasure) =
      ∑' n, periodicBandWeight (S k) (p k) n * periodicModePower f n := by
  simp only [periodicMultiscaleTransform, lintegral_sq_periodicPacketTransform, hg, mul_one,
    lintegral_sq_periodicSignal_eq_modes, periodicModePower_periodicFourierBand]

/-- A shell weight dominated by a Fourier weight on its band is dominated
    by the corresponding Fourier square sum. -/
theorem tsum_weighted_periodicMultiscaleTransform_power_le_modes
    (g : ℤ → C(PacketTorus, ℂ)) (S : ℤ → Finset WaveVector) (p : ℤ → WaveVector → ℝ)
    (hg : ∀ k, (∫⁻ y : PacketTorus, ‖g k y‖ₑ ^ (2 : ℕ)) = 1)
    (hp : ∀ n, (∑' k : ℤ, periodicBandWeight (S k) (p k) n) ≤ 1) (f : PeriodicSignalL2)
    {a : ℤ → ℝ≥0∞} {b : WaveVector → ℝ≥0∞} (hband : ∀ k n, n ∈ S k → a k ≤ b n) :
    (∑' k : ℤ, a k * (∫⁻ z, ‖periodicMultiscaleTransform g S p f (k, z)‖ₑ ^ (2 : ℕ) ∂periodicPacketMeasure)) ≤
      ∑' n, b n * periodicModePower f n := by
  simp only [lintegral_sq_periodicMultiscaleTransform_slice g S p hg f, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  apply ENNReal.tsum_le_tsum
  intro n
  calc
    _ ≤ ∑' k : ℤ, b n * (periodicBandWeight (S k) (p k) n * periodicModePower f n) := by
      apply ENNReal.tsum_le_tsum
      intro k
      by_cases hn : n ∈ S k
      · exact mul_le_mul' (hband k n hn) le_rfl
      · simp [periodicBandWeight, hn]
    _ = b n * ((∑' k : ℤ, periodicBandWeight (S k) (p k) n) * periodicModePower f n) := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    _ ≤ _ := mul_le_mul' le_rfl ((mul_le_mul' (hp n) le_rfl).trans_eq (one_mul _))

/-- Periodic multiscale Moyal identity for a square partition on the
    nonzero modes, including all overlaps of the Littlewood–Paley bands. -/
theorem lintegral_sq_periodicMultiscaleTransform (g : ℤ → C(PacketTorus, ℂ)) (S : ℤ → Finset WaveVector)
    (p : ℤ → WaveVector → ℝ) (hg : ∀ k, (∫⁻ y : PacketTorus, ‖g k y‖ₑ ^ (2 : ℕ)) = 1)
    (hp : ∀ n ≠ 0, (∑' k : ℤ, periodicBandWeight (S k) (p k) n) = 1)
    (f : PeriodicSignalL2) (hf : UnitAddTorus.mFourierCoeff f 0 = 0) :
    (∫⁻ z, ‖periodicMultiscaleTransform g S p f z‖ₑ ^ (2 : ℕ) ∂periodicMultiscaleMeasure) =
      ∫⁻ y : PacketTorus, ‖f y‖ₑ ^ (2 : ℕ) := by
  have hm : Measurable (fun z => ‖periodicMultiscaleTransform g S p f z‖ₑ ^ (2 : ℕ)) :=
    (continuous_enorm.measurable.comp (measurable_periodicMultiscaleTransform g S p f)).pow_const _
  rw [periodicMultiscaleMeasure, lintegral_prod _ hm.aemeasurable, lintegral_count]
  simp only [lintegral_sq_periodicMultiscaleTransform_slice g S p hg f, lintegral_sq_periodicSignal_eq_modes]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro n
  rw [ENNReal.tsum_mul_right]
  by_cases hn : n = 0
  · simp [hn, periodicModePower, hf]
  · rw [hp n hn, one_mul]

private theorem periodicMultiscaleTransform_add (g : ℤ → C(PacketTorus, ℂ)) (S : ℤ → Finset WaveVector)
    (p : ℤ → WaveVector → ℝ) (f h : PeriodicSignalL2) (z : ℤ × (PacketTorus × WaveVector)) :
    periodicMultiscaleTransform g S p (f + h) z =
      periodicMultiscaleTransform g S p f z + periodicMultiscaleTransform g S p h z := by
  simp only [periodicMultiscaleTransform, ← periodicFourierBandCLM_apply, map_add, periodicPacketTransform_add]

private theorem periodicMultiscaleTransform_smul (g : ℤ → C(PacketTorus, ℂ)) (S : ℤ → Finset WaveVector)
    (p : ℤ → WaveVector → ℝ) (f : PeriodicSignalL2) (c : ℂ) (z : ℤ × (PacketTorus × WaveVector)) :
    periodicMultiscaleTransform g S p (c • f) z = c • periodicMultiscaleTransform g S p f z := by
  simp only [periodicMultiscaleTransform, ← periodicFourierBandCLM_apply, map_smul, periodicPacketTransform_smul]

private theorem memLp_periodicMultiscaleTransform (g : ℤ → C(PacketTorus, ℂ)) (S : ℤ → Finset WaveVector)
    (p : ℤ → WaveVector → ℝ) (hg : ∀ k, (∫⁻ y : PacketTorus, ‖g k y‖ₑ ^ (2 : ℕ)) = 1)
    (hp : ∀ n ≠ 0, (∑' k : ℤ, periodicBandWeight (S k) (p k) n) = 1)
    (f : PeriodicMeanZeroL2) :
    MemLp (periodicMultiscaleTransform g S p f) 2 periodicMultiscaleMeasure := by
  refine ⟨(measurable_periodicMultiscaleTransform g S p f).aestronglyMeasurable, ?_⟩
  rw [eLpNorm_two_complex, lintegral_sq_periodicMultiscaleTransform g S p hg hp f ((mem_periodicMeanZero f).mp f.prop)]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (lintegral_sq_lt_top_of_memLp (Lp.memLp (f : PeriodicSignalL2))).ne

/-- The square partition and the single-scale Moyal identity give an
    isometric analysis map on the physical mean-zero signal space. -/
noncomputable def periodicMultiscaleIsometry (g : ℤ → C(PacketTorus, ℂ)) (S : ℤ → Finset WaveVector)
    (p : ℤ → WaveVector → ℝ) (hg : ∀ k, (∫⁻ y : PacketTorus, ‖g k y‖ₑ ^ (2 : ℕ)) = 1)
    (hp : ∀ n ≠ 0, (∑' k : ℤ, periodicBandWeight (S k) (p k) n) = 1) :
    PeriodicMeanZeroL2 →ₗᵢ[ℂ] PeriodicMultiscaleL2 where
  toFun f := (memLp_periodicMultiscaleTransform g S p hg hp f).toLp (periodicMultiscaleTransform g S p f)
  map_add' f h := by
    let F := (memLp_periodicMultiscaleTransform g S p hg hp f).toLp (periodicMultiscaleTransform g S p f)
    let H := (memLp_periodicMultiscaleTransform g S p hg hp h).toLp (periodicMultiscaleTransform g S p h)
    apply Lp.ext
    filter_upwards [(memLp_periodicMultiscaleTransform g S p hg hp (f + h)).coeFn_toLp,
      (memLp_periodicMultiscaleTransform g S p hg hp f).coeFn_toLp,
      (memLp_periodicMultiscaleTransform g S p hg hp h).coeFn_toLp, Lp.coeFn_add F H] with z hsum hf hh hadd
    rw [hsum, hadd]
    change periodicMultiscaleTransform g S p ((f : PeriodicSignalL2) + (h : PeriodicSignalL2)) z = F z + H z
    rw [show F z = _ from hf, show H z = _ from hh, periodicMultiscaleTransform_add]
  map_smul' c f := by
    let F := (memLp_periodicMultiscaleTransform g S p hg hp f).toLp (periodicMultiscaleTransform g S p f)
    apply Lp.ext
    filter_upwards [(memLp_periodicMultiscaleTransform g S p hg hp (c • f)).coeFn_toLp,
      (memLp_periodicMultiscaleTransform g S p hg hp f).coeFn_toLp, Lp.coeFn_smul c F] with z hmul hf hs
    simp only [RingHom.id_apply]
    rw [hmul, hs]
    change periodicMultiscaleTransform g S p (c • (f : PeriodicSignalL2)) z = c • F z
    rw [show F z = _ from hf, periodicMultiscaleTransform_smul]
  norm_map' f := by
    change ‖(memLp_periodicMultiscaleTransform g S p hg hp f).toLp (periodicMultiscaleTransform g S p f)‖ =
      ‖(f : PeriodicSignalL2)‖
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_two_complex, eLpNorm_two_complex,
      lintegral_sq_periodicMultiscaleTransform g S p hg hp f ((mem_periodicMeanZero f).mp f.prop)]

theorem coeFn_periodicMultiscaleIsometry (g : ℤ → C(PacketTorus, ℂ)) (S : ℤ → Finset WaveVector)
    (p : ℤ → WaveVector → ℝ) (hg : ∀ k, (∫⁻ y : PacketTorus, ‖g k y‖ₑ ^ (2 : ℕ)) = 1)
    (hp : ∀ n ≠ 0, (∑' k : ℤ, periodicBandWeight (S k) (p k) n) = 1) (f : PeriodicMeanZeroL2) :
    (periodicMultiscaleIsometry g S p hg hp f : ℤ × (PacketTorus × WaveVector) → ℂ)
      =ᶠ[ae periodicMultiscaleMeasure] periodicMultiscaleTransform g S p f :=
  (memLp_periodicMultiscaleTransform g S p hg hp f).coeFn_toLp

/-- Evaluate the synthesis adjoint against a centered analysis atom with its
    own window and band. The phase on the synthesis input converts the
    uncentered `L²` representation to the centered kernel convention. -/
theorem centeredPeriodicPacketTransform_multiscaleAdjoint_band_eq_integral
    (g : ℤ → C(PacketTorus, ℂ)) (S : ℤ → Finset WaveVector) (p : ℤ → WaveVector → ℝ)
    (hg : ∀ k, (∫⁻ y : PacketTorus, ‖g k y‖ₑ ^ (2 : ℕ) ∂periodicTorusMeasure) = 1)
    (hp : ∀ n ≠ 0, (∑' k : ℤ, periodicBandWeight (S k) (p k) n) = 1)
    (h : C(PacketTorus, ℂ)) (T : Finset WaveVector) (q : WaveVector → ℝ)
    (z : PacketTorus × WaveVector) (hzero : 0 ∉ T) (F : PeriodicMultiscaleL2) :
    let V := periodicMultiscaleIsometry g S p hg hp
    let f := (@ContinuousLinearMap.adjoint ℂ PeriodicMeanZeroL2 PeriodicMultiscaleL2 _ _ _ _ _
      periodicMeanZeroComplete _ V.toContinuousLinearMap) F
    centeredPeriodicPacketTransform h (periodicFourierBand T q f) z =
      ∫ w, periodicPacketKernel h (g w.1) T (S w.1) q (p w.1) z w.2 *
        (UnitAddTorus.mFourier w.2.2 w.2.1 * F w) ∂periodicMultiscaleMeasure := by
  intro V f
  let b : PeriodicMeanZeroL2 := ⟨periodicBandedPacketAtom h T q z, by
    apply (mem_periodicMeanZero _).mpr
    rw [periodicBandedPacketAtom, mFourierCoeff_periodicFourierBand, if_neg hzero]⟩
  have hpair : ⟪(b : PeriodicSignalL2), (f : PeriodicSignalL2)⟫_ℂ = ⟪V b, F⟫_ℂ :=
    (@ContinuousLinearMap.adjoint_inner_right ℂ PeriodicMeanZeroL2 PeriodicMultiscaleL2 _ _ _ _ _
      periodicMeanZeroComplete _ V.toContinuousLinearMap b F)
  have hK (w : ℤ × (PacketTorus × WaveVector)) :
      (starRingEnd ℂ) (periodicMultiscaleTransform g S p b w) =
        UnitAddTorus.mFourier w.2.2 w.2.1 *
          periodicPacketKernel h (g w.1) T (S w.1) q (p w.1) z w.2 := by
    let χ := UnitAddTorus.mFourier w.2.2 w.2.1
    have hχ : χ * (starRingEnd ℂ) χ = 1 := by
      change UnitAddTorus.mFourier w.2.2 w.2.1 * (starRingEnd ℂ) (UnitAddTorus.mFourier w.2.2 w.2.1) = 1
      rw [← UnitAddTorus.mFourier_neg, ← UnitAddTorus.mFourier_add, add_neg_cancel]
      simp [UnitAddTorus.mFourier_zero]
    have hw := centeredPeriodicPacketTransform_band_eq_inner_atom (g w.1) (S w.1) (p w.1)
      (b : PeriodicSignalL2) w.2
    have he : χ * periodicMultiscaleTransform g S p b w =
        ⟪periodicBandedPacketAtom (g w.1) (S w.1) (p w.1) w.2, (b : PeriodicSignalL2)⟫_ℂ := hw
    have hc := congrArg (starRingEnd ℂ) he
    rw [map_mul (starRingEnd ℂ), inner_conj_symm] at hc
    rw [← one_mul ((starRingEnd ℂ) (periodicMultiscaleTransform g S p b w)), ← hχ, mul_assoc, hc]
    rfl
  rw [centeredPeriodicPacketTransform_band_eq_inner_atom]
  change ⟪(b : PeriodicSignalL2), (f : PeriodicSignalL2)⟫_ℂ = _
  rw [hpair, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_periodicMultiscaleIsometry g S p hg hp b] with w hw
  rw [RCLike.inner_apply', show V b w = _ from hw, hK]
  ring

/-- Reanalysis against the original dyadic analysis atom, as a special case
    of the adjoint identity for an independent test band. -/
theorem centeredPeriodicPacketTransform_multiscaleAdjoint_eq_integral
    (g : ℤ → C(PacketTorus, ℂ)) (S : ℤ → Finset WaveVector) (p : ℤ → WaveVector → ℝ)
    (hg : ∀ k, (∫⁻ y : PacketTorus, ‖g k y‖ₑ ^ (2 : ℕ)) = 1)
    (hp : ∀ n ≠ 0, (∑' k : ℤ, periodicBandWeight (S k) (p k) n) = 1)
    (k : ℤ) (z : PacketTorus × WaveVector) (hzero : 0 ∉ S k) (F : PeriodicMultiscaleL2) :
    let V := periodicMultiscaleIsometry g S p hg hp
    let f := (@ContinuousLinearMap.adjoint ℂ PeriodicMeanZeroL2 PeriodicMultiscaleL2 _ _ _ _ _
      periodicMeanZeroComplete _ V.toContinuousLinearMap) F
    centeredPeriodicPacketTransform (g k) (periodicFourierBand (S k) (p k) f) z =
      ∫ w, periodicPacketKernel (g k) (g w.1) (S k) (S w.1) (p k) (p w.1) z w.2 *
        (UnitAddTorus.mFourier w.2.2 w.2.1 * F w) ∂periodicMultiscaleMeasure :=
  centeredPeriodicPacketTransform_multiscaleAdjoint_band_eq_integral g S p hg hp (g k) (S k) (p k) z hzero F

/-- A nonzero Fourier mode of multiscale synthesis is the integral of the
    same mode of the banded packet atoms against the centered coefficients. -/
theorem mFourierCoeff_periodicMultiscaleAdjoint_eq_integral
    (g : ℤ → C(PacketTorus, ℂ)) (S : ℤ → Finset WaveVector) (p : ℤ → WaveVector → ℝ)
    (hg : ∀ k, (∫⁻ y : PacketTorus, ‖g k y‖ₑ ^ (2 : ℕ) ∂periodicTorusMeasure) = 1)
    (hp : ∀ n ≠ 0, (∑' k : ℤ, periodicBandWeight (S k) (p k) n) = 1)
    (F : PeriodicMultiscaleL2) (n : WaveVector) (hn : n ≠ 0) :
    let V := periodicMultiscaleIsometry g S p hg hp
    let f := (@ContinuousLinearMap.adjoint ℂ PeriodicMeanZeroL2 PeriodicMultiscaleL2 _ _ _ _ _
      periodicMeanZeroComplete _ V.toContinuousLinearMap) F
    let a (w : ℤ × (PacketTorus × WaveVector)) :=
      UnitAddTorus.mFourierCoeff (periodicBandedPacketAtom (g w.1) (S w.1) (p w.1) w.2) n *
        (UnitAddTorus.mFourier w.2.2 w.2.1 * F w)
    Integrable a periodicMultiscaleMeasure ∧
      UnitAddTorus.mFourierCoeff (f : PeriodicSignalL2) n = ∫ w, a w ∂periodicMultiscaleMeasure := by
  intro V f a
  have hzero : UnitAddTorus.mFourierCoeff (UnitAddTorus.mFourierBasis n) 0 = 0 := by
    rw [← UnitAddTorus.mFourierBasis_repr, HilbertBasis.repr_self, lp.single_apply]
    simp [Ne.symm hn]
  let b : PeriodicMeanZeroL2 := ⟨UnitAddTorus.mFourierBasis n, (mem_periodicMeanZero _).mpr hzero⟩
  have hχ (w : ℤ × (PacketTorus × WaveVector)) :
      (starRingEnd ℂ) (periodicMultiscaleTransform g S p b w) =
        UnitAddTorus.mFourier w.2.2 w.2.1 *
          UnitAddTorus.mFourierCoeff (periodicBandedPacketAtom (g w.1) (S w.1) (p w.1) w.2) n := by
    let χ := UnitAddTorus.mFourier w.2.2 w.2.1
    have hunit : χ * (starRingEnd ℂ) χ = 1 := by
      dsimp only [χ]
      rw [← UnitAddTorus.mFourier_neg, ← UnitAddTorus.mFourier_add, add_neg_cancel]
      simp [UnitAddTorus.mFourier_zero]
    have he : χ * periodicMultiscaleTransform g S p b w =
        ⟪periodicBandedPacketAtom (g w.1) (S w.1) (p w.1) w.2, UnitAddTorus.mFourierBasis n⟫_ℂ :=
      centeredPeriodicPacketTransform_band_eq_inner_atom (g w.1) (S w.1) (p w.1) (b : PeriodicSignalL2) w.2
    have hc := congrArg (starRingEnd ℂ) he
    rw [map_mul, inner_conj_symm, ← mFourierCoeff_eq_inner_basis] at hc
    rw [← one_mul ((starRingEnd ℂ) (periodicMultiscaleTransform g S p b w)), ← hunit, mul_assoc, hc]
  have hpair : (fun w => ⟪V b w, F w⟫_ℂ) =ᶠ[ae periodicMultiscaleMeasure] a := by
    filter_upwards [coeFn_periodicMultiscaleIsometry g S p hg hp b] with w hw
    rw [RCLike.inner_apply', show V b w = _ from hw, hχ]
    dsimp only [a]
    ring
  refine ⟨(L2.integrable_inner (V b) F).congr hpair, ?_⟩
  rw [mFourierCoeff_eq_inner_basis]
  change ⟪(b : PeriodicSignalL2), (f : PeriodicSignalL2)⟫_ℂ = _
  have hadj : ⟪(b : PeriodicSignalL2), (f : PeriodicSignalL2)⟫_ℂ = ⟪V b, F⟫_ℂ :=
    @ContinuousLinearMap.adjoint_inner_right ℂ PeriodicMeanZeroL2 PeriodicMultiscaleL2 _ _ _ _ _
      periodicMeanZeroComplete _ V.toContinuousLinearMap b F
  rw [hadj, L2.inner_def]
  exact integral_congr_ae hpair

/-- The time-independent multiscale localization of a mean-zero signal. -/
noncomputable def periodicMultiscaleAntiWick (g : ℤ → C(PacketTorus, ℂ)) (S : ℤ → Finset WaveVector)
    (p : ℤ → WaveVector → ℝ) (hg : ∀ k, (∫⁻ y : PacketTorus, ‖g k y‖ₑ ^ (2 : ℕ)) = 1)
    (hp : ∀ n ≠ 0, (∑' k : ℤ, periodicBandWeight (S k) (p k) n) = 1)
    (a : ℤ × (PacketTorus × WaveVector) → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1) :
    PeriodicMeanZeroL2 →L[ℂ] PeriodicMeanZeroL2 := by
  exact @antiWick PeriodicMeanZeroL2 _ _ _ periodicMeanZeroComplete _ _
    (periodicMultiscaleIsometry g S p hg hp) a ha ha₁

/-- A mask supported on selected scale slices has no Fourier output outside
    the union of the corresponding analysis bands. -/
theorem mFourierCoeff_periodicMultiscaleAntiWick_eq_zero (g : ℤ → C(PacketTorus, ℂ)) (S : ℤ → Finset WaveVector)
    (p : ℤ → WaveVector → ℝ) (hg : ∀ k, (∫⁻ y : PacketTorus, ‖g k y‖ₑ ^ (2 : ℕ) ∂periodicTorusMeasure) = 1)
    (hp : ∀ n ≠ 0, (∑' k : ℤ, periodicBandWeight (S k) (p k) n) = 1)
    (a : ℤ × (PacketTorus × WaveVector) → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (K : Set ℤ) (hvanish : ∀ k ∉ K, ∀ z, a (k, z) = 0) (f : PeriodicMeanZeroL2)
    (n : WaveVector) (hn : ∀ k ∈ K, n ∉ S k) :
    UnitAddTorus.mFourierCoeff (periodicMultiscaleAntiWick g S p hg hp a ha ha₁ f : PeriodicSignalL2) n = 0 := by
  classical
  let Q := periodicMultiscaleAntiWick g S p hg hp a ha ha₁
  by_cases hzero : n = 0
  · exact hzero.symm ▸ (mem_periodicMeanZero (Q f)).mp (Q f).prop
  have hcoeff (m : WaveVector) (hm : m ≠ n) :
      UnitAddTorus.mFourierCoeff (UnitAddTorus.mFourierBasis n) m = 0 := by
    rw [← UnitAddTorus.mFourierBasis_repr, HilbertBasis.repr_self, lp.single_apply]
    simp [hm]
  let e : PeriodicMeanZeroL2 := ⟨UnitAddTorus.mFourierBasis n,
    (mem_periodicMeanZero _).mpr (hcoeff 0 (Ne.symm hzero))⟩
  let V := periodicMultiscaleIsometry g S p hg hp
  have hmult : realL2Multiplier a ha ha₁ (V e) = 0 := by
    apply Lp.ext
    filter_upwards [coeFn_realL2Multiplier ha ha₁ (V e),
      coeFn_periodicMultiscaleIsometry g S p hg hp e, Lp.coeFn_zero ℂ 2 periodicMultiscaleMeasure] with z hz he hz₀
    rw [hz, hz₀]
    rcases z with ⟨k, z⟩
    by_cases hk : k ∈ K
    · have hband : periodicFourierBand (S k) (p k) (e : PeriodicSignalL2) = 0 := by
        apply Finset.sum_eq_zero
        intro m hm
        have hmn : m ≠ n := fun h => hn k hk (h ▸ hm)
        change (((p k m : ℂ) * UnitAddTorus.mFourierCoeff (UnitAddTorus.mFourierBasis n) m) •
          UnitAddTorus.mFourierBasis m) = 0
        rw [hcoeff m hmn, mul_zero, zero_smul]
      have htransform : periodicPacketTransform (g k) 0 z = 0 := by
        simpa only [zero_smul] using periodicPacketTransform_smul (g k) (e : PeriodicSignalL2) 0 z
      rw [show V e (k, z) = _ from he, periodicMultiscaleTransform, hband, htransform, mul_zero]
      rfl
    · rw [hvanish k hk z, Complex.ofReal_zero, zero_mul]
      rfl
  have hQe : Q e = 0 := by
    change (@ContinuousLinearMap.adjoint ℂ PeriodicMeanZeroL2 PeriodicMultiscaleL2 _ _ _ _ _
      periodicMeanZeroComplete _ V.toContinuousLinearMap) (realL2Multiplier a ha ha₁ (V e)) = 0
    rw [hmult, map_zero]
  have hQ : (@ContinuousLinearMap.adjoint ℂ PeriodicMeanZeroL2 PeriodicMeanZeroL2 _ _ _ _ _
      periodicMeanZeroComplete periodicMeanZeroComplete Q) = Q :=
    @antiWick_adjoint_eq PeriodicMeanZeroL2 _ _ _ periodicMeanZeroComplete _ _ V a ha ha₁
  rw [mFourierCoeff_eq_inner_basis]
  have hpair := @ContinuousLinearMap.adjoint_inner_left ℂ PeriodicMeanZeroL2 PeriodicMeanZeroL2 _ _ _ _ _
    periodicMeanZeroComplete periodicMeanZeroComplete Q f e
  rw [hQ] at hpair
  have hcoe : (Q e : PeriodicSignalL2) = 0 := congrArg Subtype.val hQe
  calc
    _ = ⟪(Q e : PeriodicSignalL2), (f : PeriodicSignalL2)⟫_ℂ := hpair.symm
    _ = 0 := by simp [hcoe]

/-- A periodic mask acting only through bands above the reset cutoff is
    bounded by the high-frequency energy, uniformly over its phase support. -/
theorem lintegral_periodicMultiscaleMask_le_highEnergy (g : ℤ → C(PacketTorus, ℂ)) (S : ℤ → Finset WaveVector)
    (p : ℤ → WaveVector → ℝ) (hg : ∀ k, (∫⁻ y : PacketTorus, ‖g k y‖ₑ ^ (2 : ℕ)) = 1)
    (hp : ∀ n, (∑' k : ℤ, periodicBandWeight (S k) (p k) n) ≤ 1)
    (f : PeriodicSignalL2) {a : ℤ × (PacketTorus × WaveVector) → ℝ≥0∞}
    (ha : Measurable a) (ha₁ : ∀ z, a z ≤ 1) (A : Set ℤ) (cutoff : ℝ)
    (hvanish : ∀ k ∉ A, ∀ z, a (k, z) = 0)
    (hband : ∀ k ∈ A, ∀ n, frequencyMagnitude n < cutoff → periodicBandWeight (S k) (p k) n = 0) :
    (∫⁻ z, a z * ‖periodicMultiscaleTransform g S p f z‖ₑ ^ (2 : ℕ) ∂periodicMultiscaleMeasure) ≤
      ∑' n, if cutoff ≤ frequencyMagnitude n then periodicModePower f n else 0 := by
  classical
  let b (k : ℤ) (n : WaveVector) := if k ∈ A then periodicBandWeight (S k) (p k) n else 0
  have hm : Measurable (fun z => a z * ‖periodicMultiscaleTransform g S p f z‖ₑ ^ (2 : ℕ)) :=
    ha.mul ((continuous_enorm.measurable.comp (measurable_periodicMultiscaleTransform g S p f)).pow_const _)
  rw [periodicMultiscaleMeasure, lintegral_prod _ hm.aemeasurable, lintegral_count]
  have hrow (k : ℤ) :
      (∫⁻ z, a (k, z) * ‖periodicMultiscaleTransform g S p f (k, z)‖ₑ ^ (2 : ℕ) ∂periodicPacketMeasure) ≤
        ∑' n, b k n * periodicModePower f n := by
    by_cases hk : k ∈ A
    · simp only [b, if_pos hk, ← lintegral_sq_periodicMultiscaleTransform_slice g S p hg f k]
      apply lintegral_mono
      intro z
      simpa only [one_mul] using mul_le_mul_left (ha₁ (k, z)) (‖periodicMultiscaleTransform g S p f (k, z)‖ₑ ^ (2 : ℕ))
    · simp [b, hk, hvanish k hk]
  refine (ENNReal.tsum_le_tsum hrow).trans ?_
  rw [ENNReal.tsum_comm]
  apply ENNReal.tsum_le_tsum
  intro n
  rw [ENNReal.tsum_mul_right]
  by_cases h : cutoff ≤ frequencyMagnitude n
  · rw [if_pos h]
    calc
      _ ≤ (∑' k : ℤ, periodicBandWeight (S k) (p k) n) * periodicModePower f n :=
        mul_le_mul_left (ENNReal.tsum_le_tsum fun k => by by_cases hk : k ∈ A <;> simp [b, hk]) _
      _ ≤ _ := by simpa only [one_mul] using mul_le_mul_left (hp n) (periodicModePower f n)
  · have hb (k : ℤ) : b k n = 0 := by
      by_cases hk : k ∈ A
      · simp only [b, if_pos hk, hband k hk n (lt_of_not_ge h)]
      · simp only [b, if_neg hk]
    simp only [if_neg h, hb, tsum_zero, zero_mul, le_rfl]

end NavierStokes
