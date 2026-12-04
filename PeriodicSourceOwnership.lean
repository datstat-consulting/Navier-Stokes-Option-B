import PeriodicFiniteSourceTest

/-!
# Ownership-normalized periodic source tests

The physical test carries the inverse two-frequency scaling and the time
change of the normalized detector. Its space-time norm is calibrated after
the signed pairing has selected an ownership interval.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

noncomputable abbrev PhysicalPeriodicSource :=
  Lp ℂ 2 ((normalizedFrequencyMeasure (1 : ℝ)).prod (normalizedFrequencyMeasure (1 : ℝ)))

private noncomputable abbrev physicalSourceMeasure : Measure PeriodicSourceIndex :=
  (normalizedFrequencyMeasure (1 : ℝ)).prod (normalizedFrequencyMeasure (1 : ℝ))

private theorem physicalSourceMeasure_singleton (z : PeriodicSourceIndex) :
    physicalSourceMeasure {z} = 1 := by
  rw [show ({z} : Set PeriodicSourceIndex) = {z.1} ×ˢ {z.2} by ext; simp [Prod.ext_iff],
    Measure.prod_prod]
  simp [normalizedFrequencyMeasure]

private noncomputable def physicalSourceAtom (z : PeriodicSourceIndex) : PhysicalPeriodicSource :=
  indicatorConstLp 2 (measurableSet_singleton z) (by rw [physicalSourceMeasure_singleton]; norm_num) 1

private theorem norm_physicalSourceAtom (z : PeriodicSourceIndex) : ‖physicalSourceAtom z‖ = 1 := by
  rw [physicalSourceAtom, norm_indicatorConstLp (by norm_num) (by norm_num)]
  simp [measureReal_def, physicalSourceMeasure_singleton]

private theorem inner_physicalSourceAtom (z : PeriodicSourceIndex) {a : PeriodicSourceIndex → ℂ}
    (ha : MemLp a 2 physicalSourceMeasure) : ⟪physicalSourceAtom z, ha.toLp a⟫_ℂ = a z := by
  have hpoint : (fun y => ⟪physicalSourceAtom z y, (ha.toLp a) y⟫_ℂ) =ᶠ[ae physicalSourceMeasure]
      ({z} : Set PeriodicSourceIndex).indicator (fun _ => a z) := by
    filter_upwards [indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (μ := physicalSourceMeasure)
      (c := (1 : ℂ)) (hs := measurableSet_singleton z)
      (hμs := by rw [physicalSourceMeasure_singleton]; norm_num), ha.coeFn_toLp] with y hy hy'
    change physicalSourceAtom z y = _ at hy
    rw [hy, hy']
    by_cases h : y = z <;> simp [h]
  refine (L2.inner_def _ _).trans ((integral_congr_ae hpoint).trans ?_)
  rw [integral_indicator_const (a z) (measurableSet_singleton z)]
  change (physicalSourceMeasure {z}).toReal • a z = a z
  rw [physicalSourceMeasure_singleton, ENNReal.toReal_one]
  exact one_smul ℝ _

private theorem physicalSource_inner_ext {f g : PhysicalPeriodicSource}
    (h : ∀ z, ⟪physicalSourceAtom z, f⟫_ℂ = ⟪physicalSourceAtom z, g⟫_ℂ) : f = g := by
  apply Lp.ext
  filter_upwards with z
  have hf := inner_physicalSourceAtom z (Lp.memLp f)
  have hg := inner_physicalSourceAtom z (Lp.memLp g)
  rw [Lp.toLp_coeFn] at hf hg
  exact hf.symm.trans ((h z).trans hg)

private theorem physicalSourceAtom_inner (z w : PeriodicSourceIndex) :
    ⟪physicalSourceAtom z, physicalSourceAtom w⟫_ℂ = if z = w then 1 else 0 := by
  have h := indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (μ := physicalSourceMeasure)
    (c := (1 : ℂ)) (hs := measurableSet_singleton w)
    (hμs := by rw [physicalSourceMeasure_singleton]; norm_num)
  have hm := Lp.memLp (physicalSourceAtom w)
  have ha : MemLp (({w} : Set PeriodicSourceIndex).indicator (fun _ => (1 : ℂ))) 2 physicalSourceMeasure :=
    hm.ae_eq h
  have hEq : ha.toLp (({w} : Set PeriodicSourceIndex).indicator fun _ => (1 : ℂ)) = physicalSourceAtom w :=
    (MemLp.toLp_congr ha hm h.symm).trans (Lp.toLp_coeFn _ hm)
  rw [← hEq, inner_physicalSourceAtom]
  simp [indicator_apply]

/-- The two-frequency, two-component coordinate basis in the physical
    counting measure. -/
noncomputable def physicalPeriodicSourceBasis : HilbertBasis PeriodicSourceIndex ℂ PhysicalPeriodicSource := by
  classical
  refine HilbertBasis.mkOfOrthogonalEqBot (v := physicalSourceAtom)
    (orthonormal_iff_ite.mpr physicalSourceAtom_inner) ?_
  rw [Submodule.eq_bot_iff]
  intro f hf
  rw [Submodule.mem_orthogonal] at hf
  apply physicalSource_inner_ext
  intro z
  rw [inner_zero_right]
  exact hf _ (Submodule.subset_span (mem_range_self _))

theorem physicalPeriodicSourceBasis_repr (f : PhysicalPeriodicSource) (z : PeriodicSourceIndex) :
    physicalPeriodicSourceBasis.repr f z = f z := by
  rw [HilbertBasis.repr_apply_apply, physicalPeriodicSourceBasis]
  simp only [HilbertBasis.coe_mkOfOrthogonalEqBot]
  have h := inner_physicalSourceAtom z (Lp.memLp f)
  rw [Lp.toLp_coeFn] at h
  exact h

/-- At a regular time the physical source coordinates are the products of
    the actual two weighted velocity coefficients. -/
theorem SolvesOn.physicalSource_repr_gradientAmplitude {T ν t : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (ht : t ∈ Ico 0 T) (i : PeriodicSourceIndex) :
    physicalPeriodicSourceBasis.repr (normalizedFourierSourceAt hu zero_lt_one 0 t) i =
      gradientAmplitude (fun x => u (x, t)) i.1 * gradientAmplitude (fun x => u (x, t)) i.2 := by
  have ht' : physicalTime 1 0 t ∈ Ico 0 T := by simpa [physicalTime] using ht
  rw [HilbertBasis.repr_apply_apply]
  simp only [physicalPeriodicSourceBasis, HilbertBasis.coe_mkOfOrthogonalEqBot, normalizedFourierSourceAt, dif_pos ht',
    normalizedFourierSource, sourceTensorL2]
  rw [inner_physicalSourceAtom]
  simp [sourceTensor, normalizedGradientAmplitude, physicalTime]

/-- On a compact regular prefix the full two-frequency source varies
    continuously in the physical Hilbert norm. -/
theorem SolvesOn.continuousOn_physicalPeriodicSource {T ν s : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hs : s < T) : ContinuousOn (normalizedFourierSourceAt hu zero_lt_one 0) (Icc 0 s) := by
  classical
  let J := Icc (0 : ℝ) s
  let A (t : ℝ) := normalizedGradientAmplitude 1 (fun x => u (x, t))
  let a (t : ℝ) := sourceTensor (A t) (A t)
  let f (z : PeriodicSourceIndex) (t : ℝ) : PhysicalPeriodicSource := a t z • physicalSourceAtom z
  have hA (z : WaveVector × Fin 3) : ContinuousOn (fun t => A t z) J := by
    simpa only [A, normalizedGradientAmplitude, Complex.ofReal_one, one_mul, gradientAmplitude] using
      ((continuous_apply z.2).comp_continuousOn (hu.continuousOn_velocityFourierCoeff hs z.1)).const_mul
        (frequencyMagnitude z.1 : ℂ)
  have hf (z : PeriodicSourceIndex) : ContinuousOn (f z) J :=
    ((hA z.1).mul (hA z.2)).smul continuousOn_const
  obtain ⟨g, hg, hg₀, hdom⟩ :=
    (uniformFourierDecayOn_of_smooth_periodic_prefix hu.velocitySmooth hu.velocityPeriodic hs).summable_majorant 1
  let M (z : WaveVector × Fin 3) := (4 * Real.pi) * g z.1
  have hM₀ : 0 ≤ M := fun z => mul_nonneg (by positivity) (hg₀ z.1)
  have hM : Summable M := by
    refine (summable_prod_of_nonneg hM₀).mpr ⟨fun k => (hasSum_fintype _).summable, ?_⟩
    simpa only [M, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      ((hg.mul_left (4 * Real.pi)).mul_left 3)
  have hfrequency (k : WaveVector) : frequencyMagnitude k ≤ (4 * Real.pi) * waveWeight 1 k := by
    have hroot : Real.sqrt (waveLengthSq k) ≤ 2 * waveWeight 1 k := by
      have h₁ := Real.sq_sqrt (waveLengthSq_nonneg k)
      unfold waveWeight
      nlinarith [waveLengthSq_le_waveSize_sq k, waveSize_nonneg k, Real.sqrt_nonneg (waveLengthSq k),
        sq_nonneg (waveSize k)]
    unfold frequencyMagnitude
    nlinarith [mul_le_mul_of_nonneg_left hroot (show 0 ≤ 2 * Real.pi by positivity)]
  have hAbound (t : ℝ) (ht : t ∈ J) (z : WaveVector × Fin 3) : ‖A t z‖ ≤ M z := by
    simp only [A, normalizedGradientAmplitude, Complex.ofReal_one, one_mul, gradientAmplitude, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (frequencyMagnitude_nonneg _)]
    calc
      _ ≤ ((4 * Real.pi) * waveWeight 1 z.1) * ‖velocityFourierCoeff (fun x => u (x, t)) z.1‖ :=
        mul_le_mul (hfrequency z.1) (norm_le_pi_norm _ z.2) (norm_nonneg _)
          (mul_nonneg (by positivity) (waveWeight_nonneg _ _))
      _ = (4 * Real.pi) * (waveWeight 1 z.1 * ‖velocityFourierCoeff (fun x => u (x, t)) z.1‖) := by ring
      _ ≤ M z := mul_le_mul_of_nonneg_left (hdom t ht z.1) (by positivity)
  have hbound (z : PeriodicSourceIndex) (t : ℝ) (ht : t ∈ J) : ‖f z t‖ ≤ M z.1 * M z.2 := by
    simp only [f, norm_smul, norm_physicalSourceAtom, mul_one, a, sourceTensor, norm_mul]
    exact mul_le_mul (hAbound t ht z.1) (hAbound t ht z.2) (norm_nonneg _) (hM₀ z.1)
  have hsum := hM.mul_of_nonneg hM hM₀ hM₀
  refine (continuousOn_tsum hf hsum hbound).congr fun t ht => ?_
  have ht' : physicalTime 1 0 t ∈ Ico 0 T := by
    simpa [physicalTime] using (show t ∈ Ico 0 T from ⟨ht.1, ht.2.trans_lt hs⟩)
  have hF : MemLp (a t) 2 physicalSourceMeasure := by
    have hreg : t ∈ Ico 0 T := ⟨ht.1, ht.2.trans_lt hs⟩
    have hm := normalizedGradientAmplitude_memLp (smooth_space_slice hu.velocitySmooth hreg)
      (fun x j => hu.velocityPeriodic (x, t) ((mem_before (x, t) T).mpr hreg) j) zero_lt_one
    exact sourceTensor_memLp (measurable_of_countable _) (measurable_of_countable _) hm hm
  have hrepr : normalizedFourierSourceAt hu zero_lt_one 0 t = hF.toLp (a t) := by
    have htime : physicalTime 1 0 t = t := by simp [physicalTime]
    simp only [normalizedFourierSourceAt, dif_pos ht']
    unfold normalizedFourierSource sourceTensorL2
    congr 1
    simp only [htime, a, A]
  rw [hrepr]
  apply physicalSource_inner_ext
  intro z
  rw [inner_physicalSourceAtom z hF]
  change _ = (innerSL ℂ (physicalSourceAtom z)) (∑' w, f w t)
  rw [ContinuousLinearMap.map_tsum _ (Summable.of_norm (hsum.of_nonneg_of_le (fun _ => norm_nonneg _)
    fun w => hbound w t ht)), tsum_eq_single z]
  · simp [innerSL_apply_apply, f, norm_physicalSourceAtom]
  · intro w hw
    simp [f, innerSL_apply_apply, physicalSourceAtom_inner, Ne.symm hw]

/-- The physical bilinear source is a time-square-integrable Hilbert-valued
    function on each compact regular ownership interval. -/
theorem SolvesOn.memLp_physicalPeriodicSource {T ν r s : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hr : 0 ≤ r) (hs : s < T) :
    MemLp (normalizedFourierSourceAt hu zero_lt_one 0) 2 (volume.restrict (Ioc r s)) := by
  letI : IsFiniteMeasure (volume.restrict (Ioc r s)) :=
    isFiniteMeasure_restrict.mpr ((measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne
  have h := (hu.continuousOn_physicalPeriodicSource hs).mono (Icc_subset_Icc_left hr)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h
  refine MemLp.of_bound ((h.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact hC t (Ioc_subset_Icc_self ht)

private theorem norm_toLp_Ioc_le {H : Type*} [NormedAddCommGroup H] {r s M : ℝ} (hrs : r < s) (hM : 0 ≤ M)
    {g : ℝ → H} (hg : MemLp g 2 (volume.restrict (Ioc r s)))
    (hbound : ∀ᵐ t ∂volume.restrict (Ioc r s), ‖g t‖ ≤ M) :
    ‖hg.toLp g‖ ≤ M * Real.sqrt (s - r) := by
  let μ := volume.restrict (Ioc r s)
  have hμ : μ univ = ENNReal.ofReal (s - r) := by
    dsimp only [μ]
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
  have hμ₀ : μ ≠ 0 := by
    intro hz
    have hzero : (0 : Measure ℝ) univ = 0 := by simp
    rw [hz, hzero] at hμ
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hrs)).ne' hμ.symm
  letI : IsFiniteMeasure μ := ⟨by rw [hμ]; exact ENNReal.ofReal_lt_top⟩
  have hm : MemLp (fun _ : ℝ => M) 2 μ := memLp_const M
  have hconst : ‖hm.toLp (fun _ => M)‖ = M * Real.sqrt (s - r) := by
    rw [Lp.norm_toLp, eLpNorm_const _ (by norm_num) hμ₀, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, hμ,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hrs.le), ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow,
      ← ofReal_norm_eq_enorm, ENNReal.toReal_ofReal (norm_nonneg _), Real.norm_of_nonneg hM]
  rw [← hconst]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hbound, hg.coeFn_toLp, hm.coeFn_toLp] with t ht hgt hmt
  rw [hgt, hmt, Real.norm_of_nonneg hM]
  exact ht

/-- Calibration gives the exact prescribed norm on one ownership interval
    and a quantitative lower bound on its signed charge. -/
theorem exists_calibrated_source_test_of_charge {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {I : Set ℝ} {g F : ℝ → H} (hg : MemLp g 2 (volume.restrict I)) {C K d : ℝ}
    (hC : 0 < C) (hd : 0 < d) (hK : ‖hg.toLp g‖ ≤ K)
    (hpair : IntegrableOn (fun t => ⟪g t, F t⟫_ℂ) I) (hcharge : d ≤ ‖∫ t in I, ⟪g t, F t⟫_ℂ‖) :
    ∃ G : Lp H 2 (volume.restrict I), ‖G‖ = C ∧ IntegrableOn (fun t => ⟪G t, F t⟫_ℂ) I ∧
      C * d / K ≤ ‖∫ t in I, ⟪G t, F t⟫_ℂ‖ := by
  let G₀ := hg.toLp g
  have hpos : 0 < ‖G₀‖ := by
    by_contra! h
    have hz : G₀ = 0 := norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
    have hzero : g =ᶠ[ae (volume.restrict I)] 0 := hg.coeFn_toLp.symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp hz)
    have hpair₀ : (fun t => ⟪g t, F t⟫_ℂ) =ᶠ[ae (volume.restrict I)] fun _ => 0 := by
      filter_upwards [hzero] with t ht
      rw [ht]
      simp
    rw [integral_congr_ae hpair₀, integral_zero, norm_zero] at hcharge
    exact hd.not_ge hcharge
  let α := C / ‖G₀‖
  let G : Lp H 2 (volume.restrict I) := (α : ℂ) • G₀
  have hα : 0 < α := div_pos hC hpos
  have hnorm : ‖G‖ = C := by
    change ‖(α : ℂ) • G₀‖ = C
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hα.le]
    exact div_mul_cancel₀ _ hpos.ne'
  have heq : (fun t => ⟪G t, F t⟫_ℂ) =ᶠ[ae (volume.restrict I)] fun t => (α : ℂ) * ⟪g t, F t⟫_ℂ := by
    filter_upwards [Lp.coeFn_smul (α : ℂ) G₀, hg.coeFn_toLp] with t ht hgt
    rw [show G t = (α : ℂ) • G₀ t from ht, show G₀ t = g t from hgt, inner_smul_left, Complex.conj_ofReal]
  have hnormPair : ‖∫ t in I, ⟪G t, F t⟫_ℂ‖ = α * ‖∫ t in I, ⟪g t, F t⟫_ℂ‖ := by
    calc
      _ = ‖(α : ℂ) * ∫ t in I, ⟪g t, F t⟫_ℂ‖ := congrArg norm ((integral_congr_ae heq).trans
        (integral_const_mul (μ := volume.restrict I) (α : ℂ) (fun t => ⟪g t, F t⟫_ℂ)))
      _ = _ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα.le]
  refine ⟨G, hnorm, (hpair.const_mul (α : ℂ)).congr heq.symm, ?_⟩
  rw [hnormPair]
  calc
    C * d / K = (C / K) * d := by ring
    _ ≤ α * d := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hC.le hpos hK) hd.le
    _ ≤ _ := mul_le_mul_of_nonneg_left hcharge hα.le

/-- The source test in the physical torus coordinates. The affine frame and
    translation have already been transferred to the physical output profile. -/
noncomputable def physicalPeriodicConvectionTest (scale origin : ℝ) (O : Finset WaveVector) (hO : 0 ∉ O)
    (v : ℝ → WaveVector → ComplexVelocity) (t : ℝ) : PhysicalPeriodicSource :=
  (scale : ℂ) ^ 2 • periodicFullConvectionSourceTest (scale := 1) zero_lt_one O hO (v (normalizedTime scale origin t))

theorem norm_sq_physicalPeriodicConvectionTest {scale origin : ℝ} (hscale : 0 < scale)
    (O : Finset WaveVector) (hO : 0 ∉ O) (v : ℝ → WaveVector → ComplexVelocity) (t : ℝ) :
    ‖physicalPeriodicConvectionTest scale origin O hO v t‖ ^ 2 =
      scale ^ 2 * ‖periodicFullConvectionSourceTest hscale O hO (v (normalizedTime scale origin t))‖ ^ 2 := by
  rw [physicalPeriodicConvectionTest, norm_sq_periodicFullConvectionSourceTest_scale hscale,
    norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hscale.le, mul_pow]
  ring

theorem SolvesOn.inner_physicalPeriodicConvectionTest {T ν scale origin t : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (ht : t ∈ Ico 0 T)
    (O : Finset WaveVector) (hO : 0 ∉ O) (v : ℝ → WaveVector → ComplexVelocity)
    (hv : ∀ k ∈ O, waveDot k (v (normalizedTime scale origin t) k) = 0) :
    let c := velocityFourierCoeff (fun x => u (x, t))
    ⟪physicalPeriodicConvectionTest scale origin O hO v t, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ =
      (scale : ℂ) ^ 2 * ∑ i : Fin 3, ⟪periodicModeSynthesis O (fun k => v (normalizedTime scale origin t) k i),
        periodicModeSynthesis O (fun k => fullProjectedConvection c c k i)⟫_ℂ := by
  intro c
  have htime : physicalTime 1 0 t = t := by simp [physicalTime]
  have h := hu.inner_periodicFullConvectionSourceTest_normalizedFourierSourceAt hν hmean
    (scale := 1) (origin := 0) zero_lt_one (show physicalTime 1 0 t ∈ Ico 0 T by rwa [htime])
    O hO (v (normalizedTime scale origin t)) hv
  dsimp only at h
  rw [htime] at h
  rw [physicalPeriodicConvectionTest, inner_smul_left, map_pow, Complex.conj_ofReal, h]

theorem integral_normalizedTime_pullback {scale origin r s : ℝ} (hscale : 0 < scale) (hrs : r ≤ s)
    (W : ℝ → ℂ) :
    (∫ t in Ioc r s, (scale : ℂ) ^ 2 * W (normalizedTime scale origin t)) =
      ∫ τ in Ioc (normalizedTime scale origin r) (normalizedTime scale origin s), W τ := by
  have hNorm := normalizedTime_monotone scale origin hrs
  rw [← intervalIntegral.integral_of_le hrs, ← intervalIntegral.integral_of_le hNorm]
  have hinv (τ : ℝ) : normalizedTime scale origin (physicalTime scale origin τ) = τ := by
    unfold normalizedTime physicalTime
    field_simp [hscale.ne']
    ring
  have h := intervalIntegral.integral_comp_mul_add
    (a := normalizedTime scale origin r) (b := normalizedTime scale origin s) (c := scale⁻¹ ^ 2)
    (fun t => W (normalizedTime scale origin t)) (pow_ne_zero _ (inv_ne_zero hscale.ne')) origin
  change (∫ τ in normalizedTime scale origin r..normalizedTime scale origin s,
    W (normalizedTime scale origin (physicalTime scale origin τ))) =
    (scale⁻¹ ^ 2)⁻¹ • (∫ t in physicalTime scale origin (normalizedTime scale origin r)..
      physicalTime scale origin (normalizedTime scale origin s), W (normalizedTime scale origin t)) at h
  simp_rw [hinv, physicalTime_normalizedTime hscale.ne', inv_pow, inv_inv, Complex.real_smul, Complex.ofReal_pow] at h
  exact (intervalIntegral.integral_const_mul ((scale : ℂ) ^ 2) (fun t => W (normalizedTime scale origin t))).trans h.symm

/-- A signed full-convection charge on a normalized interval determines a
    calibrated test on its physical ownership interval, with the same time
    integral before calibration. -/
theorem SolvesOn.exists_ownership_normalized_fullConvectionTest {T ν scale origin r s R B d C : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hscale : 0 < scale)
    (hr : 0 ≤ r) (hrs : r < s) (hs : s < T) (hR : 0 ≤ R) (hd : 0 < d) (hC : 0 < C)
    (O : Finset WaveVector) (hO : 0 ∉ O) (v : ℝ → WaveVector → ComplexVelocity)
    (hband : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale) :
    let A := normalizedTime scale origin r
    let Z := normalizedTime scale origin s
    let J := Icc A Z
    let I := Ioc r s
    let c (τ : ℝ) := velocityFourierCoeff (fun x => u (x, physicalTime scale origin τ))
    let W (τ : ℝ) := ∑ i : Fin 3, ⟪periodicModeSynthesis O (fun k => v τ k i),
      periodicModeSynthesis O (fun k => fullProjectedConvection (c τ) (c τ) k i)⟫_ℂ
    let F (t : ℝ) : PhysicalPeriodicSource := normalizedFourierSourceAt hu zero_lt_one 0 t
    (∀ k ∈ O, ContinuousOn (fun t => v t k) J) →
    (∀ τ ∈ J, (∀ k ∈ O, waveDot k (v τ k) = 0) ∧ scale ^ 3 * (∑ k ∈ O, ‖v τ k‖ ^ 2) ≤ B ^ 2) →
    d ≤ ‖∫ τ in Ioc A Z, W τ‖ →
    ∃ G : Lp PhysicalPeriodicSource 2 (volume.restrict I),
      ‖G‖ = C / Real.sqrt ν ∧ IntegrableOn (fun t => ⟪G t, F t⟫_ℂ) I ∧
      (C / Real.sqrt ν) * d / (Real.sqrt (Z - A) * Real.sqrt (360 * R * B ^ 2)) ≤ ‖∫ t in I, ⟪G t, F t⟫_ℂ‖ := by
  intro A Z J I c W F hv hprofile hcharge
  let g := physicalPeriodicConvectionTest scale origin O hO v
  let K₀ := Real.sqrt (360 * R * B ^ 2)
  let K := Real.sqrt (Z - A) * K₀
  let n := normalizedTime scale origin
  have hn : Continuous n := by unfold n normalizedTime; fun_prop
  have hmap : MapsTo n (Icc r s) J := fun _ ht =>
    ⟨normalizedTime_monotone scale origin ht.1, normalizedTime_monotone scale origin ht.2⟩
  have htime (t : ℝ) : physicalTime scale origin (n t) = t := physicalTime_normalizedTime hscale.ne' origin t
  have hg : ContinuousOn g (Icc r s) := by
    have h := (continuousOn_periodicFullConvectionSourceTest (scale := 1) zero_lt_one O hO hv).comp hn.continuousOn hmap
    exact continuousOn_const.smul h
  have hK₀sq : K₀ ^ 2 = 360 * R * B ^ 2 := Real.sq_sqrt (by positivity)
  have hgpoint (t : ℝ) (ht : t ∈ Icc r s) : ‖g t‖ ≤ scale * K₀ := by
    have h := norm_sq_periodicFullConvectionSourceTest_le_of_output_band hscale hR O hO (v (n t)) hband
      (hprofile (n t) (hmap ht)).2
    have hsq : ‖g t‖ ^ 2 ≤ (scale * K₀) ^ 2 := by
      dsimp only [g]
      rw [norm_sq_physicalPeriodicConvectionTest hscale, mul_pow, hK₀sq]
      exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
    exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (mul_nonneg hscale.le (Real.sqrt_nonneg _)) hsq
  letI : IsFiniteMeasure (volume.restrict I) := ⟨by
    change (volume.restrict (Ioc r s)) univ < ⊤
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  have hgBound : ∀ᵐ t ∂volume.restrict I, ‖g t‖ ≤ scale * K₀ := by
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Ioc)] with t ht
    exact hgpoint t (Ioc_subset_Icc_self ht)
  have hgLp : MemLp g 2 (volume.restrict I) := by
    apply (memLp_const (scale * K₀)).mono ((hg.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    filter_upwards [hgBound] with t ht
    exact ht.trans_eq (Real.norm_of_nonneg (mul_nonneg hscale.le (Real.sqrt_nonneg _))).symm
  have hK : ‖hgLp.toLp g‖ ≤ K := by
    refine (norm_toLp_Ioc_le hrs (mul_nonneg hscale.le (Real.sqrt_nonneg _)) hgLp hgBound).trans_eq ?_
    have hlen : Z - A = scale ^ 2 * (s - r) := by dsimp only [Z, A, normalizedTime]; ring
    dsimp only [K]
    rw [hlen, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hscale.le]
    ring
  have hW : ContinuousOn (fun t => W (n t)) (Icc r s) := by
    simp only [W, inner_periodicModeSynthesis_eq_modePairing]
    have hc (k : WaveVector) := hu.continuousOn_velocityFourierCoeff hs k
    have hdec := uniformFourierDecayOn_of_smooth_periodic_prefix hu.velocitySmooth hu.velocityPeriodic hs
    apply continuousOn_finset_sum
    intro i _
    apply continuousOn_finset_sum
    intro k hk
    have hproj := (smooth_lerayMode k).continuous.comp_continuousOn
      ((continuousOn_fullConvection hdec hdec hc hc k).mono (Icc_subset_Icc_left hr))
    simp only [c, htime, fullProjectedConvection_eq_leray]
    exact (Complex.continuous_conj.comp_continuousOn ((continuous_apply i).comp_continuousOn
      ((hv k hk).comp hn.continuousOn hmap))).mul ((continuous_apply i).comp_continuousOn hproj)
  have hEq (t : ℝ) (ht : t ∈ Icc r s) : ⟪g t, F t⟫_ℂ = (scale : ℂ) ^ 2 * W (n t) := by
    have h := hu.inner_physicalPeriodicConvectionTest hν hmean (⟨hr.trans ht.1, ht.2.trans_lt hs⟩) O hO v
      ((hprofile (n t) (hmap ht)).1)
    simpa only [g, F, W, c, n, htime] using h
  have hpair := (continuousOn_const.mul hW).congr hEq
  have hpairI : IntegrableOn (fun t => ⟪g t, F t⟫_ℂ) I := hpair.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hIntegral : (∫ t in I, ⟪g t, F t⟫_ℂ) = ∫ τ in Ioc A Z, W τ := by
    refine (integral_congr_ae ?_).trans (integral_normalizedTime_pullback hscale hrs.le W)
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Ioc)] with t ht
    exact hEq t (Ioc_subset_Icc_self ht)
  exact exists_calibrated_source_test_of_charge hgLp (div_pos hC (Real.sqrt_pos.mpr hν)) hd hK hpairI
    (hcharge.trans_eq (congrArg norm hIntegral.symm))

/-- An isometric discrete frame analysis gives a finite family of calibrated
    analysis atoms whose squared charges retain half the source-test charge. -/
theorem exists_finite_frame_charge_of_isometry {H Γ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [DecidableEq Γ] (V : H →ₗᵢ[ℂ] lp (fun _ : Γ => ℂ) 2) (F G : H)
    {C : ℝ} (hG : ‖G‖ = C) (hcharge : 0 < ‖⟪G, F⟫_ℂ‖) :
    ∃ J : Finset Γ, ‖⟪G, F⟫_ℂ‖ ^ 2 / 2 ≤
      ∑ j ∈ J, ‖⟪(C : ℂ) • V.toContinuousLinearMap.adjoint (lp.single 2 j (1 : ℂ)), F⟫_ℂ‖ ^ 2 := by
  let atom (j : Γ) := (C : ℂ) • V.toContinuousLinearMap.adjoint (lp.single 2 j (1 : ℂ))
  let w (j : Γ) := ‖⟪atom j, F⟫_ℂ‖ ^ 2
  have hC : 0 ≤ C := hG ▸ norm_nonneg G
  have hatom (j : Γ) : w j = C ^ 2 * ‖V F j‖ ^ 2 := by
    dsimp only [w, atom]
    rw [inner_smul_left, Complex.conj_ofReal, ContinuousLinearMap.adjoint_inner_left]
    change ‖(C : ℂ) * ⟪lp.single 2 j (1 : ℂ), V F⟫_ℂ‖ ^ 2 = _
    rw [lp.inner_single_left, RCLike.inner_apply', map_one, one_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hC, mul_pow]
  have hs : Summable (fun j : Γ => ‖V F j‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp (V F))
  have hw : Summable w := (hs.mul_left (C ^ 2)).congr (fun j => (hatom j).symm)
  have hmass : (∑' j, w j) = C ^ 2 * ‖F‖ ^ 2 := by
    have hv : ∑' j : Γ, ‖V F j‖ ^ 2 = ‖F‖ ^ 2 := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometry.norm_map] using
        (lp.norm_rpow_eq_tsum (by norm_num) (V F)).symm
    rw [tsum_congr hatom, hs.tsum_mul_left, hv]
  have htotal : ‖⟪G, F⟫_ℂ‖ ^ 2 ≤ ∑' j, w j := by
    rw [hmass, ← hG, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
  have hlt : ‖⟪G, F⟫_ℂ‖ ^ 2 / 2 < ∑' j, w j :=
    (half_lt_self (sq_pos_of_pos hcharge)).trans_le htotal
  have hlim : Tendsto (fun J : Finset Γ => ∑ j ∈ J, w j) atTop (𝓝 (∑' j, w j)) := hw.hasSum
  obtain ⟨J, hJ⟩ := ((tendsto_order.mp hlim).1 _ hlt).exists
  exact ⟨J, hJ.le⟩

set_option maxHeartbeats 1000000 in
/-- A discrete Parseval analysis of the physical ownership space preserves
    a finite share of the integrated Navier–Stokes source charge. -/
theorem SolvesOn.exists_finite_frame_charge_of_ownership_test {T ν r s C : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hr : 0 ≤ r) (hs : s < T) {Γ : Type*} [DecidableEq Γ]
    (V : Lp PhysicalPeriodicSource 2 (volume.restrict (Ioc r s)) →ₗᵢ[ℂ] lp (fun _ : Γ => ℂ) 2)
    (G : Lp PhysicalPeriodicSource 2 (volume.restrict (Ioc r s))) (hG : ‖G‖ = C) :
    let F := normalizedFourierSourceAt hu zero_lt_one 0
    let I := Ioc r s
    0 < ‖∫ t in I, ⟪G t, F t⟫_ℂ‖ →
    ∃ J : Finset Γ, ‖∫ t in I, ⟪G t, F t⟫_ℂ‖ ^ 2 / 2 ≤
      ∑ j ∈ J, ‖∫ t in I, ⟪((C : ℂ) • V.toContinuousLinearMap.adjoint (lp.single 2 j (1 : ℂ))) t, F t⟫_ℂ‖ ^ 2 := by
  intro F I hcharge
  let hF := hu.memLp_physicalPeriodicSource hr hs
  let F₂ := hF.toLp F
  have hpair (A : Lp PhysicalPeriodicSource 2 (volume.restrict I)) :
      ⟪A, F₂⟫_ℂ = ∫ t in I, ⟪A t, F t⟫_ℂ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hF.coeFn_toLp] with t ht
    rw [show F₂ t = F t from ht]
  have hpos : 0 < ‖⟪G, F₂⟫_ℂ‖ := by rw [hpair]; exact hcharge
  obtain ⟨J, hJ⟩ := exists_finite_frame_charge_of_isometry V F₂ G hG hpos
  exact ⟨J, by simpa only [hpair] using hJ⟩

end NavierStokes
