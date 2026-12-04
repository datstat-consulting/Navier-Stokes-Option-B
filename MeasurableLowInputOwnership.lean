import AnnularRecurrentParent

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NavierStokes

set_option maxHeartbeats 1000000 in
/-- A short finite-output test with a charged input cutoff yields a finite
    ownership bundle whose two input slots both meet the cutoff. -/
theorem SolvesOn.short_measurable_lowInput_ownership_packets_in_registry {T ν a q scale origin R B ratio d duration : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hscale : 0 < scale)
    (ha : 0 ≤ a) (haq : a < q) (hq : q < T) (hR : 0 < R) (hB : 0 < B) (hd : 0 < d)
    (hduration : 0 < duration) (E : Finset WaveVector) (hE₀ : 0 ∉ E)
    (hhi : ∀ n ∈ E, frequencyMagnitude n ≤ R * scale) (hlen : scale ^ 2 * (q - a) ≤ duration)
    (v : ℝ → WaveVector → ComplexVelocity)
    (hv : ∀ n ∈ E, AEStronglyMeasurable (fun t => v t n) (ownershipTimeMeasure a q))
    (hvsol : ∀ t ∈ Icc a q, ∀ n ∈ E, waveDot n (v t n) = 0)
    (hpower : ∀ t ∈ Icc a q, scale * (∑ n ∈ E, ‖v t n‖ ^ 2) ≤ B ^ 2)
    (hcharge : d ≤ ‖∫ τ in Ioc (normalizedTime scale origin a) (normalizedTime scale origin q),
      normalizedLowInputPairing E scale origin ratio u
        (fun τ n => ((scale : ℂ)⁻¹) • v (physicalTime scale origin τ) n) τ‖)
    {labels : Set OwnershipSpatialSourceIndex}
    (hregistry : hu.HasSpatialChargeRegistry a q d (Real.sqrt (360 * R * B ^ 2) * Real.sqrt duration)
      (annularCutoffInputPairs (ratio * scale)) labels) :
    let D := annularCutoffModes (ratio * scale)
    let F := normalizedFourierSourceAt hu zero_lt_one 0
    let charge := d / (2 * (Real.sqrt (360 * R * B ^ 2) * Real.sqrt duration))
    ∃ P : Finset OwnershipInteractionPacketIndex,
      (∀ z ∈ P, z.2 ∈ labels ∧ z.2.MeetsConvectionSupport D E) ∧
      charge ^ 2 ≤ ∑ z ∈ P, ‖∫ t in Ioc a q,
        ⟪ownershipInteractionPacketAtom (r := a) (s := q) z t, F t⟫_ℂ‖ ^ 2 := by
  classical
  intro D F charge
  let cutoff := ratio * scale
  let J := annularCutoffInputPairs cutoff
  let I := Ioc a q
  let μ := ownershipTimeMeasure a q
  let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
  let seed (t : ℝ) := finitePeriodicSourceTest 1 J (fullConvectionSourceKernel E (v t))
  let g (t : ℝ) : PhysicalPeriodicSource := (scale : ℂ) • seed t
  let A := Real.sqrt (360 * R * B ^ 2)
  let M := A * Real.sqrt duration
  have hA : 0 < A := by dsimp only [A]; positivity
  have hM : 0 < M := mul_pos hA (Real.sqrt_pos.mpr (by positivity))
  have hJ (i : PeriodicSourceIndex) (hi : i ∈ J) : i.1.1 ∈ D ∧ i.2.1 ∈ D :=
    mem_annularCutoffInputPairs.mp hi
  have hJ₀ (i : PeriodicSourceIndex) (hi : i ∈ J) : i.1.1 ≠ 0 ∧ i.2.1 ≠ 0 :=
    ⟨(mem_annularCutoffModes.mp (hJ i hi).1).1, (mem_annularCutoffModes.mp (hJ i hi).2).1⟩
  have hkernel (i : PeriodicSourceIndex) :
      AEStronglyMeasurable (fun t => fullConvectionSourceKernel E (v t) i) μ := by
    let n := i.1.1 + i.2.1
    by_cases hn : n ∈ E
    · have he (t : ℝ) : fullConvectionSourceKernel E (v t) i =
          frequencyUnit * (n i.1.2 : ℂ) * (starRingEnd ℂ) (v t n i.2.2) := by
        rw [fullConvectionSourceKernel, Set.indicator_of_mem
          (show i ∈ {z : PeriodicSourceIndex | z.1.1 + z.2.1 ∈ E} from hn)]
        rfl
      simp_rw [he]
      exact aestronglyMeasurable_const.mul (Complex.conjCLE.continuous.comp_aestronglyMeasurable
        ((continuous_apply i.2.2).comp_aestronglyMeasurable (hv n hn)))
    · have he (t : ℝ) : fullConvectionSourceKernel E (v t) i = 0 :=
        Set.indicator_of_notMem (show i ∉ {z : PeriodicSourceIndex | z.1.1 + z.2.1 ∈ E} from hn) _
      simp_rw [he]
      exact aestronglyMeasurable_const
  have hseed : AEStronglyMeasurable seed μ := by
    have hterm (z : PeriodicSourceIndex) : AEStronglyMeasurable (fun t =>
        ((starRingEnd ℂ) (fullConvectionSourceKernel E (v t) z) /
          ((frequencyMagnitude z.1.1 : ℂ) * (frequencyMagnitude z.2.1 : ℂ))) •
            physicalPeriodicSourceBasis z) μ := by
      simpa only [div_eq_mul_inv] using
        (((Complex.conjCLE.continuous.comp_aestronglyMeasurable (hkernel z)).mul
          aestronglyMeasurable_const).smul aestronglyMeasurable_const)
    have hs := Finset.aestronglyMeasurable_sum J (fun z _ => hterm z)
    apply hs.congr
    filter_upwards with t
    rw [show seed t = finitePeriodicSourceTest 1 J (fullConvectionSourceKernel E (v t)) from rfl,
      finitePeriodicSourceTest_one_eq_sum]
    simp only [Finset.sum_apply]
    rfl
  have hgMeas : AEStronglyMeasurable g μ := by
    simpa only [g, Pi.smul_apply] using (hseed.const_smul (scale : ℂ))
  have hbound (t : ℝ) (ht : t ∈ Icc a q) : ‖g t‖ ≤ scale * A := by
    have hsum : ∑ n ∈ E, frequencyMagnitude n * ‖v t n‖ ^ 2 ≤ R * B ^ 2 := by
      calc
        _ ≤ ∑ n ∈ E, (R * scale) * ‖v t n‖ ^ 2 :=
          Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_right (hhi n hn) (sq_nonneg _)
        _ = R * (scale * ∑ n ∈ E, ‖v t n‖ ^ 2) := by rw [← Finset.mul_sum, mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hpower t ht) hR.le
    have hsq : ‖seed t‖ ^ 2 ≤ A ^ 2 := by
      rw [show A ^ 2 = 360 * R * B ^ 2 by exact Real.sq_sqrt (by positivity)]
      have hnorm := norm_sq_finitePeriodicSourceTest_fullConvectionSourceKernel_le zero_lt_one J hJ₀ E hE₀ (v t)
      simp only [one_pow, mul_one] at hnorm
      exact hnorm.trans ((mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 360)).trans_eq (by ring))
    change ‖(scale : ℂ) • seed t‖ ≤ _
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hscale]
    exact mul_le_mul_of_nonneg_left (le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) hA.le hsq) hscale.le
  haveI : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr ((measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne
  have hboundAE : ∀ᵐ t ∂μ, ‖g t‖ ≤ scale * A := by
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Ioc)] with t ht
    exact hbound t (Ioc_subset_Icc_self ht)
  have hg : MemLp g 2 μ :=
    MemLp.of_bound hgMeas (scale * A) hboundAE
  have hwidth : scale * Real.sqrt (q - a) ≤ Real.sqrt duration := by
    rw [← Real.sqrt_sq hscale.le, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt hlen
  have hG : ‖hg.toLp g‖ ≤ M :=
    (norm_toLp_annularSource_le haq (mul_nonneg hscale.le hA.le) hg hboundAE).trans
      (by calc
        _ = A * (scale * Real.sqrt (q - a)) := by ring
        _ ≤ M := mul_le_mul_of_nonneg_left hwidth hA.le)
  let W := normalizedLowInputPairing E scale origin ratio u (fun τ n => ((scale : ℂ)⁻¹) • v (physicalTime scale origin τ) n)
  have heq (t : ℝ) (ht : t ∈ Ioc a q) :
      ⟪g t, F t⟫_ℂ = (scale : ℂ) ^ 2 * W (normalizedTime scale origin t) := by
    have hreg : t ∈ Ico 0 T := ⟨ha.trans ht.1.le, ht.2.trans_lt hq⟩
    have ht' : physicalTime 1 0 t ∈ Ico 0 T := by simpa [physicalTime] using hreg
    let f := annularCutoffVelocityModes cutoff u t
    have hsource := hu.inner_finitePeriodicSourceTest_normalizedFourierSourceAt zero_lt_one ht' J hJ₀
      (fullConvectionSourceKernel E (v t))
    simp only [physicalTime, inv_one, one_pow, one_mul, add_zero] at hsource
    have hfinite : (∑ z ∈ J, velocityFourierCoeff (fun x => u (x, t)) z.1.1 z.1.2 *
        velocityFourierCoeff (fun x => u (x, t)) z.2.1 z.2.2 * fullConvectionSourceKernel E (v t) z) =
        periodicConvectionWork E f f (v t) := by
      rw [periodicConvectionWork,
        ← sum_fullConvectionSourceKernel_eq_convection D E f (v t) (fun n hn => if_neg hn) (hvsol t (Ioc_subset_Icc_self ht))]
      apply Finset.sum_congr rfl
      intro z hz
      have hzD := hJ z hz
      rw [show f z.1.1 = c t z.1.1 from if_pos hzD.1, show f z.2.1 = c t z.2.1 from if_pos hzD.2]
    have hW : W (normalizedTime scale origin t) = ((scale : ℂ)⁻¹) * periodicConvectionWork E f f (v t) := by
      simp only [W, normalizedLowInputPairing, physicalTime_normalizedTime hscale.ne']
      rw [hu.lowInputModes_eq_annularCutoffVelocityModes hν hmean hreg cutoff]
      exact fourierOutputPairing_scaled_periodicConvectionWork E f (v t) scale
    change ⟪(scale : ℂ) • seed t, F t⟫_ℂ = _
    rw [inner_smul_left, Complex.conj_ofReal, show ⟪seed t, F t⟫_ℂ = _ from hsource, hfinite, hW]
    have hsc : (scale : ℂ) ≠ 0 := by exact_mod_cast hscale.ne'
    field_simp [hsc]
  have hIntegral : (∫ t in I, ⟪g t, F t⟫_ℂ) =
      ∫ τ in Ioc (normalizedTime scale origin a) (normalizedTime scale origin q), W τ := by
    refine (integral_congr_ae ?_).trans (integral_normalizedTime_pullback hscale haq.le W)
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Ioc)] with t ht
    exact heq t ht
  have hphys : d ≤ ‖∫ t in I, ⟪g t, F t⟫_ℂ‖ := hIntegral ▸ hcharge
  have hsupp (t : ℝ) (_ht : t ∈ Ioc a q) (z : OwnershipSpatialSourceIndex)
      (hz : ¬z.MeetsConvectionSupport D E) :
      ⟪physicalSourcePacketAtom z, g t⟫_ℂ = 0 := by
    rw [show g t = (scale : ℂ) • seed t from rfl, inner_smul_right]
    have h : ⟪physicalSourcePacketAtom z, seed t⟫_ℂ = 0 := by
      apply inner_physicalSourcePacketAtom_finitePeriodicSourceTest_eq_zero_of_no_pair
      intro i hi h₀ h₁
      have hout : i.1.1 + i.2.1 ∉ E := fun hm => hz ⟨
        i.1.1, Finset.mem_inter.mpr ⟨h₀, (hJ i hi).1⟩, i.2.1, Finset.mem_inter.mpr ⟨h₁, (hJ i hi).2⟩, hm⟩
      exact Set.indicator_of_notMem
        (show i ∉ {z : PeriodicSourceIndex | z.1.1 + z.2.1 ∈ E} from hout) _
    rw [h, mul_zero]
  have hsupport : ∀ᵐ t ∂μ, ∀ i ∉ J, physicalPeriodicSourceBasis.repr (g t) i = 0 := by
    apply ae_of_all
    intro t i hi
    simp only [g, seed, map_smul, lp.coeFn_smul, Pi.smul_apply,
      finitePeriodicSourceTest_one_repr_eq_zero_of_notMem J _ i hi, smul_zero]
  exact hregistry g hg hG hsupport (fun z => z.MeetsConvectionSupport D E) hsupp hphys


end NavierStokes
