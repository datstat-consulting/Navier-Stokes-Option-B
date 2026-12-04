import AnnularRecurrentWindow
import AnnularRecurrentOwnership
import AnnularInputEnergy

/-!
# Bounded-ratio parents of recurrent annular windows

The finite input cutoff restricts both factors of the transposed source.
The aggregate work retains the short-window normalization of the full test.
-/

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NavierStokes

/-- Both input packet bands contain retained modes whose sum is an
    output frequency of the convection test. -/
def OwnershipSpatialSourceIndex.MeetsConvectionSupport (z : OwnershipSpatialSourceIndex)
    (D E : Finset WaveVector) : Prop :=
  ∃ l ∈ ownershipInputPacketModes z.1 ∩ D, ∃ m ∈ ownershipInputPacketModes z.2 ∩ D, l + m ∈ E

theorem OwnershipSpatialSourceIndex.MeetsConvectionSupport.meets_both_inputs
    {z : OwnershipSpatialSourceIndex} {D E : Finset WaveVector} (h : z.MeetsConvectionSupport D E) :
    (ownershipInputPacketModes z.1 ∩ D).Nonempty ∧ (ownershipInputPacketModes z.2 ∩ D).Nonempty := by
  obtain ⟨l, hl, m, hm, _⟩ := h
  exact ⟨⟨l, hl⟩, ⟨m, hm⟩⟩

set_option maxHeartbeats 1000000 in
/-- A short finite-output test with a charged input cutoff yields a finite
    ownership bundle whose two input slots both meet the cutoff. -/
theorem SolvesOn.short_lowInput_ownership_packets_in_registry {T ν a q scale origin R B ratio d duration : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hscale : 0 < scale)
    (ha : 0 ≤ a) (haq : a < q) (hq : q < T) (hR : 0 < R) (hB : 0 < B) (hd : 0 < d)
    (hduration : 0 < duration) (E : Finset WaveVector) (hE₀ : 0 ∉ E)
    (hhi : ∀ n ∈ E, frequencyMagnitude n ≤ R * scale) (hlen : scale ^ 2 * (q - a) ≤ duration)
    (v : ℝ → WaveVector → ComplexVelocity)
    (hv : ∀ n ∈ E, ContinuousOn (fun t => v t n) (Icc a q))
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
      ContinuousOn (fun t => fullConvectionSourceKernel E (v t) i) (Icc a q) := by
    let n := i.1.1 + i.2.1
    by_cases hn : n ∈ E
    · have he (t : ℝ) : fullConvectionSourceKernel E (v t) i =
          frequencyUnit * (n i.1.2 : ℂ) * (starRingEnd ℂ) (v t n i.2.2) := by
        rw [fullConvectionSourceKernel, Set.indicator_of_mem
          (show i ∈ {z : PeriodicSourceIndex | z.1.1 + z.2.1 ∈ E} from hn)]
        rfl
      simp_rw [he]
      exact continuousOn_const.mul (Complex.conjCLE.continuous.comp_continuousOn
        ((continuous_apply i.2.2).comp_continuousOn (hv n hn)))
    · have he (t : ℝ) : fullConvectionSourceKernel E (v t) i = 0 :=
        Set.indicator_of_notMem (show i ∉ {z : PeriodicSourceIndex | z.1.1 + z.2.1 ∈ E} from hn) _
      simp_rw [he]
      exact continuousOn_const
  have hgCont : ContinuousOn g (Icc a q) :=
    (continuousOn_finitePeriodicSourceTest_one J (fun t => fullConvectionSourceKernel E (v t))
      (fun i _ => hkernel i)).const_smul _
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
    MemLp.of_bound ((hgCont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (scale * A) hboundAE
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

theorem SolvesOn.short_lowInput_ownership_packets_with_output_support {T ν a q scale origin R B ratio d duration : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hscale : 0 < scale)
    (ha : 0 ≤ a) (haq : a < q) (hq : q < T) (hR : 0 < R) (hB : 0 < B) (hd : 0 < d)
    (hduration : 0 < duration) (E : Finset WaveVector) (hE₀ : 0 ∉ E)
    (hhi : ∀ n ∈ E, frequencyMagnitude n ≤ R * scale) (hlen : scale ^ 2 * (q - a) ≤ duration)
    (v : ℝ → WaveVector → ComplexVelocity)
    (hv : ∀ n ∈ E, ContinuousOn (fun t => v t n) (Icc a q))
    (hvsol : ∀ t ∈ Icc a q, ∀ n ∈ E, waveDot n (v t n) = 0)
    (hpower : ∀ t ∈ Icc a q, scale * (∑ n ∈ E, ‖v t n‖ ^ 2) ≤ B ^ 2)
    (hcharge : d ≤ ‖∫ τ in Ioc (normalizedTime scale origin a) (normalizedTime scale origin q),
      normalizedLowInputPairing E scale origin ratio u
        (fun τ n => ((scale : ℂ)⁻¹) • v (physicalTime scale origin τ) n) τ‖) :
    let D := annularCutoffModes (ratio * scale)
    let F := normalizedFourierSourceAt hu zero_lt_one 0
    let charge := d / (2 * (Real.sqrt (360 * R * B ^ 2) * Real.sqrt duration))
    ∃ P : Finset OwnershipInteractionPacketIndex,
      (∀ z ∈ P, z.2.MeetsConvectionSupport D E) ∧
      charge ^ 2 ≤ ∑ z ∈ P, ‖∫ t in Ioc a q,
        ⟪ownershipInteractionPacketAtom (r := a) (s := q) z t, F t⟫_ℂ‖ ^ 2 := by
  have hbound : 0 < Real.sqrt (360 * R * B ^ 2) * Real.sqrt duration := by positivity
  obtain ⟨P, hP, hmass⟩ := hu.short_lowInput_ownership_packets_in_registry hν hmean hscale
    ha haq hq hR hB hd hduration E hE₀ hhi hlen v hv hvsol hpower hcharge
    (hu.hasSpatialChargeRegistry_univ ha haq hq hd hbound _)
  exact ⟨P, fun z hz => (hP z hz).2, hmass⟩

theorem SolvesOn.short_lowInput_ownership_packets {T ν a q scale origin R B ratio d duration : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hscale : 0 < scale)
    (ha : 0 ≤ a) (haq : a < q) (hq : q < T) (hR : 0 < R) (hB : 0 < B) (hd : 0 < d)
    (hduration : 0 < duration) (E : Finset WaveVector) (hE₀ : 0 ∉ E)
    (hhi : ∀ n ∈ E, frequencyMagnitude n ≤ R * scale) (hlen : scale ^ 2 * (q - a) ≤ duration)
    (v : ℝ → WaveVector → ComplexVelocity)
    (hv : ∀ n ∈ E, ContinuousOn (fun t => v t n) (Icc a q))
    (hvsol : ∀ t ∈ Icc a q, ∀ n ∈ E, waveDot n (v t n) = 0)
    (hpower : ∀ t ∈ Icc a q, scale * (∑ n ∈ E, ‖v t n‖ ^ 2) ≤ B ^ 2)
    (hcharge : d ≤ ‖∫ τ in Ioc (normalizedTime scale origin a) (normalizedTime scale origin q),
      normalizedLowInputPairing E scale origin ratio u
        (fun τ n => ((scale : ℂ)⁻¹) • v (physicalTime scale origin τ) n) τ‖) :
    let D := annularCutoffModes (ratio * scale)
    let F := normalizedFourierSourceAt hu zero_lt_one 0
    let charge := d / (2 * (Real.sqrt (360 * R * B ^ 2) * Real.sqrt duration))
    ∃ P : Finset OwnershipInteractionPacketIndex,
      (∀ z ∈ P, (ownershipInputPacketModes z.2.1 ∩ D).Nonempty ∧
        (ownershipInputPacketModes z.2.2 ∩ D).Nonempty) ∧
      charge ^ 2 ≤ ∑ z ∈ P, ‖∫ t in Ioc a q,
        ⟪ownershipInteractionPacketAtom (r := a) (s := q) z t, F t⟫_ℂ‖ ^ 2 := by
  obtain ⟨P, hP, hmass⟩ := hu.short_lowInput_ownership_packets_with_output_support hν hmean hscale
    ha haq hq hR hB hd hduration E hE₀ hhi hlen v hv hvsol hpower hcharge
  exact ⟨P, fun z hz => (hP z hz).meets_both_inputs, hmass⟩

/-- The static masked annular test is one instance of the short-window
    cutoff and packet conversion. -/
theorem SolvesOn.annularVisit_short_lowInput_ownership_packets {T ν a q scale B ratio d : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hscale : 0 < scale) (ha : 0 ≤ a) (haq : a < q) (hq : q < T) (hB : 0 < B) (hd : 0 < d)
    (K : Finset ℤ) (E : Finset WaveVector) (hE₀ : 0 ∉ E)
    (hhi : ∀ n ∈ E, frequencyMagnitude n ≤ B * scale)
    (hlen : scale ^ 2 * (q - a) ≤ 4 / ν)
    (hcap : ∀ t ∈ Icc a q, scale * annularVisitEnergy K E (fun x => u (x, t)) ≤ 4 * d)
    (hcharge : d / 2 ≤ -(∫ τ in Ioc (normalizedTime scale a a) (normalizedTime scale a q),
      normalizedLowInputPairing E scale a ratio u (annularVisitNormalizedTest K E scale a u) τ).re) :
    let D := annularCutoffModes (ratio * scale)
    let F := normalizedFourierSourceAt hu zero_lt_one 0
    let charge := d / (4 * (Real.sqrt (360 * B * (4 * d)) * Real.sqrt (4 / ν)))
    ∃ P : Finset OwnershipInteractionPacketIndex,
      (∀ z ∈ P, (ownershipInputPacketModes z.2.1 ∩ D).Nonempty ∧
        (ownershipInputPacketModes z.2.2 ∩ D).Nonempty) ∧
      charge ^ 2 ≤ ∑ z ∈ P, ‖∫ t in Ioc a q,
        ⟪ownershipInteractionPacketAtom (r := a) (s := q) z t, F t⟫_ℂ‖ ^ 2 := by
  let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
  let v (t : ℝ) := annularVisitTestModes K E (c t)
  have hc (n : WaveVector) : ContinuousOn (fun t => c t n) (Icc a q) :=
    (hu.continuousOn_velocityFourierCoeff hq n).mono (Icc_subset_Icc_left ha)
  have hv (n : WaveVector) : ContinuousOn (fun t => v t n) (Icc a q) :=
    continuousOn_periodicLerayLocalizedModes E (annularVisitSoftUnionMask K)
      (annularVisitSoftUnionMask_measurable K) (annularVisitSoftUnionMask_abs_le_one K) c hc n
  have hvsol (t : ℝ) (_ : t ∈ Icc a q) (n : WaveVector) (hn : n ∈ E) : waveDot n (v t n) = 0 := by
    simp only [v, annularVisitTestModes, periodicDyadicLerayLocalizedModes, if_pos hn, waveDot_lerayMode]
  have hsquare : (Real.sqrt (4 * d)) ^ 2 = 4 * d := Real.sq_sqrt (by positivity)
  have hpower (t : ℝ) (ht : t ∈ Icc a q) : scale * (∑ n ∈ E, ‖v t n‖ ^ 2) ≤ (Real.sqrt (4 * d)) ^ 2 := by
    rw [hsquare]
    have hw := hu.smoothPeriodicSolenoidal_slice ⟨ha.trans ht.1, ht.2.trans_lt hq⟩
    exact (mul_le_mul_of_nonneg_left (sum_sq_annularVisitTestModes_le_energy K E hE₀ (fun x => u (x, t))
      (fun n _ => velocityFourierCoeff_solenoidal hw n)) hscale.le).trans (hcap t ht)
  have hnorm := hcharge.trans ((neg_le_abs _).trans (Complex.abs_re_le_norm _))
  have hpackets := hu.short_lowInput_ownership_packets (origin := a) hν hmean hscale ha haq hq hB
    (Real.sqrt_pos.mpr (by positivity)) (half_pos hd) (by positivity) E hE₀ hhi hlen v (fun n _ => hv n)
    hvsol hpower hnorm
  have hfactor (M : ℝ) : d / 2 / (2 * M) = d / (4 * M) := by ring
  simpa only [hsquare, hfactor] using hpackets

/-- The input cluster only draws its gradient power from its own Fourier
    support. The estimate uses the synthesis bound for the entire cluster. -/
theorem SolvesOn.ownershipInputClusterPower_le_bandGradient {T ν t : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (ht : t ∈ Ico 0 T) (S : Finset OwnershipInputPacketIndex) :
    let D := ownershipInputClusterModes S
    let w (x : Space) := u (x, t)
    hu.ownershipInputClusterPower S t ≤ ∑ n ∈ D, frequencyMagnitude n ^ 2 * velocityModeEnergy w n := by
  intro D w
  let a := hu.physicalInputPacketCoefficient t
  let v := ownershipInputPacketSynthesis S a
  let f (n : WaveVector) (i : Fin 3) := gradientAmplitude w (n, i)
  let X := hu.ownershipInputClusterPower S t
  let Y := ∑ n ∈ D, ∑ i : Fin 3, ‖f n i‖ ^ 2
  have hX : 0 ≤ X := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hY : 0 ≤ Y := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv := sum_sq_ownershipInputPacketSynthesis_le S a D
  have hcoeff (z : OwnershipInputPacketIndex) (hz : z ∈ S) :
      a z = ∑ n ∈ D, ∑ i : Fin 3, (starRingEnd ℂ) (ownershipInputPacketFourier z (n, i)) * f n i := by
    change hu.physicalInputPacketCoefficient t z = _
    rw [hu.physicalInputPacketCoefficient_eq_sum ht z D
      (fun n hn => Finset.mem_biUnion.mpr ⟨z, hz, hn⟩)]
    apply Finset.sum_congr rfl
    intro n _
    apply Finset.sum_congr rfl
    intro i _
    simp only [f, w, gradientAmplitude, map_mul, Complex.conj_ofReal]
    ring
  have hp : (X : ℂ) = periodicBandPairing D v f := by
    calc
      _ = ∑ z ∈ S, (starRingEnd ℂ) (a z) * a z := by
        simp only [X, SolvesOn.ownershipInputClusterPower, a, Complex.ofReal_sum, Complex.conj_mul', Complex.ofReal_pow]
      _ = ∑ z ∈ S, (starRingEnd ℂ) (a z) *
          ∑ n ∈ D, ∑ i : Fin 3, (starRingEnd ℂ) (ownershipInputPacketFourier z (n, i)) * f n i :=
        Finset.sum_congr rfl fun z hz => congrArg (fun y => (starRingEnd ℂ) (a z) * y) (hcoeff z hz)
      _ = _ := by
        simp only [periodicBandPairing, v, ownershipInputPacketSynthesis, map_sum, map_mul,
          Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm (s := S) (t := D)]
        apply Finset.sum_congr rfl
        intro n _
        rw [Finset.sum_comm (s := S)]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro z _
        ring
  have hle : X ≤ Real.sqrt X * Real.sqrt Y := by
    calc
      _ = ‖periodicBandPairing D v f‖ := by rw [← hp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hX]
      _ ≤ _ := (norm_periodicBandPairing_le_component_power D v f).trans
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hv) (Real.sqrt_nonneg _))
  have hXY : X ≤ Y := by
    rcases hX.eq_or_lt with heq | hpos
    · rwa [← heq]
    · have hs : Real.sqrt X ≤ Real.sqrt Y := by
        apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hpos)
        rw [← pow_two, Real.sq_sqrt hX]
        exact hle
      simpa only [Real.sq_sqrt hX, Real.sq_sqrt hY] using pow_le_pow_left₀ (Real.sqrt_nonneg X) hs 2
  refine hXY.trans_eq ?_
  simp only [Y, f, gradientAmplitude, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (frequencyMagnitude_nonneg _), mul_pow, ← Finset.mul_sum, velocityModeEnergy]

/-- The solenoidal velocity test at a specified input-cluster crossing. -/
def AnnularVelocityTestAt (u : Velocity) (D : Finset WaveVector)
    (r p scale ratio amplitude gradientFrontier : ℝ) : Prop :=
    (∀ n ∈ D, frequencyMagnitude n ≤ 4 * ratio * scale) ∧
    scale * gradientFrontier ≤ ∑ n ∈ D, frequencyMagnitude n ^ 2 * velocityModeEnergy (fun x => u (x, p)) n ∧
    ∃ v : WaveVector → ComplexVelocity,
      (∀ n ∉ D, v n = 0) ∧ (∀ n, waveDot n (v n) = 0) ∧ (∑ n ∈ D, ∑ i : Fin 3, ‖v n i‖ ^ 2) = 1 ∧
      amplitude ≤ Real.sqrt scale * (periodicBandPairing D v (velocityFourierCoeff (fun x => u (x, p)))).re ∧
      ∀ t ∈ Ico r p, ‖periodicBandPairing D v (velocityFourierCoeff (fun x => u (x, t)))‖ <
        (periodicBandPairing D v (velocityFourierCoeff (fun x => u (x, p)))).re

/-- A fixed solenoidal test at its first earlier velocity crossing, with
    finite input support and amplitude and gradient bounds in the root
    normalization. -/
def AnnularVelocityParent (u : Velocity) (r q scale ratio amplitude gradientFrontier : ℝ) : Prop :=
  ∃ p ∈ Ioo r q, ∃ D : Finset WaveVector, AnnularVelocityTestAt u D r p scale ratio amplitude gradientFrontier

theorem frequencyMagnitude_le_of_mem_recurrentOwnershipInputModes {Q : Finset OwnershipInteractionPacketIndex}
    {cutoff : ℝ}
    (hQ : ∀ z ∈ Q, (ownershipInputPacketModes z.2.1 ∩ annularCutoffModes cutoff).Nonempty ∧
      (ownershipInputPacketModes z.2.2 ∩ annularCutoffModes cutoff).Nonempty)
    {n : WaveVector} (hn : n ∈ ownershipInputClusterModes (recurrentOwnershipInputs Q)) :
    frequencyMagnitude n ≤ 4 * cutoff := by
  classical
  obtain ⟨j, hj, hn'⟩ := Finset.mem_biUnion.mp hn
  apply ownershipInputPacket_frequency_le_of_cutoff_overlap _ hn'
  change j ∈ (Q.image fun z => z.2.1) ∪ (Q.image fun z => z.2.2) at hj
  rcases Finset.mem_union.mp hj with hj | hj
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hj
    exact (hQ z hz).1
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hj
    exact (hQ z hz).2

theorem SolvesOn.annularVelocityTestAt_of_inputClusterFirstCrossing {T ν r t scale ratio frontier : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hscale : 0 < scale) (hratio : 0 < ratio) (hfrontier : 0 < frontier)
    (hr : 0 ≤ r) (hrt : r ≤ t) (ht : t < T) (S : Finset OwnershipInputPacketIndex)
    (hband : ∀ n ∈ ownershipInputClusterModes S, frequencyMagnitude n ≤ 4 * ratio * scale)
    (hhit : hu.ownershipInputClusterPower S t = scale * frontier)
    (hfirst : ∀ q ∈ Ico r t, hu.ownershipInputClusterPower S q < scale * frontier) :
    AnnularVelocityTestAt u (ownershipInputClusterModes S) r t scale ratio
      (Real.sqrt frontier / (4 * ratio)) frontier := by
  obtain ⟨v, hv, hvsol, hvunit, hvhit, hvfirst⟩ := hu.exists_velocity_test_at_input_cluster_first_crossing
    hr hrt ht (mul_pos hscale hfrontier) (by positivity) S hband hhit hfirst
  have hgrad := hu.ownershipInputClusterPower_le_bandGradient ⟨hr.trans hrt, ht⟩ S
  refine ⟨hband, hhit.symm.trans_le hgrad, v, hv, hvsol, hvunit, ?_, hvfirst⟩
  calc
    _ = Real.sqrt scale * (Real.sqrt (scale * frontier) / (4 * ratio * scale)) := by
      rw [Real.sqrt_mul hscale.le]
      field_simp [hscale.ne', hratio.ne']
      nlinarith only [Real.sq_sqrt hscale.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left hvhit (Real.sqrt_nonneg _)

/-- A bounded-input packet charge on a short window and a subthreshold reset
    give a strictly earlier first crossing of a fixed solenoidal test. -/
theorem SolvesOn.earlier_velocity_parent_of_short_band_packets {T ν r a q scale ratio d duration : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hscale : 0 < scale) (hratio : 0 < ratio) (hr : 0 ≤ r) (hra : r ≤ a) (haq : a < q) (hq : q < T)
    (hd : 0 < d) (hduration : 0 < duration) (hlen : scale ^ 2 * (q - a) ≤ duration)
    (P : Finset OwnershipInteractionPacketIndex)
    (hP : ∀ z ∈ P, (ownershipInputPacketModes z.2.1 ∩ annularCutoffModes (ratio * scale)).Nonempty ∧
      (ownershipInputPacketModes z.2.2 ∩ annularCutoffModes (ratio * scale)).Nonempty)
    (hpack : d ^ 2 ≤ ∑ z ∈ P, ‖∫ t in Ioc a q, ⟪ownershipInteractionPacketAtom (r := a) (s := q) z t,
      normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2) :
    let frontier := d / (4 * Real.sqrt duration)
    cellIntegral 0 (gradientSquared (fun x => u (x, r))) < scale * frontier →
    AnnularVelocityParent u r q scale ratio (Real.sqrt frontier / (4 * ratio)) frontier := by
  intro frontier hreset
  let S := recurrentOwnershipInputs P
  let D := ownershipInputClusterModes S
  have hband (n : WaveVector) (hn : n ∈ D) : frequencyMagnitude n ≤ 4 * ratio * scale := by
    simpa only [mul_assoc] using frequencyMagnitude_le_of_mem_recurrentOwnershipInputModes hP hn
  obtain ⟨t, ht, hforce⟩ := hu.earlier_inputCluster_of_short_ownership_charge (C := 1)
    (hr.trans hra) haq hq hd zero_lt_one hscale hduration hlen P
      (by simpa only [Complex.ofReal_one, one_smul] using hpack)
  have hhit : scale * frontier ≤ hu.ownershipInputClusterPower S t := by simpa only [div_one] using hforce
  have hresetS : hu.ownershipInputClusterPower S r < scale * frontier :=
    (hu.ownershipInputClusterPower_le_gradientSquared ⟨hr, hra.trans_lt (haq.trans hq)⟩ S 0).trans_lt hreset
  obtain ⟨p, hp, hpEq, hfirst⟩ := exists_first_crossing (hra.trans ht.1.le)
    ((hu.continuousOn_ownershipInputClusterPower (ht.2.trans hq) S).mono (Icc_subset_Icc_left hr)) hresetS hhit
  have hpq := hp.2.trans_lt ht.2
  have hfrontier : 0 < frontier := by dsimp only [frontier]; positivity
  exact ⟨p, ⟨hp.1, hpq⟩, D, hu.annularVelocityTestAt_of_inputClusterFirstCrossing
    hscale hratio hfrontier hr hp.1.le (hpq.trans hq) S hband hpEq hfirst⟩

/-- A short recurrent work interval either pays at the requested ratio or
    gives a fixed solenoidal velocity parent. -/
theorem SolvesOn.annularVisit_short_payment_or_velocity_parent {T ν r a q scale B ratio d : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hscale : 1 ≤ scale)
    (hr : 0 ≤ r) (hra : r ≤ a) (haq : a < q) (hq : q < T) (hB : 0 < B) (hsep : 2 * B ≤ ratio)
    (hd : 0 < d) (base : Space) (K : Finset ℤ) (E : Finset WaveVector)
    (hE₀ : 0 ∉ E) (hhi : ∀ n ∈ E, frequencyMagnitude n ≤ B * scale)
    (hlen : scale ^ 2 * (q - a) ≤ 4 / ν)
    (hcap : ∀ t ∈ Icc a q, scale * annularVisitEnergy K E (fun x => u (x, t)) ≤ 4 * d)
    (hcharge : let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
      d ≤ -scale * (∫ t in a..q, annularVisitConvectionWork K E (c t) (c t) (c t))) :
    let A := Real.sqrt ((2 * B + 3) ^ 3 * (4 * d))
    let payment := d * ν * ratio ^ 2 / (288 * B * A)
    let sourceCharge := d / (4 * (Real.sqrt (360 * B * (4 * d)) * Real.sqrt (4 / ν)))
    let frontier := sourceCharge / (4 * Real.sqrt (4 / ν))
    cellIntegral 0 (gradientSquared (fun x => u (x, r))) < scale * frontier →
    payment * scale⁻¹ ≤ (dissipationMeasure T ν base u (Ioc a q)).toReal ∨
      AnnularVelocityParent u r q scale ratio (Real.sqrt frontier / (4 * ratio)) frontier := by
  intro A payment sourceCharge frontier hreset
  have hscale₀ := zero_lt_one.trans_le hscale
  have ha := hr.trans hra
  rcases hu.annularVisit_capped_work_payment_or_fixedRatio hν hscale hB hsep hd
    ha haq.le hq base K E hE₀ hhi hcap hcharge with hpay | hlow
  · exact Or.inl hpay
  right
  have hratio : 0 < ratio := (mul_pos (by norm_num) hB).trans_le hsep
  have hsourcePos : 0 < sourceCharge := by dsimp only [sourceCharge]; positivity
  obtain ⟨P, hP, hpack⟩ := hu.annularVisit_short_lowInput_ownership_packets hν hmean hscale₀
    ha haq hq hB hd K E hE₀ hhi hlen hcap hlow
  exact hu.earlier_velocity_parent_of_short_band_packets hscale₀ hratio hr hra haq hq
    hsourcePos (by positivity) hlen P hP hpack hreset

private theorem SolvesOn.recurrent_annular_short_work_window {T ν R r : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {base : Space} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hR : 1 < R) (hr : r ∈ Ico 0 T)
    (w : ℕ → AnnularCoreStoppingInterval (T := T) (ν := ν) u base)
    (hchrono : ∀ n, (w n).paid.right < (w (n + 1)).paid.left)
    (hscale : Tendsto (fun n => (w n).paid.scale) atTop atTop)
    (hright : Tendsto (fun n => (w n).paid.right) atTop (𝓝 T))
    (roots shell : ℕ → ℕ) (hroots : StrictMono roots)
    (hvisit : Tendsto (fun k => shellOccupation (fun n => (w n).paid.scale) R (roots k) (shell k)) atTop atTop)
    (N : ℕ) :
    let scale (n : ℕ) := (w n).paid.scale
    let Λ (k : ℕ) := R ^ shell k * scale (roots k)
    let d := (annularFourierFrontier ν) ^ 2 / (8 * R)
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    ∀ᶠ k in atTop, ∃ J : Finset ℕ, (↑J : Set ℕ) = RelativeShell scale R (roots k) (shell k) ∧ N ≤ J.card ∧
      let K := annularVisitBands w J
      let E := K.biUnion periodicDyadicBandModes
      0 ∉ E ∧ (∀ n ∈ E, Λ k / 2 ≤ frequencyMagnitude n ∧ frequencyMagnitude n ≤ 8 * R * Λ k) ∧
      ∃ q ∈ Ioo r T, (∀ i ∈ J, q ≤ (w i).paid.right) ∧
        ∃ a ∈ Ico r q, Λ k ^ 2 * (q - a) ≤ 4 / ν ∧
          (∀ t ∈ Icc a q, Λ k * annularVisitEnergy K E (fun x => u (x, t)) ≤ 4 * d) ∧
          d ≤ -Λ k * (∫ t in a..q, annularVisitConvectionWork K E (c t) (c t) (c t)) := by
  classical
  intro scale Λ d c
  have hRpos := zero_lt_one.trans hR
  have hd : 0 < d := div_pos (sq_pos_of_pos (annularFourierFrontier_pos hν)) (by positivity)
  filter_upwards [hu.recurrent_annular_visit_work_after_fixed_reset hν hR hr w hchrono hscale hright
    roots shell hroots hvisit (N + 1)] with k hk
  obtain ⟨J, hJ, hcard, hfreq, hreset, hvisitTerm⟩ := hk
  let K := annularVisitBands w J
  let E := K.biUnion periodicDyadicBandModes
  have hE (l : ℤ) (hl : l ∈ K) : periodicDyadicBandModes l ⊆ E :=
    fun n hn => Finset.mem_biUnion.mpr ⟨l, hl, hn⟩
  have hE₀ : 0 ∉ E := by
    intro h
    obtain ⟨l, _, hl⟩ := Finset.mem_biUnion.mp h
    exact periodicDyadicBandModes_zero_notMem l hl
  have hJne : J.Nonempty := Finset.card_pos.mp ((Nat.zero_lt_succ N).trans_le hcard)
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image J (fun j => (w j).paid.right) hJne
  have hΛpos : 0 < Λ k := mul_pos (pow_pos hRpos _) (w (roots k)).paid.scalePositive
  have hterm := (hvisitTerm i hi).2.1
  have hrs := ((hvisitTerm i hi).1.trans (w i).paid.leftLtRight).le
  have hs := (w i).paid.rightLtTerminal
  obtain ⟨q, hq, _, _, a, ha, hlen, hcap, hwork⟩ :=
    hu.annularVisit_short_work_at_first_crossing hν hΛpos hd hr.1 hrs hs K E hE hE₀
      (fun n hn => (hfreq n hn).1) hreset hterm
  exact ⟨J, hJ, (Nat.le_succ N).trans hcard, hE₀, hfreq,
    q, ⟨hq.1, hq.2.trans_lt hs⟩, (fun j hj => hq.2.trans (hmin j hj)), a, ha, hlen, hcap, hwork⟩

set_option maxHeartbeats 1100000 in
/-- For every prescribed multiple of the reciprocal root scale, a late
    recurrent shell either pays that amount on a short window or produces
    a velocity parent with constants fixed before the shell is chosen. -/
theorem SolvesOn.recurrent_annular_short_payment_or_velocity_parent {T ν R r amp : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {base : Space} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hR : 1 < R)
    (hr : r ∈ Ico 0 T) (hamp : 0 < amp)
    (w : ℕ → AnnularCoreStoppingInterval (T := T) (ν := ν) u base)
    (hchrono : ∀ n, (w n).paid.right < (w (n + 1)).paid.left)
    (hscale : Tendsto (fun n => (w n).paid.scale) atTop atTop)
    (hright : Tendsto (fun n => (w n).paid.right) atTop (𝓝 T))
    (roots shell : ℕ → ℕ) (hroots : StrictMono roots)
    (hvisit : Tendsto (fun k => shellOccupation (fun n => (w n).paid.scale) R (roots k) (shell k)) atTop atTop) :
    let scale (n : ℕ) := (w n).paid.scale
    let Λ (k : ℕ) := R ^ shell k * scale (roots k)
    ∃ ratio ≥ 16 * R, ∃ amplitude > (0 : ℝ), ∃ frontier > (0 : ℝ), ∀ N : ℕ, ∀ᶠ k in atTop,
      ∃ J : Finset ℕ, (↑J : Set ℕ) = RelativeShell scale R (roots k) (shell k) ∧ N ≤ J.card ∧
        ∃ q ∈ Ioo r T, (∀ i ∈ J, q ≤ (w i).paid.right) ∧
          ∃ a ∈ Ico r q, Λ k ^ 2 * (q - a) ≤ 4 / ν ∧
            (amp * (Λ k)⁻¹ ≤ (dissipationMeasure T ν base u (Ioc a q)).toReal ∨
              AnnularVelocityParent u r q (Λ k) ratio amplitude frontier) := by
  classical
  intro scale Λ
  let B := 8 * R
  let d := (annularFourierFrontier ν) ^ 2 / (8 * R)
  let A := Real.sqrt ((2 * B + 3) ^ 3 * (4 * d))
  let need := amp * (288 * B * A) / (d * ν)
  let ratio := max (2 * B) (Real.sqrt need)
  let sourceCharge := d / (4 * (Real.sqrt (360 * B * (4 * d)) * Real.sqrt (4 / ν)))
  let frontier := sourceCharge / (4 * Real.sqrt (4 / ν))
  let amplitude := Real.sqrt frontier / (4 * ratio)
  have hRpos := zero_lt_one.trans hR
  have hB : 0 < B := by dsimp only [B]; positivity
  have hd : 0 < d := div_pos (sq_pos_of_pos (annularFourierFrontier_pos hν)) hB
  have hA : 0 < A := by dsimp only [A]; positivity
  have hneed : 0 ≤ need := by dsimp only [need]; positivity
  have hsep : 2 * B ≤ ratio := le_max_left _ _
  have hratio : 0 < ratio := (mul_pos (by norm_num) hB).trans_le hsep
  have hrR : 16 * R ≤ ratio := by dsimp only [ratio, B]; rw [show 16 * R = 2 * (8 * R) by ring]; exact le_max_left _ _
  have hfrontier : 0 < frontier := by dsimp only [frontier, sourceCharge]; positivity
  have hamp' : 0 < amplitude := by dsimp only [amplitude]; positivity
  have hpayCoef : amp ≤ d * ν * ratio ^ 2 / (288 * B * A) := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ = d * ν * need := by dsimp only [need]; field_simp [hd.ne', hν.ne']
      _ = d * ν * (Real.sqrt need) ^ 2 := by rw [Real.sq_sqrt hneed]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) _)
        (mul_nonneg hd.le hν.le)
  have hΛ (k : ℕ) : scale (roots k) ≤ Λ k :=
    le_mul_of_one_le_left (w (roots k)).paid.scalePositive.le (one_le_pow₀ hR.le)
  have hΛone : ∀ᶠ k in atTop, 1 ≤ Λ k :=
    (tendsto_atTop.mp (hscale.comp hroots.tendsto_atTop) 1).mono fun k hk => hk.trans (hΛ k)
  let D₀ := cellIntegral 0 (gradientSquared (fun x => u (x, r)))
  have hsmall : ∀ᶠ k in atTop, D₀ < Λ k * frontier := by
    filter_upwards [tendsto_atTop.mp (hscale.comp hroots.tendsto_atTop) ((D₀ + 1) / frontier)] with k hk
    have h := (div_le_iff₀ hfrontier).mp (hk.trans (hΛ k))
    linarith only [h]
  refine ⟨ratio, hrR, amplitude, hamp', frontier, hfrontier, fun N => ?_⟩
  filter_upwards [hu.recurrent_annular_short_work_window hν hR hr w hchrono hscale hright
    roots shell hroots hvisit N, hΛone, hsmall] with k hk hOne hresetSmall
  obtain ⟨J, hJ, hcard, hE₀, hfreq, q, hq, hterminal, a, ha, hlen, hcap, hwork⟩ := hk
  let K := annularVisitBands w J
  let E := K.biUnion periodicDyadicBandModes
  have hΛpos := zero_lt_one.trans_le hOne
  refine ⟨J, hJ, hcard, q, hq, hterminal, a, ha, hlen, ?_⟩
  rcases hu.annularVisit_short_payment_or_velocity_parent hν hmean hOne hr.1 ha.1 ha.2 hq.2
    hB hsep hd base K E hE₀ (fun n hn => (hfreq n hn).2) hlen hcap hwork hresetSmall with hpay | hparent
  · exact Or.inl ((mul_le_mul_of_nonneg_right hpayCoef (inv_nonneg.mpr hΛpos.le)).trans hpay)
  · exact Or.inr hparent

/-- The part of a velocity parent's gradient power above a prescribed floor
    gives an annular energy hit. The omitted low frequencies are bounded by
    the initial Leray energy. -/
theorem SolvesOn.exists_annular_energy_hit_of_velocity_parent
    {T ν r q scale ratio amplitude frontier δ L : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (hr : 0 ≤ r) (hq : q < T)
    (hscale : 0 < scale) (hfrontier : 0 < frontier) (hL : 1 ≤ L)
    (hallow : 128 * ratio * δ ^ 2 ≤ frontier / 4)
    (hlow : 2 * ((4 * L) ^ 2 * cellEnergy 0 u₀) ≤ scale * frontier)
    (hparent : AnnularVelocityParent u r q scale ratio amplitude frontier) :
    ∃ s ∈ Ioo r q, ∃ j : ℤ, L ≤ periodicDyadicScale j ∧ periodicDyadicScale j ≤ 4 * ratio * scale ∧
      δ ^ 2 ≤ periodicDyadicScale j *
        ∑ k ∈ periodicDyadicBandModes j, velocityModeEnergy (fun x => u (x, s)) k := by
  classical
  obtain ⟨s, hs, D, hfreq, hgrad, _⟩ := hparent
  let w (x : Space) := u (x, s)
  let g (k : WaveVector) := frequencyMagnitude k ^ 2 * velocityModeEnergy w k
  let Q := D.filter (fun k => 4 * L ≤ frequencyMagnitude k)
  let P := D.filter (fun k => ¬4 * L ≤ frequencyMagnitude k)
  let U := 4 * ratio * scale
  have hsT := hs.2.trans hq
  have hregular := hu.smoothPeriodicSolenoidal_slice ⟨hr.trans hs.1.le, hsT⟩
  have hsum := velocityModeEnergy_hasSum hregular.1.continuous hregular.2.1 0
  have henergy : (∑ k ∈ P, velocityModeEnergy w k) ≤ cellEnergy 0 u₀ :=
    (hsum.summable.sum_le_tsum P (fun k _ => velocityModeEnergy_nonneg w k)).trans
      (hsum.tsum_eq.trans_le (cellEnergy_le_initial hu hν ⟨hr.trans hs.1.le, hsT⟩ 0))
  have hP : (∑ k ∈ P, g k) ≤ (4 * L) ^ 2 * cellEnergy 0 u₀ := by
    calc
      _ ≤ ∑ k ∈ P, (4 * L) ^ 2 * velocityModeEnergy w k := by
        apply Finset.sum_le_sum
        intro k hk
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (frequencyMagnitude_nonneg k) (lt_of_not_ge (Finset.mem_filter.mp hk).2).le 2)
          (velocityModeEnergy_nonneg w k)
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left henergy (sq_nonneg _)
  have hsplit : (∑ k ∈ Q, g k) + (∑ k ∈ P, g k) = ∑ k ∈ D, g k :=
    Finset.sum_filter_add_sum_filter_not D (fun k => 4 * L ≤ frequencyMagnitude k) g
  change scale * frontier ≤ ∑ k ∈ D, g k at hgrad
  have hQ : scale * frontier / 2 ≤ ∑ k ∈ Q, g k := by linarith only [hgrad, hP, hlow, hsplit]
  have hQpos := (half_pos (mul_pos hscale hfrontier)).trans_le hQ
  have hQne : Q.Nonempty := by
    by_contra h
    simp [Finset.not_nonempty_iff_eq_empty.mp h] at hQpos
  have hQfreq (k : WaveVector) (hk : k ∈ Q) : 4 * L ≤ frequencyMagnitude k ∧ frequencyMagnitude k ≤ U :=
    ⟨(Finset.mem_filter.mp hk).2, hfreq _ (Finset.mem_filter.mp hk).1⟩
  obtain ⟨k, hk⟩ := hQne
  have hLU := (hQfreq k hk).1.trans (hQfreq k hk).2
  have htarget : 2 * U * (16 * δ ^ 2) < ∑ k ∈ Q, g k := by
    have hlim := mul_le_mul_of_nonneg_left hallow hscale.le
    have hprod := mul_pos hscale hfrontier
    dsimp only [U]
    nlinarith only [hlim, hQ, hprod]
  exact ⟨s, hs, exists_dyadicBand_energy_of_gradient (w := w) hL hLU Q hQfreq htarget⟩

/-- After a regular reset, a velocity parent with enough restricted
    gradient power gives a paid annular hit before the marked crossing. -/
theorem SolvesOn.exists_paid_annular_core_interval_of_velocity_parent
    {T ν r q scale ratio amplitude frontier δ L : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hr : 0 ≤ r) (hq : q < T)
    (hscale : 0 < scale) (hfrontier : 0 < frontier) (hL : 1 ≤ L) (hδ : 0 < δ)
    (hallow : 128 * ratio * δ ^ 2 ≤ frontier / 4)
    (hlow : 2 * ((4 * L) ^ 2 * cellEnergy 0 u₀) ≤ scale * frontier)
    (base : Space) (hreset : 4 * cellIntegral base (gradientSquared (fun x => u (x, r))) < L * δ ^ 2)
    (hparent : AnnularVelocityParent u r q scale ratio amplitude frontier) :
    ∃ j : ℤ, ∃ w : PaidStoppingInterval (dissipationMeasure T ν base u) T (annularCorePayment ν δ),
      r < w.left ∧ w.right < q ∧ L ≤ w.scale ∧ w.scale ≤ 4 * ratio * scale ∧
      w.scale = periodicDyadicScale j ∧ δ ^ 2 = w.scale *
        ∑ k ∈ periodicDyadicBandModes j, velocityModeEnergy (fun x => u (x, w.right)) k := by
  obtain ⟨s, hs, j, hjL, hjU, hhit⟩ :=
    hu.exists_annular_energy_hit_of_velocity_parent hν.le hr hq hscale hfrontier hL hallow hlow hparent
  have hresetj := hreset.trans_le (mul_le_mul_of_nonneg_right hjL (sq_nonneg δ))
  obtain ⟨v, hleft, hright, hscalej, hfinal⟩ := hu.exists_paid_annular_core_interval hmean hν
    (periodicDyadicScale_pos j) hδ hr hs.1.le (hs.2.trans hq) (periodicDyadicBandModes j) (periodicDyadicBandModes_zero_notMem j)
    (fun k hk => (mem_periodicDyadicBandModes.mp hk).1.le) (fun k hk => (mem_periodicDyadicBandModes.mp hk).2.le)
    base hresetj hhit
  refine ⟨j, v, hleft, hright.trans_lt hs.2, hjL.trans_eq hscalej.symm, hscalej.trans_le hjU, hscalej, ?_⟩
  rw [hscalej]
  exact hfinal

set_option maxHeartbeats 600000 in
/-- At the power cutoff, the earlier annulus lies between a constant
    times the square root of the root scale and the cutoff. The smaller
    crossing threshold can use the actual tail energy of the reset band. -/
theorem SolvesOn.eventually_paid_annular_interval_of_power_velocity_parent
    {T ν r C frontier : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hr : r ∈ Ico 0 T) (hC : 0 < C) (hfrontier : 0 < frontier) (base : Space) :
    ∃ β > (0 : ℝ), ∀ᶠ scale : ℝ in atTop,
      let ratio := C * Real.sqrt scale
      let δ := Real.sqrt (frontier / (512 * ratio))
      ∀ (q amplitude : ℝ), q < T → AnnularVelocityParent u r q scale ratio amplitude frontier →
        ∃ j : ℤ, ∃ w : PaidStoppingInterval (dissipationMeasure T ν base u) T (annularCorePayment ν δ),
          r < w.left ∧ w.right < q ∧ β * Real.sqrt scale ≤ w.scale ∧ w.scale ≤ 4 * ratio * scale ∧
          w.scale = periodicDyadicScale j ∧ δ ^ 2 = w.scale *
            ∑ k ∈ periodicDyadicBandModes j, velocityModeEnergy (fun x => u (x, w.right)) k := by
  let E := cellEnergy 0 u₀
  have hE : 0 ≤ E := cellEnergy_nonneg 0 u₀
  let β := Real.sqrt (frontier / (32 * (E + 1)))
  have hβ : 0 < β := Real.sqrt_pos.mpr (div_pos hfrontier (by positivity))
  let ε := β * frontier / (512 * C)
  have hε : 0 < ε := by dsimp only [ε]; positivity
  obtain ⟨M, hM, hreset⟩ := hu.exists_small_band_reset hr hε
  refine ⟨β, hβ, ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 ((M / β) ^ 2))] with scale hsize
  intro ratio δ q amplitude hq hparent
  have hscale := zero_lt_one.trans_le ((le_max_left _ _).trans hsize)
  have hsqrt := Real.sqrt_pos.mpr hscale
  have hratio : 0 < ratio := mul_pos hC hsqrt
  have hδ₂ : δ ^ 2 = frontier / (512 * ratio) := Real.sq_sqrt (by positivity)
  have hδ : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  let L := β * Real.sqrt scale
  have hML : M ≤ L := by
    have hMβ : 0 ≤ M / β := div_nonneg (zero_le_one.trans hM) hβ.le
    have hroot := (Real.le_sqrt hMβ hscale.le).mpr ((le_max_right _ _).trans hsize)
    simpa only [L, mul_comm β] using (div_le_iff₀ hβ).mp hroot
  have hLδ : L * δ ^ 2 = ε := by
    rw [hδ₂]
    dsimp only [L, ratio, ε]
    field_simp [hC.ne', hsqrt.ne']
  have hallow : 128 * ratio * δ ^ 2 ≤ frontier / 4 := by
    apply le_of_eq
    rw [hδ₂]
    field_simp [hratio.ne']
    ring
  have hlow : 2 * ((4 * L) ^ 2 * E) ≤ scale * frontier := by
    have hβ₂ : β ^ 2 = frontier / (32 * (E + 1)) := Real.sq_sqrt (by positivity)
    have hbudget : 32 * β ^ 2 * (E + 1) = frontier := by
      rw [hβ₂]
      field_simp [show E + 1 ≠ 0 by positivity]
    calc
      _ = scale * (32 * β ^ 2 * E) := by simp only [L, mul_pow, Real.sq_sqrt hscale.le]; ring
      _ ≤ scale * (32 * β ^ 2 * (E + 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)) hscale.le
      _ = _ := by rw [hbudget]
  obtain ⟨s, hs, j, hjL, hjU, hhit⟩ :=
    hu.exists_annular_energy_hit_of_velocity_parent hν.le hr.1 hq hscale hfrontier (hM.trans hML) hallow hlow hparent
  let μ := periodicDyadicScale j
  have hμ := periodicDyadicScale_pos j
  have hlo (k : WaveVector) (hk : k ∈ periodicDyadicBandModes j) : μ ≤ frequencyMagnitude k :=
    (mem_periodicDyadicBandModes.mp hk).1.le
  have hsmall := hreset μ (periodicDyadicBandModes j) ((hML.trans hjL)) hlo
  have hthreshold : ε / μ ≤ δ ^ 2 := (div_le_iff₀ hμ).mpr (by
    rw [← hLδ, mul_comm _ μ]
    exact mul_le_mul_of_nonneg_right hjL (sq_nonneg δ))
  obtain ⟨v, hleft, hright, hscalej, henergy⟩ := hu.exists_paid_annular_core_interval_of_small_reset hmean hν hμ hδ
    hr.1 hs.1.le (hs.2.trans hq) (periodicDyadicBandModes j) (periodicDyadicBandModes_zero_notMem j)
    hlo (fun k hk => (mem_periodicDyadicBandModes.mp hk).2.le) base (hsmall.trans_le hthreshold) hhit
  refine ⟨j, v, hleft, hright.trans_lt hs.2, hjL.trans_eq hscalej.symm, hscalej.trans_le hjU, hscalej, ?_⟩
  rw [hscalej]
  exact henergy

set_option maxHeartbeats 800000 in
/-- At the power cutoff the payment alternative has a fixed physical
    size. The other alternative is an earlier paid annulus with the
    threshold inherited from that cutoff. -/
theorem SolvesOn.recurrent_annular_physical_payment_or_power_paid_interval {T ν R : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {base : Space} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hR : 1 < R)
    (w : ℕ → AnnularCoreStoppingInterval (T := T) (ν := ν) u base)
    (hchrono : ∀ n, (w n).paid.right < (w (n + 1)).paid.left)
    (hscale : Tendsto (fun n => (w n).paid.scale) atTop atTop)
    (hright : Tendsto (fun n => (w n).paid.right) atTop (𝓝 T))
    (roots shell : ℕ → ℕ) (hroots : StrictMono roots)
    (hvisit : Tendsto (fun k => shellOccupation (fun n => (w n).paid.scale) R (roots k) (shell k)) atTop atTop) :
    let scale (n : ℕ) := (w n).paid.scale
    let Λ (k : ℕ) := R ^ shell k * scale (roots k)
    let ratio (k : ℕ) := 16 * R * Real.sqrt (Λ k)
    let δ (frontier : ℝ) (k : ℕ) := Real.sqrt (frontier / (512 * ratio k))
    ∃ floor > (0 : ℝ), ∃ frontier > (0 : ℝ), ∀ r ∈ Ico 0 T, ∃ β > (0 : ℝ), ∀ N : ℕ, ∀ᶠ k in atTop,
      ∃ J : Finset ℕ, (↑J : Set ℕ) = RelativeShell scale R (roots k) (shell k) ∧ N ≤ J.card ∧
        ∃ q ∈ Ioo r T, (∀ i ∈ J, q ≤ (w i).paid.right) ∧
          ∃ a ∈ Ico r q, Λ k ^ 2 * (q - a) ≤ 4 / ν ∧
            (floor ≤ (dissipationMeasure T ν base u (Ioc a q)).toReal ∨
              ∃ j : ℤ, ∃ v : PaidStoppingInterval (dissipationMeasure T ν base u) T (annularCorePayment ν (δ frontier k)),
                r < v.left ∧ v.right < q ∧ β * Real.sqrt (Λ k) ≤ v.scale ∧ v.scale ≤ 4 * ratio k * Λ k ∧
                v.scale = periodicDyadicScale j ∧ (δ frontier k) ^ 2 = v.scale *
                  ∑ n ∈ periodicDyadicBandModes j, velocityModeEnergy (fun x => u (x, v.right)) n) := by
  intro scale Λ ratio δ
  let B := 8 * R
  let C := 16 * R
  let d := (annularFourierFrontier ν) ^ 2 / (8 * R)
  let A := Real.sqrt ((2 * B + 3) ^ 3 * (4 * d))
  let floor := d * ν * C ^ 2 / (288 * B * A)
  let sourceCharge := d / (4 * (Real.sqrt (360 * B * (4 * d)) * Real.sqrt (4 / ν)))
  let frontier := sourceCharge / (4 * Real.sqrt (4 / ν))
  have hRpos := zero_lt_one.trans hR
  have hB : 0 < B := by dsimp only [B]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  have hd : 0 < d := div_pos (sq_pos_of_pos (annularFourierFrontier_pos hν)) hB
  have hA : 0 < A := by dsimp only [A]; positivity
  have hfloor : 0 < floor := by dsimp only [floor]; positivity
  have hfrontier : 0 < frontier := by dsimp only [frontier, sourceCharge]; positivity
  refine ⟨floor, hfloor, frontier, hfrontier, fun r hr => ?_⟩
  obtain ⟨β, hβ, hpower⟩ := hu.eventually_paid_annular_interval_of_power_velocity_parent hν hmean hr hC hfrontier base
  have hΛ : Tendsto Λ atTop atTop := tendsto_atTop.mpr fun bound =>
    (tendsto_atTop.mp (hscale.comp hroots.tendsto_atTop) bound).mono fun k hk =>
      hk.trans (le_mul_of_one_le_left (w (roots k)).paid.scalePositive.le (one_le_pow₀ hR.le))
  let D₀ := cellIntegral 0 (gradientSquared (fun x => u (x, r)))
  have hsmall : ∀ᶠ k in atTop, D₀ < Λ k * frontier := by
    filter_upwards [tendsto_atTop.mp hΛ ((D₀ + 1) / frontier)] with k hk
    have h := (div_le_iff₀ hfrontier).mp hk
    linarith only [h]
  have hpowered := hΛ.eventually hpower
  refine ⟨β, hβ, fun N => ?_⟩
  filter_upwards [hu.recurrent_annular_short_work_window hν hR hr w hchrono hscale hright roots shell hroots hvisit N,
    tendsto_atTop.mp hΛ 1, hsmall, hpowered] with k hk hOne hresetK hpowerK
  obtain ⟨J, hJ, hcard, hE₀, hfreq, q, hq, hterms, a, ha, hlen, hcap, hwork⟩ := hk
  let K := annularVisitBands w J
  let E := K.biUnion periodicDyadicBandModes
  have hΛpos := zero_lt_one.trans_le hOne
  have hsep : 2 * B ≤ ratio k := by
    have hsqrt : 1 ≤ Real.sqrt (Λ k) := (Real.le_sqrt zero_le_one hΛpos.le).mpr (by simpa only [one_pow] using hOne)
    calc
      _ = C := by dsimp only [B, C]; ring
      _ ≤ C * Real.sqrt (Λ k) := le_mul_of_one_le_right hC.le hsqrt
  rcases hu.annularVisit_short_payment_or_velocity_parent hν hmean hOne hr.1 ha.1 ha.2 hq.2
    hB hsep hd base K E hE₀ (fun n hn => (hfreq n hn).2) hlen hcap hwork hresetK with hpay | hparent
  · have hpaid : d * ν * (ratio k) ^ 2 / (288 * B * A) * (Λ k)⁻¹ ≤
        (dissipationMeasure T ν base u (Ioc a q)).toReal := hpay
    have heq : d * ν * (ratio k) ^ 2 / (288 * B * A) * (Λ k)⁻¹ = floor := by
      change d * ν * (C * Real.sqrt (Λ k)) ^ 2 / (288 * B * A) * (Λ k)⁻¹ = floor
      simp only [floor, mul_pow, Real.sq_sqrt hΛpos.le]
      field_simp [hB.ne', hA.ne', hΛpos.ne']
    rw [heq] at hpaid
    exact ⟨J, hJ, hcard, q, hq, hterms, a, ha, hlen, Or.inl hpaid⟩
  · exact ⟨J, hJ, hcard, q, hq, hterms, a, ha, hlen, Or.inr (hpowerK q _ hq.2 hparent)⟩

/-- A fixed reset with small remaining physical dissipation forces the
    annular alternative for every sufficiently late recurrent shell. -/
theorem SolvesOn.recurrent_annular_power_paid_intervals_after_reset {T ν R t₀ : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {base : Space} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hR : 1 < R) (ht₀ : t₀ ∈ Ico 0 T)
    (w : ℕ → AnnularCoreStoppingInterval (T := T) (ν := ν) u base)
    (hchrono : ∀ n, (w n).paid.right < (w (n + 1)).paid.left)
    (hscale : Tendsto (fun n => (w n).paid.scale) atTop atTop)
    (hright : Tendsto (fun n => (w n).paid.right) atTop (𝓝 T))
    (roots shell : ℕ → ℕ) (hroots : StrictMono roots)
    (hvisit : Tendsto (fun k => shellOccupation (fun n => (w n).paid.scale) R (roots k) (shell k)) atTop atTop) :
    let scale (n : ℕ) := (w n).paid.scale
    let Λ (k : ℕ) := R ^ shell k * scale (roots k)
    let ratio (k : ℕ) := 16 * R * Real.sqrt (Λ k)
    let δ (frontier : ℝ) (k : ℕ) := Real.sqrt (frontier / (512 * ratio k))
    ∃ r ∈ Ico t₀ T, ∃ frontier > (0 : ℝ), ∃ β > (0 : ℝ), ∀ N : ℕ, ∀ᶠ k in atTop,
      ∃ J : Finset ℕ, (↑J : Set ℕ) = RelativeShell scale R (roots k) (shell k) ∧ N ≤ J.card ∧
        ∃ j : ℤ, ∃ v : PaidStoppingInterval (dissipationMeasure T ν base u) T (annularCorePayment ν (δ frontier k)),
          r < v.left ∧ (∀ i ∈ J, v.right < (w i).paid.right) ∧
          β * Real.sqrt (Λ k) ≤ v.scale ∧ v.scale ≤ 4 * ratio k * Λ k ∧
          v.scale = periodicDyadicScale j ∧ (δ frontier k) ^ 2 = v.scale *
            ∑ n ∈ periodicDyadicBandModes j, velocityModeEnergy (fun x => u (x, v.right)) n := by
  intro scale Λ ratio δ
  obtain ⟨floor, hfloor, frontier, hfrontier, hrec⟩ :=
    hu.recurrent_annular_physical_payment_or_power_paid_interval hν hmean hR w hchrono hscale hright
      roots shell hroots hvisit
  haveI := dissipationMeasure_finite hu hν.le base
  obtain ⟨r₁, hr₁, htail⟩ := exists_reset_dissipation_lt hu hν.le (ht₀.1.trans_lt ht₀.2) hfloor base
  let r := max t₀ r₁
  have hr : r ∈ Ico 0 T := ⟨ht₀.1.trans (le_max_left _ _), max_lt ht₀.2 hr₁.2⟩
  obtain ⟨β, hβ, hlate⟩ := hrec r hr
  refine ⟨r, ⟨le_max_left _ _, hr.2⟩, frontier, hfrontier, β, hβ, fun N => ?_⟩
  filter_upwards [hlate N] with k hk
  obtain ⟨J, hJ, hcard, q, hq, hterms, a, ha, _, hpay | hhit⟩ := hk
  · have hsub : Ioc a q ⊆ Ioo r₁ T := fun t ht =>
      ⟨((le_max_right _ _).trans ha.1).trans_lt ht.1, ht.2.trans_lt hq.2⟩
    have hsmall := (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans_lt htail
    exact (not_le_of_gt hsmall hpay).elim
  · obtain ⟨j, v, hleft, hright, hlo, hhi, hscalej, hhit⟩ := hhit
    exact ⟨J, hJ, hcard, j, v, hleft, fun i hi => hright.trans_le (hterms i hi), hlo, hhi, hscalej, hhit⟩

set_option maxHeartbeats 1150000 in
/-- Beyond a reset with small remaining dissipation, each sufficiently
    late recurrent shell yields an earlier paid annulus. Its energy
    frontier is fixed across the shells, including when the input ratio
    grows as the square root of the shell scale. -/
theorem SolvesOn.recurrent_annular_uniform_paid_intervals_after_reset {T ν R : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {base : Space} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hR : 1 < R)
    (w : ℕ → AnnularCoreStoppingInterval (T := T) (ν := ν) u base)
    (hchrono : ∀ n, (w n).paid.right < (w (n + 1)).paid.left)
    (hscale : Tendsto (fun n => (w n).paid.scale) atTop atTop)
    (hright : Tendsto (fun n => (w n).paid.right) atTop (𝓝 T))
    (roots shell : ℕ → ℕ) (hroots : StrictMono roots)
    (hvisit : Tendsto (fun k => shellOccupation (fun n => (w n).paid.scale) R (roots k) (shell k)) atTop atTop) :
    let scale (n : ℕ) := (w n).paid.scale
    let Λ (k : ℕ) := R ^ shell k * scale (roots k)
    ∃ δ > (0 : ℝ), ∀ t₀ ∈ Ico 0 T, ∃ r ∈ Ico t₀ T, ∀ (lower : ℝ) (N : ℕ), ∀ᶠ k in atTop,
      ∃ J : Finset ℕ, (↑J : Set ℕ) = RelativeShell scale R (roots k) (shell k) ∧ N ≤ J.card ∧
        ∃ j : ℤ, ∃ v : PaidStoppingInterval (dissipationMeasure T ν base u) T (annularCorePayment ν δ),
          r < v.left ∧ (∀ i ∈ J, v.right < (w i).paid.right) ∧ lower ≤ v.scale ∧
          Real.sqrt (Λ k) ≤ v.scale ∧ v.scale ≤ (16 * R * Real.sqrt (Λ k)) * Λ k ∧ v.scale = periodicDyadicScale j ∧
          δ ^ 2 = v.scale * ∑ n ∈ periodicDyadicBandModes j, velocityModeEnergy (fun x => u (x, v.right)) n := by
  intro scale Λ
  let B := 8 * R
  let C := 16 * R
  let d := (annularFourierFrontier ν) ^ 2 / (8 * R)
  let A := Real.sqrt ((2 * B + 3) ^ 3 * (4 * d))
  let floor := d * ν * C ^ 2 / (288 * B * A)
  have hB : 1 ≤ B := by dsimp only [B]; linarith only [hR]
  have hBpos := zero_lt_one.trans_le hB
  have hC : 2 * B ≤ C := by dsimp only [B, C]; linarith
  have hd : 0 < d := div_pos (sq_pos_of_pos (annularFourierFrontier_pos hν)) hBpos
  have hfloor : 0 < floor := by dsimp only [floor, A, C]; positivity
  have hΛ : Tendsto Λ atTop atTop := tendsto_atTop.mpr fun bound =>
    (tendsto_atTop.mp (hscale.comp hroots.tendsto_atTop) bound).mono fun k hk =>
      hk.trans (le_mul_of_one_le_left (w (roots k)).paid.scalePositive.le (one_le_pow₀ hR.le))
  obtain ⟨δ, hδ, hpaid⟩ := hu.exists_paid_annulus_of_short_lowInput_charge hν hmean
    (half_pos hd) (by positivity : 0 < 4 / ν) hB (Real.sqrt_pos.mpr (by positivity : 0 < 4 * d)) base
  haveI := dissipationMeasure_finite hu hν.le base
  refine ⟨δ, hδ, fun t₀ ht₀ => ?_⟩
  obtain ⟨r₁, hr₁, htail⟩ := exists_reset_dissipation_lt hu hν.le (ht₀.1.trans_lt ht₀.2) hfloor base
  let r := max t₀ r₁
  have hr : r ∈ Ico 0 T := ⟨ht₀.1.trans (le_max_left _ _), max_lt ht₀.2 hr₁.2⟩
  refine ⟨r, ⟨le_max_left _ _, hr.2⟩, fun lower N => ?_⟩
  obtain ⟨S, hS, hresidence⟩ := hpaid r hr lower
  filter_upwards [hu.recurrent_annular_short_work_window hν hR hr w hchrono hscale hright roots shell hroots hvisit N,
    tendsto_atTop.mp hΛ S] with k hk hlarge
  obtain ⟨J, hJ, hcard, hE₀, hfreq, q, hq, hterms, a, ha, hlen, hcap, hwork⟩ := hk
  let K := annularVisitBands w J
  let E := K.biUnion periodicDyadicBandModes
  let ratio := C * Real.sqrt (Λ k)
  have hOne : 1 ≤ Λ k := hS.trans hlarge
  have hpos : 0 < Λ k := zero_lt_one.trans_le hOne
  have hroot : 1 ≤ Real.sqrt (Λ k) := (Real.le_sqrt zero_le_one hpos.le).mpr (by simpa using hOne)
  have hratio : 1 ≤ ratio :=
    ((by linarith : 1 ≤ 2 * B).trans hC).trans (le_mul_of_one_le_right (by positivity : 0 ≤ C) hroot)
  rcases hu.annularVisit_capped_work_payment_or_lowInput hν hOne hBpos hC hd
    (hr.1.trans ha.1) ha.2.le hq.2 base K E hE₀ (fun n hn => (hfreq n hn).2) hcap hwork with hpay | hlow
  · have hsub : Ioc a q ⊆ Ioo r₁ T := fun t ht =>
      ⟨((le_max_right _ _).trans ha.1).trans_lt ht.1, ht.2.trans_lt hq.2⟩
    have hsmall := (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans_lt htail
    exact (not_le_of_gt hsmall hpay).elim
  let l := normalizedTime (Λ k) a a
  let b := normalizedTime (Λ k) a q
  let clock := physicalTime (Λ k) a
  let Z := annularVisitNormalizedTest K E (Λ k) a u
  let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
  have hmap : MapsTo clock (Icc l b) (Icc a q) := fun τ hτ =>
    ⟨(physicalTime_normalizedTime hpos.ne' a a).symm.trans_le (physicalTime_monotone (Λ k) a hτ.1),
      (physicalTime_monotone (Λ k) a hτ.2).trans_eq (physicalTime_normalizedTime hpos.ne' a q)⟩
  have hclock : Continuous clock := by unfold clock physicalTime; fun_prop
  have hc (n : WaveVector) : ContinuousOn (fun t => c t n) (Icc a q) :=
    (hu.continuousOn_velocityFourierCoeff hq.2 n).mono (Icc_subset_Icc_left (hr.1.trans ha.1))
  have hZ (n : WaveVector) : ContinuousOn (fun τ => Z τ n) (Icc l b) :=
    ((continuousOn_periodicLerayLocalizedModes E (annularVisitSoftUnionMask K)
      (annularVisitSoftUnionMask_measurable K) (annularVisitSoftUnionMask_abs_le_one K) c hc n).comp
      hclock.continuousOn hmap).const_smul _
  have hprofile : ∀ᵐ τ ∂volume.restrict (Ioc l b), (Λ k) ^ 3 * (∑ n ∈ E, ‖Z τ n‖ ^ 2) ≤
      (Real.sqrt (4 * d)) ^ 2 := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Ioc l b))] with τ hτ
    let t := clock τ
    have ht := hmap (Ioc_subset_Icc_self hτ)
    have hw := hu.smoothPeriodicSolenoidal_slice ⟨hr.1.trans (ha.1.trans ht.1), ht.2.trans_lt hq.2⟩
    have htest := sum_sq_annularVisitTestModes_le_energy K E hE₀ (fun x => u (x, t))
      (fun n _ => velocityFourierCoeff_solenoidal hw n)
    have hnorm (n : WaveVector) : ‖Z τ n‖ = (Λ k)⁻¹ * ‖annularVisitTestModes K E (c t) n‖ := by
      change ‖(((Λ k : ℝ) : ℂ)⁻¹) • annularVisitTestModes K E (c t) n‖ = _
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    simp_rw [hnorm, mul_pow, ← Finset.mul_sum]
    rw [Real.sq_sqrt (by positivity), ← mul_assoc, show (Λ k) ^ 3 * (Λ k)⁻¹ ^ 2 = Λ k by field_simp [hpos.ne']]
    exact (mul_le_mul_of_nonneg_left htest hpos.le).trans (hcap t ht)
  have hcharge : d / 2 ≤ ‖∫ τ in Ioc l b, normalizedLowInputPairing E (Λ k) a ratio u Z τ‖ :=
    hlow.trans ((neg_le_abs _).trans (Complex.abs_re_le_norm _))
  obtain ⟨j, v, hleft, hright, hlo, hfloorScale, hhi, hscalej, henergy⟩ := hresidence (Λ k) hlarge ratio hratio
    ha.1 ha.2 hq.2 hlen E Z hfreq (fun n _ => hZ n) hprofile hcharge
  exact ⟨J, hJ, hcard, j, v, hleft, fun i hi => hright.trans_le (hterms i hi), hlo, hfloorScale, hhi, hscalej, henergy⟩

/-- Successive resets select disjoint residence intervals with a common
    energy frontier. The interval at index `n` precedes every terminal
    in a recurrent block with at least `n + 1` visits. -/
theorem SolvesOn.exists_chronological_uniform_recurrent_annular_intervals {T ν R : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {base : Space} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hR : 1 < R)
    (w : ℕ → AnnularCoreStoppingInterval (T := T) (ν := ν) u base)
    (hchrono : ∀ n, (w n).paid.right < (w (n + 1)).paid.left)
    (hscale : Tendsto (fun n => (w n).paid.scale) atTop atTop)
    (hright : Tendsto (fun n => (w n).paid.right) atTop (𝓝 T))
    (roots shell : ℕ → ℕ) (hroots : StrictMono roots)
    (hvisit : Tendsto (fun k => shellOccupation (fun n => (w n).paid.scale) R (roots k) (shell k)) atTop atTop) :
    let scale (n : ℕ) := (w n).paid.scale
    let Λ (k : ℕ) := R ^ shell k * scale (roots k)
    ∃ δ > (0 : ℝ), ∃ v : ℕ → PaidStoppingInterval (dissipationMeasure T ν base u) T (annularCorePayment ν δ),
      (∀ n, ∃ k : ℕ, ∃ J : Finset ℕ,
        (↑J : Set ℕ) = RelativeShell scale R (roots k) (shell k) ∧ n + 1 ≤ J.card ∧
        (∀ i ∈ J, (v n).right < (w i).paid.right) ∧ Real.sqrt (Λ k) ≤ (v n).scale ∧
        (v n).scale ≤ (16 * R * Real.sqrt (Λ k)) * Λ k ∧
        ∃ j : ℤ, (v n).scale = periodicDyadicScale j ∧ δ ^ 2 = (v n).scale *
          ∑ m ∈ periodicDyadicBandModes j, velocityModeEnergy (fun x => u (x, (v n).right)) m) ∧
      (∀ n, (v n).right < (v (n + 1)).left) ∧
      Tendsto (fun n => (v n).scale) atTop atTop ∧ Tendsto (fun n => (v n).left) atTop (𝓝 T) ∧
      Summable (fun n => (v n).scale⁻¹) ∧
      (∑' n, (v n).scale⁻¹) ≤ (cellEnergy base u₀ / 2) / annularCorePayment ν δ := by
  intro scale Λ
  have hT := ((w 0).paid.leftNonneg.trans_lt (w 0).paid.leftLtRight).trans (w 0).paid.rightLtTerminal
  obtain ⟨δ, hδ, hrec⟩ := hu.recurrent_annular_uniform_paid_intervals_after_reset
    hν hmean hR w hchrono hscale hright roots shell hroots hvisit
  let P (n : ℕ) (v : PaidStoppingInterval (dissipationMeasure T ν base u) T (annularCorePayment ν δ)) :=
    ∃ k : ℕ, ∃ J : Finset ℕ, (↑J : Set ℕ) = RelativeShell scale R (roots k) (shell k) ∧ n + 1 ≤ J.card ∧
      (∀ i ∈ J, v.right < (w i).paid.right) ∧ Real.sqrt (Λ k) ≤ v.scale ∧ v.scale ≤ (16 * R * Real.sqrt (Λ k)) * Λ k ∧
      ∃ j : ℤ, v.scale = periodicDyadicScale j ∧ δ ^ 2 = v.scale *
        ∑ m ∈ periodicDyadicBandModes j, velocityModeEnergy (fun x => u (x, v.right)) m
  have hrestart (n : ℕ) (t₀ : ℝ) (ht₀ : t₀ ∈ Ico 0 T) (lower : ℝ) :
      ∃ v : PaidStoppingInterval (dissipationMeasure T ν base u) T (annularCorePayment ν δ),
        P n v ∧ t₀ < v.left ∧ lower ≤ v.scale := by
    obtain ⟨r, hr, hlate⟩ := hrec t₀ ht₀
    obtain ⟨k, J, hJ, hcard, j, v, hleft, hterm, hlo, hfloorScale, hhi, hband, hhit⟩ := (hlate lower (n + 1)).exists
    exact ⟨v, ⟨k, J, hJ, hcard, hterm, hfloorScale, hhi, j, hband, hhit⟩, hr.1.trans_lt hleft, hlo⟩
  obtain ⟨v, hv, horder, hpScale, hpLeft⟩ := exists_chronological_paid_intervals_with_index hT P hrestart
  let chain := chargedScaleChain_of_chronological_intervals hu hν.le base hR
    (annularCorePayment_pos hν hδ) v horder hpScale
  have hsum := reciprocal_budget chain.scalePositive chain.rootChargePositive chain.rootPayment chain.prefixBudget
  refine ⟨δ, hδ, v, hv, horder, hpScale, hpLeft, hsum.1, ?_⟩
  simpa only [chain, chargedScaleChain_of_chronological_intervals, chargedScaleChain_of_dissipation_payments,
    Nat.cast_one, one_mul] using hsum.2

/-- For every prescribed payment multiple, a late recurrent shell either
    pays that multiple of its reciprocal scale or gives a paid annular hit
    after the reset and strictly before all the selected visit terminals. -/
theorem SolvesOn.recurrent_annular_short_payment_or_paid_interval {T ν R r amp : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {base : Space} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hR : 1 < R)
    (hr : r ∈ Ico 0 T) (hamp : 0 < amp)
    (w : ℕ → AnnularCoreStoppingInterval (T := T) (ν := ν) u base)
    (hchrono : ∀ n, (w n).paid.right < (w (n + 1)).paid.left)
    (hscale : Tendsto (fun n => (w n).paid.scale) atTop atTop)
    (hright : Tendsto (fun n => (w n).paid.right) atTop (𝓝 T))
    (roots shell : ℕ → ℕ) (hroots : StrictMono roots)
    (hvisit : Tendsto (fun k => shellOccupation (fun n => (w n).paid.scale) R (roots k) (shell k)) atTop atTop) :
    let scale (n : ℕ) := (w n).paid.scale
    let Λ (k : ℕ) := R ^ shell k * scale (roots k)
    ∃ ratio ≥ 16 * R, ∃ δ > (0 : ℝ), ∀ lower : ℝ, ∀ N : ℕ, ∀ᶠ k in atTop,
      ∃ J : Finset ℕ, (↑J : Set ℕ) = RelativeShell scale R (roots k) (shell k) ∧ N ≤ J.card ∧
        ∃ q ∈ Ioo r T, (∀ i ∈ J, q ≤ (w i).paid.right) ∧
          ∃ a ∈ Ico r q, Λ k ^ 2 * (q - a) ≤ 4 / ν ∧
            (amp * (Λ k)⁻¹ ≤ (dissipationMeasure T ν base u (Ioc a q)).toReal ∨
              ∃ j : ℤ, ∃ v : PaidStoppingInterval (dissipationMeasure T ν base u) T (annularCorePayment ν δ),
                r < v.left ∧ v.right < q ∧ lower ≤ v.scale ∧ v.scale ≤ 4 * ratio * Λ k ∧
                v.scale = periodicDyadicScale j ∧ δ ^ 2 = v.scale *
                  ∑ n ∈ periodicDyadicBandModes j, velocityModeEnergy (fun x => u (x, v.right)) n) := by
  intro scale Λ
  obtain ⟨ratio, hratio, amplitude, _, frontier, hfrontier, hrec⟩ :=
    hu.recurrent_annular_short_payment_or_velocity_parent hν hmean hR hr hamp w hchrono hscale hright
      roots shell hroots hvisit
  have hRpos := zero_lt_one.trans hR
  have hratioPos : 0 < ratio := (mul_pos (by norm_num) hRpos).trans_le hratio
  let δ := Real.sqrt (frontier / (512 * ratio))
  have hδ : 0 < δ := Real.sqrt_pos.mpr (div_pos hfrontier (by positivity))
  have hallow : 128 * ratio * δ ^ 2 ≤ frontier / 4 := by
    apply le_of_eq
    dsimp only [δ]
    rw [Real.sq_sqrt (by positivity : 0 ≤ frontier / (512 * ratio))]
    field_simp [hratioPos.ne']
    ring
  refine ⟨ratio, hratio, δ, hδ, fun lower N => ?_⟩
  let D₀ := cellIntegral base (gradientSquared (fun x => u (x, r)))
  let L := max 1 (max lower (4 * D₀ / δ ^ 2 + 1))
  have hL : 1 ≤ L := le_max_left _ _
  have hlower : lower ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hreset : 4 * D₀ < L * δ ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hδ)).mp
    ((lt_add_one _).trans_le ((le_max_right _ _).trans (le_max_right _ _)))
  have hrootLe (k : ℕ) : scale (roots k) ≤ Λ k :=
    le_mul_of_one_le_left (w (roots k)).paid.scalePositive.le (one_le_pow₀ hR.le)
  filter_upwards [hrec N, tendsto_atTop.mp (hscale.comp hroots.tendsto_atTop)
    (2 * ((4 * L) ^ 2 * cellEnergy 0 u₀) / frontier)] with k hk hsize
  have hlow := (div_le_iff₀ hfrontier).mp (hsize.trans (hrootLe k))
  have hΛpos := (w (roots k)).paid.scalePositive.trans_le (hrootLe k)
  obtain ⟨J, hJ, hcard, q, hq, hends, a, ha, hlen, hpayment | hparent⟩ := hk
  · exact ⟨J, hJ, hcard, q, hq, hends, a, ha, hlen, Or.inl hpayment⟩
  · obtain ⟨j, v, hleft, hright, hvL, hvU, hband, hhit⟩ :=
      hu.exists_paid_annular_core_interval_of_velocity_parent hν hmean hr.1 hq.2 hΛpos hfrontier hL hδ
        hallow hlow base hreset hparent
    exact ⟨J, hJ, hcard, q, hq, hends, a, ha, hlen, Or.inr
      ⟨j, v, hleft, hright, hlower.trans hvL, hvU, hband, hhit⟩⟩

end NavierStokes
