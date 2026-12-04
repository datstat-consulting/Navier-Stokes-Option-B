import PeriodicAffineFilteredShellPressure
import PeriodicPhysicalSourceDissipation
import PeriodicAffineIntegratedSourceBound

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4500000 in
/-- The actual annular pressure-shell work is paid by dissipation on its
    own physical time window. -/
theorem SolvesOn.affineCutoffAnnularPressure_window_le_dissipation
    {T ν origin r s E : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (hE : 0 ≤ E)
    (O : Finset WaveVector) (scale : ℝˣ) (hscale : 1 ≤ (scale : ℝ))
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (corner : ℝ → Space)
    (Ψ : V × ℝ → C³) (base : Space) :
    let a := normalizedTime scale origin r
    let b := normalizedTime scale origin s
    let J := Icc a b
    let clock := physicalTime scale origin
    let B := parabolicFrame (fun _ => scale) F
    let pO : Pressure := fun z => periodicTerminalAnnularPressure O (velocityFourierCoeff (fun x => u (x, z.2))) z.1
    let P := affinePressure clock center B pO
    let g (x : Space) : Space := fun i => fderiv ℝ (χ ∘ chart.symm) x (basis i)
    let profile (t : ℝ) (x : Space) : ℂ := (dotVelocity (complexPacketRealVelocity (Ψ (chart.symm x, t))) (g x) : ℝ)
    let W (t : ℝ) := ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
      ((((scale : ℝ)⁻¹ ^ 2) * P (chart y, t)) • g (chart y))
    ContinuousOn (fun t => (F t).toContinuousLinearMap) J → ContinuousOn center J →
    ContinuousOn Ψ (univ ×ˢ J) →
    (∀ t ∈ J, LinearMap.det (F t).toLinearEquiv.toLinearMap = 1) →
    (∀ t ∈ J, tsupport (χ ∘ chart.symm) ⊆ affinePosition scale (center t) (F t) ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner t i) (corner t i + 1)}) →
    (∀ t ∈ J, 2 * (∫ x, ‖profile t x‖) ^ 2 + (∫ x, ‖profile t x‖ ^ 2) ≤ E) →
    ContinuousOn W J ∧
      ν * |∫ t in a..b, W t| ≤ ((scale : ℝ) * Real.sqrt (360 * E)) *
        (dissipationMeasure T ν base u (Ioc r s)).toReal := by
  intro a b J clock B pO P g profile W hF hcenter hΨ hdet hcell henergy
  let l : ℝ := scale
  let N := Real.sqrt (360 * E)
  let Y := normalizedFourierSourceAt hu zero_lt_one 0
  let μ := ownershipTimeMeasure r s
  have hl : 0 < l := zero_lt_one.trans_le hscale
  have hab : a ≤ b := normalizedTime_monotone scale origin hrs
  have hclock : MapsTo clock J (Icc 0 s) := fun t ht =>
    ⟨(physicalTime_mem_Ico hl.ne' hr hs ht).1,
      (physicalTime_monotone scale origin ht.2).trans_eq (physicalTime_normalizedTime hl.ne' origin s)⟩
  have hclockc : Continuous clock := continuous_iff_continuousAt.mpr fun t =>
    (physicalTime_hasDerivAt scale origin t).continuousAt
  let S := J ×ˢ (univ : Set V)
  let X (q : ℝ × V) := B q.1 (chart q.2) + center q.1
  have hfst : MapsTo (Prod.fst : ℝ × V → ℝ) S J := fun _ h => h.1
  have hB : ContinuousOn (fun t => (B t).toContinuousLinearMap) J := by
    simpa only [B, parabolicFrame_toCLM] using hF.const_smul (l⁻¹)
  have hX : ContinuousOn X S :=
    ((hB.comp continuous_fst.continuousOn hfst).clm_apply
      (chart.continuous.comp continuous_snd).continuousOn).add (hcenter.comp continuous_fst.continuousOn hfst)
  have hP : ContinuousOn (fun q : ℝ × V => P (chart q.2, q.1)) S := by
    have hCoeff (k : WaveVector) : ContinuousOn (fun τ => fourierPressure (velocityFourierCoeff (fun x => u (x, τ))) k)
        (Icc 0 s) := continuousOn_fourierPressure
      (uniformFourierDecayOn_of_smooth_periodic_prefix hu.velocitySmooth hu.velocityPeriodic hs)
      (hu.continuousOn_velocityFourierCoeff hs) k
    change ContinuousOn (fun q : ℝ × V => (∑ k ∈ O,
      fourierPressure (velocityFourierCoeff (fun x => u (x, clock q.1))) k * modeCharacter k (X q)).re) S
    apply Complex.continuous_re.comp_continuousOn
    exact continuousOn_finset_sum _ fun k _ =>
      ((hCoeff k).comp (hclockc.comp continuous_fst).continuousOn (hclock.comp hfst)).mul
        ((smooth_modeCharacter k).continuous.comp_continuousOn hX)
  have hg : Continuous g := continuous_pi fun i =>
    ((hχ.comp chart.symm.contDiff).continuous_fderiv (by simp)).clm_apply continuous_const
  have hW : ContinuousOn W J := by
    let work (t : ℝ) (y : V) := dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
      ((l⁻¹ ^ 2 * P (chart y, t)) • g (chart y))
    have hR : ContinuousOn (fun q : ℝ × V => complexPacketRealVelocity (Ψ (q.2, q.1))) S :=
      complexPacketRealVelocity.continuous.comp_continuousOn
        (hΨ.comp continuous_swap.continuousOn (fun _ h => ⟨mem_univ _, h.1⟩))
    have hG := (hP.const_mul (l⁻¹ ^ 2)).smul ((hg.comp (chart.continuous.comp continuous_snd)).continuousOn (s := S))
    have hpair : ContinuousOn (Function.uncurry work) (J ×ˢ (univ : Set V)) :=
      (continuous_dotVelocity continuous_fst continuous_snd).comp_continuousOn (hR.prodMk hG)
    change ContinuousOn (fun t => ∫ y, work t y) J
    apply continuousOn_integral_of_compact_support hc hpair
    intro t y _ hy
    have hsup : tsupport (χ ∘ chart.symm) ⊆ chart.symm ⁻¹' tsupport χ :=
      closure_minimal (fun _ hx => subset_closure hx) ((isClosed_tsupport _).preimage chart.symm.continuous)
    have hy' : chart y ∉ tsupport (χ ∘ chart.symm) := fun hm => hy (by simpa only [mem_preimage, chart.symm_apply_apply] using hsup hm)
    have hzero : fderiv ℝ (χ ∘ chart.symm) (chart y) = 0 := fderiv_of_notMem_tsupport ℝ hy'
    simp [work, g, hzero, dotVelocity]
  have hpoint (t : ℝ) (ht : t ∈ J) : |W t| ≤ l⁻¹ * N * ‖Y (clock t)‖ := by
    have hreg : clock t ∈ Ico 0 T := physicalTime_mem_Ico hl.ne' hr hs ht
    have hΨc : Continuous (fun y => Ψ (y, t)) := by
      apply continuousOn_univ.mp
      exact hΨ.comp (continuous_id.prodMk continuous_const).continuousOn (fun y _ => ⟨mem_univ _, ht⟩)
    obtain ⟨hk, hw, hG⟩ := hu.exists_affineCutoffAnnularPressure_normalizedSource_bound O scale hscale
      F center hreg (hdet t ht) χ hχ hc (corner t) (hcell t ht) hΨc
      ((hu.velocityFourierCoeff_zero_eq_initial hν hreg).trans hmean)
    let H := affineShellPressureKernel l (F t) (center t) (profile t)
    let G := physicalSourceOutputRealMultiplier (periodicPressureSectionGate O) (periodicPressureSectionGate_mem_Icc O)
      (periodicSourceTest zero_lt_one H hk)
    have hnorm : ‖G‖ ≤ l⁻¹ * N := by
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr hl.le) (Real.sqrt_nonneg _))).mp
      change ‖G‖ ^ 2 ≤ (l⁻¹ * Real.sqrt (360 * E)) ^ 2
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) hE)]
      exact (hG.trans (mul_le_mul_of_nonneg_left (henergy t ht) (by positivity))).trans_eq (by ring)
    change W t = (⟪G, Y (clock t)⟫_ℂ).re at hw
    rw [hw]
    exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)))
  let f (q : ℝ) := l ^ 2 * W (normalizedTime scale origin q)
  have hmap : MapsTo (normalizedTime scale origin) (Icc r s) J := fun _ hq =>
    ⟨normalizedTime_monotone scale origin hq.1, normalizedTime_monotone scale origin hq.2⟩
  have hf : ContinuousOn f (Icc r s) :=
    (hW.comp (show Continuous (normalizedTime scale origin) by unfold normalizedTime; fun_prop).continuousOn hmap).const_mul _
  have hfInt : Integrable f μ := ((hf.intervalIntegrable_of_Icc hrs).1)
  letI : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr ((measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne
  have hY := ((hu.memLp_physicalPeriodicSource hr hs).norm.integrable (by norm_num)).const_mul (l * N)
  have hWint : (∫ t in a..b, W t) = ∫ q, f q ∂μ := by
    rw [intervalIntegral.integral_of_le hab]
    exact (integral_normalizedTime_pullback_real hl hrs W).symm
  have hbound : |∫ t in a..b, W t| ≤ (l * N) * ∫ q in Ioc r s, ‖Y q‖ := by
    rw [hWint]
    calc
      _ ≤ ∫ q, |f q| ∂μ := by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ) f
      _ ≤ ∫ q, (l * N) * ‖Y q‖ ∂μ := by
        apply integral_mono_ae hfInt.abs hY
        filter_upwards [ae_restrict_mem (show MeasurableSet (Ioc r s) from measurableSet_Ioc)] with q hq
        have hp := hpoint (normalizedTime scale origin q) (hmap (Ioc_subset_Icc_self hq))
        change |l ^ 2 * W (normalizedTime scale origin q)| ≤ (l * N) * ‖Y q‖
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        dsimp only [clock] at hp
        rw [physicalTime_normalizedTime hl.ne'] at hp
        exact (mul_le_mul_of_nonneg_left hp (sq_nonneg _)).trans_eq (by field_simp [hl.ne'])
      _ = _ := integral_const_mul _ _
  rw [hu.integral_norm_physicalPeriodicSource_eq_dissipation hν hr hrs hs base] at hbound
  exact ⟨hW, (mul_le_mul_of_nonneg_left hbound hν.le).trans_eq
    (by field_simp [hν.ne']; dsimp only [l, N]; ring)⟩

end NavierStokes
