import PeriodicAffineShellPressureSourceBound
import PeriodicAffineShellPressureKernelMeasurable
import PeriodicAffineHighClampedBundle
import PeriodicAffineIntegratedSourceBound

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
/-- Uniform cutoff-pressure profile energy bounds the actual pressure-shell
    work on a regular window by the physical source on that same window. -/
theorem SolvesOn.exists_affineCutoffShellPressure_window_source_bound
    {T ν origin r s E : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (hE : 0 ≤ E)
    (scale : ℝˣ) (hscale : 1 ≤ (scale : ℝ))
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (corner : ℝ → Space)
    (D : ℝ → C³ ≃L[ℂ] C³) (z : ℝ → Packet) (Ψ : V × ℝ → C³) :
    let a := normalizedTime scale origin r
    let b := normalizedTime scale origin s
    let J := Icc a b
    let B := parabolicFrame (fun _ => scale) F
    let P := affinePressure (physicalTime scale origin) center B p
    let g (x : Space) : Space := fun i => fderiv ℝ (χ ∘ chart.symm) x (basis i)
    let A (t : ℝ) (x : Space) : ℂ := (dotVelocity (complexPacketRealVelocity (Ψ (chart.symm x, t))) (g x) : ℝ)
    let W (t : ℝ) := ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
      ((((scale : ℝ)⁻¹ ^ 2) * P (chart y, t)) • g (chart y))
    let Y := normalizedFourierSourceAt hu zero_lt_one 0
    ContinuousOn (fun t => (F t).toContinuousLinearMap) J → ContinuousOn center J →
    ContinuousOn Ψ (univ ×ˢ J) →
    (∀ t ∈ J, (fun y => Ψ (y, t)) =ᵐ[vol] ((affinePhysicalLeray (D t)).adjoint (z t) : V → C³)) →
    (∀ t ∈ J, LinearMap.det (F t).toLinearEquiv.toLinearMap = 1) →
    (∀ t ∈ J, tsupport (χ ∘ chart.symm) ⊆ affinePosition scale (center t) (F t) ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner t i) (corner t i + 1)}) →
    (∀ t ∈ J, 2 * (∫ x, ‖A t x‖) ^ 2 + (∫ x, ‖A t x‖ ^ 2) ≤ E) →
    ∃ G : ℝ → PhysicalPeriodicSource,
      MemLp G 2 (ownershipTimeMeasure r s) ∧
      (∀ᵐ t ∂ownershipTimeMeasure r s, ‖G t‖ ≤ (scale : ℝ) * Real.sqrt (360 * E)) ∧
      (∫ τ in a..b, W τ) = (∫ t in Ioc r s, ⟪G t, Y t⟫_ℂ).re ∧
      |∫ τ in a..b, W τ| ≤ ((scale : ℝ) * Real.sqrt (360 * E)) * (∫ t in Ioc r s, ‖Y t‖) := by
  classical
  intro a b J B P g A W Y hF hc₀ hΨ hrep hdet hcell henergy
  let l : ℝ := scale
  let N := Real.sqrt (360 * E)
  let μ := ownershipTimeMeasure r s
  have hl : 0 < l := zero_lt_one.trans_le hscale
  have hab : a ≤ b := normalizedTime_monotone scale origin hrs
  have htime : Continuous (normalizedTime scale origin) := by unfold normalizedTime; fun_prop
  let τ (q : ℝ) := affineTimeClamp a b (normalizedTime scale origin q)
  have hτc : Continuous τ := (continuous_affineTimeClamp a b).comp htime
  have hτ (q : ℝ) : τ q ∈ J := affineTimeClamp_mem hab _
  let e (q : ℝ) := F (τ q)
  let c (q : ℝ) := center (τ q)
  let Q (q : ℝ × Space) := A q.1 q.2
  have he : Continuous (fun q => (e q).toContinuousLinearMap) := by
    apply continuousOn_univ.mp
    exact hF.comp hτc.continuousOn (fun q _ => hτ q)
  have hcenter : Continuous c := by
    apply continuousOn_univ.mp
    exact hc₀.comp hτc.continuousOn (fun q _ => hτ q)
  have hgc : Continuous g := continuous_pi fun i =>
    ((hχ.comp chart.symm.contDiff).continuous_fderiv (by simp)).clm_apply continuous_const
  let Q' (q : ℝ × Space) := Q (τ q.1, q.2)
  have hQ' : Continuous Q' := by
    have hmap : Continuous (fun q : ℝ × Space => (chart.symm q.2, τ q.1)) :=
      (chart.symm.continuous.comp continuous_snd).prodMk (hτc.comp continuous_fst)
    have hψ : Continuous (fun q : ℝ × Space => Ψ (chart.symm q.2, τ q.1)) := by
      apply continuousOn_univ.mp
      exact hΨ.comp hmap.continuousOn (fun q _ => ⟨mem_univ _, hτ q.1⟩)
    exact Complex.continuous_ofReal.comp (continuous_dotVelocity
      (complexPacketRealVelocity.continuous.comp hψ) (hgc.comp continuous_snd))
  let H (q : ℝ) := affineShellPressureKernel l (e q) (c q) (fun x => Q' (q, x))
  have hdata (q : ℝ) : ∃ hk : Summable (periodicSourceKernelWeight (H q)),
      W (τ q) = (⟪periodicSourceTest zero_lt_one (H q) hk, Y (physicalTime scale origin (τ q))⟫_ℂ).re ∧
      ‖periodicSourceTest zero_lt_one (H q) hk‖ ^ 2 ≤ 360 * l⁻¹ ^ 2 * E := by
    have ht := hτ q
    have htreg := physicalTime_mem_Ico hl.ne' hr hs ht
    have hψ : Continuous (fun y : V => Ψ (y, τ q)) := by
      apply continuousOn_univ.mp
      exact hΨ.comp (continuous_id.prodMk continuous_const).continuousOn (fun y _ => ⟨mem_univ _, ht⟩)
    have hmean' := (hu.velocityFourierCoeff_zero_eq_initial hν htreg).trans hmean
    obtain ⟨hk, hw, hn⟩ := hu.exists_affineCutoffShellPressure_normalizedSource_bound hν scale hscale
      F center htreg (hdet _ ht) χ hχ hc (corner (τ q)) (hcell _ ht) (D (τ q)) (z (τ q))
      (fun y => Ψ (y, τ q)) hψ (hrep _ ht) hmean'
    exact ⟨hk, hw, hn.trans (mul_le_mul_of_nonneg_left (henergy _ ht) (by positivity))⟩
  choose hk hw hnorm using hdata
  let G₀ (q : ℝ) : PhysicalPeriodicSource := periodicSourceTest zero_lt_one (H q) (hk q)
  let G (q : ℝ) : PhysicalPeriodicSource := ((l ^ 2 : ℝ) : ℂ) • G₀ q
  have hg₀ : AEStronglyMeasurable G₀ μ :=
    aestronglyMeasurable_affineShellPressureTest l e he c hcenter Q' hQ'.measurable hk
  have hgcap (q : ℝ) : ‖G q‖ ≤ l * N := by
    have hn : ‖G₀ q‖ ≤ l⁻¹ * N := by
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr hl.le) (Real.sqrt_nonneg _))).mp
      change ‖G₀ q‖ ^ 2 ≤ (l⁻¹ * Real.sqrt (360 * E)) ^ 2
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) hE)]
      exact (hnorm q).trans_eq (by ring)
    change ‖((l ^ 2 : ℝ) : ℂ) • G₀ q‖ ≤ _
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left hn (sq_nonneg _)).trans_eq (by field_simp [hl.ne'])
  letI : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr ((measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne
  have hgmeas : AEStronglyMeasurable G μ := by
    simpa only [G, Pi.smul_apply] using (hg₀.const_smul (((l ^ 2 : ℝ) : ℂ)))
  have hg : MemLp G 2 μ := MemLp.of_bound hgmeas (l * N) (Eventually.of_forall hgcap)
  have hy : MemLp Y 2 μ := hu.memLp_physicalPeriodicSource hr hs
  have hpair : Integrable (fun t => ⟪G t, Y t⟫_ℂ) μ := by
    refine (L2.integrable_inner (𝕜 := ℂ) (hg.toLp G) (hy.toLp Y)).congr ?_
    filter_upwards [hg.coeFn_toLp, hy.coeFn_toLp] with q hq hq'
    rw [hq, hq']
  have hpoint (q : ℝ) (hq : q ∈ Ioc r s) : (⟪G q, Y q⟫_ℂ).re = l ^ 2 * W (normalizedTime scale origin q) := by
    have hclip : τ q = normalizedTime scale origin q := affineTimeClamp_eq
      ⟨normalizedTime_monotone scale origin hq.1.le, normalizedTime_monotone scale origin hq.2⟩
    have hclock : physicalTime scale origin (τ q) = q := by
      rw [hclip, physicalTime_normalizedTime hl.ne']
    have hw' := hw q
    change W (τ q) = (⟪G₀ q, Y (physicalTime scale origin (τ q))⟫_ℂ).re at hw'
    rw [hclock, hclip] at hw'
    change (⟪((l ^ 2 : ℝ) : ℂ) • G₀ q, Y q⟫_ℂ).re = _
    rw [inner_smul_left, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, hw']
  have hwork : (∫ τ in a..b, W τ) = (∫ t in Ioc r s, ⟪G t, Y t⟫_ℂ).re := by
    rw [intervalIntegral.integral_of_le hab]
    refine (integral_normalizedTime_pullback_real hl hrs W).symm.trans ?_
    have hreal : (∫ t, (⟪G t, Y t⟫_ℂ).re ∂μ) = (∫ t, ⟪G t, Y t⟫_ℂ ∂μ).re := integral_re hpair
    calc
      _ = ∫ t, (⟪G t, Y t⟫_ℂ).re ∂μ := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
        exact (hpoint q hq).symm
      _ = _ := hreal
  refine ⟨G, hg, Eventually.of_forall hgcap, hwork, ?_⟩
  have hy₁ : Integrable (fun t => ‖Y t‖) μ := hy.norm.integrable (by norm_num)
  calc
    _ ≤ ‖∫ t in Ioc r s, ⟪G t, Y t⟫_ℂ‖ := by rw [hwork]; exact Complex.abs_re_le_norm _
    _ ≤ ∫ t in Ioc r s, ‖⟪G t, Y t⟫_ℂ‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioc r s, (l * N) * ‖Y t‖ := by
      apply integral_mono_ae hpair.norm (hy₁.const_mul _)
      exact Eventually.of_forall fun q => (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hgcap q) (norm_nonneg _))
    _ = _ := integral_const_mul _ _

end NavierStokes
