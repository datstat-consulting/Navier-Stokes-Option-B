import PeriodicAffineOwnedTracePairing
import PeriodicAffineIntegratedSourceBound
import OwnershipResidualInputPower

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

set_option maxHeartbeats 12000000 in
/-- A charged affine Fourier trace pays physical dissipation on its own
    interval when its moving test has a uniform pointwise energy bound. -/
theorem SolvesOn.affineOwnedFourierTrace_root_dissipation
    {T ν duration origin M E R L K d : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (scale : ℝˣ) (ha : 1 ≤ (scale : ℝ))
    (hM : 1 ≤ M) (hMscale : M ≤ (scale : ℝ)) (hE : 1 ≤ E) (hR : 0 ≤ R)
    (hlarge : 2 * R < (scale : ℝ)) (hduration : 0 ≤ duration) (hK : 0 ≤ K)
    (S : Finset WaveVector) (hS : (0 : WaveVector) ∉ S)
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : ℝ → Space → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc 0 duration) (Ico 0 T))
    (hc : ContinuousOn center (Icc 0 duration))
    (he : ContinuousOn (fun q => (e q).toContinuousLinearMap) (Icc 0 duration))
    (hframe : ∀ t ∈ Icc 0 duration, ‖(e t).toContinuousLinearMap‖ ≤ E ∧
      ‖(e t).symm.toContinuousLinearMap‖ ≤ E)
    (hdet : ∀ t ∈ Icc 0 duration, LinearMap.det (e t).toLinearEquiv.toLinearMap = 1)
    (geom : MovingAffineTestGeometry duration R L e Ψ)
    (henergy : ∀ t ∈ Icc 0 duration, affineResidualTestEnergy E R (Ψ t) ≤ K ^ 2)
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ Icc 0 duration) (ht₁ : t₁ ∈ Icc 0 duration) (htt : t₀ < t₁)
    (htrace : d ≤ |∫ τ in t₀..t₁, parabolicAffineMovingLowFourierTrace S scale origin M u center e Ψ τ|) :
    ν * d ≤ (scale : ℝ) * K *
      (dissipationMeasure T ν 0 u (Ioc (physicalTime scale origin t₀) (physicalTime scale origin t₁))).toReal := by
  let a : ℝ := scale
  let start := physicalTime scale origin t₀
  let finish := physicalTime scale origin t₁
  let μ := ownershipTimeMeasure start finish
  let g (q : ℝ) := (((scale : ℝ) : ℂ) ^ 2) • affineMovingResidualPhysicalTest scale origin M S center e Ψ q
  let F := normalizedFourierSourceAt hu zero_lt_one 0
  let D (q : ℝ) := cellIntegral 0 (gradientSquared (fun x => u (x, q)))
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hr : 0 ≤ start := (hclock ht₀).1
  have hfinish : finish < T := (hclock ht₁).2
  have hrs : start < finish := by
    dsimp only [start, finish, physicalTime]
    linarith only [mul_lt_mul_of_pos_left htt (sq_pos_of_pos (inv_pos.mpr ha0))]
  have hnorm (t : ℝ) : normalizedTime scale origin (physicalTime scale origin t) = t := by
    dsimp only [normalizedTime, physicalTime]
    field_simp [scale.ne_zero]
    <;> ring
  have hmap : MapsTo (normalizedTime scale origin) (Icc start finish) (Icc 0 duration) := by
    intro q hq
    exact ⟨ht₀.1.trans ((hnorm t₀).symm.trans_le (normalizedTime_monotone scale origin hq.1)),
      ((normalizedTime_monotone scale origin hq.2).trans_eq (hnorm t₁)).trans ht₁.2⟩
  obtain ⟨Ksupport, hKsupport, hsmooth, hsupp, _, _⟩ := geom.support
  obtain ⟨hg, hpair⟩ := hu.affineMovingFourierTrace_owned_physicalPairing hν.le hM hduration scale ha0 S hS
    center e Ψ hclock hc he geom ht₀ ht₁ htt htrace
  have hF : MemLp F 2 μ := hu.memLp_physicalPeriodicSource hr hfinish
  have hint : Integrable (fun q => ⟪g q, F q⟫_ℂ) μ := by
    refine (L2.integrable_inner (𝕜 := ℂ) (hg.toLp g) (hF.toLp F)).congr ?_
    filter_upwards [hg.coeFn_toLp, hF.coeFn_toLp] with q hqg hqf
    rw [hqg, hqf]
  have hD : Integrable D μ := by
    exact (hu.integrableOn_slice_gradientSquared hfinish 0).mono_set
      (fun q hq => ⟨hr.trans hq.1.le, hq.2⟩)
  have hpoint (q : ℝ) (hq : q ∈ Ioc start finish) : ‖g q‖ ≤ a * K := by
    let τ := normalizedTime scale origin q
    have hτ : τ ∈ Icc 0 duration := hmap (Ioc_subset_Icc_self hq)
    have hΨc : HasCompactSupport (Ψ τ) := hKsupport.of_isClosed_subset (isClosed_tsupport _) (hsupp τ hτ)
    have hs := norm_sq_finiteAffineResidualSource_le_core_energy_decay hM ha hMscale hE hR hlarge S hS
      (e τ) (hdet τ hτ) (hframe τ hτ).1 (hframe τ hτ).2 (center τ) (hsmooth τ hτ) hΨc (geom.core τ hτ)
    change ‖affineMovingResidualPhysicalTest scale origin M S center e Ψ q‖ ^ 2 ≤
      a⁻¹ ^ 2 * affineResidualTestEnergy E R (Ψ τ) at hs
    have hs' := hs.trans (mul_le_mul_of_nonneg_left (henergy τ hτ) (sq_nonneg a⁻¹))
    have hnormg : ‖g q‖ ^ 2 = a ^ 4 * ‖affineMovingResidualPhysicalTest scale origin M S center e Ψ q‖ ^ 2 := by
      dsimp only [g, a]
      rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha0.le]
      ring
    have hsq : ‖g q‖ ^ 2 ≤ (a * K) ^ 2 := by
      rw [hnormg]
      calc
        _ ≤ a ^ 4 * (a⁻¹ ^ 2 * K ^ 2) := mul_le_mul_of_nonneg_left hs' (by positivity)
        _ = _ := by field_simp [ha0.ne'] <;> ring
    nlinarith [norm_nonneg (g q), mul_nonneg ha0.le hK]
  have hFpoint (q : ℝ) (hq : q ∈ Ioc start finish) : ‖F q‖ = D q := by
    have hreg : physicalTime 1 0 q ∈ Ico 0 T := by
      simpa [physicalTime] using (show q ∈ Ico 0 T from ⟨hr.trans hq.1.le, hq.2.trans_lt hfinish⟩)
    dsimp only [F, D, normalizedFourierSourceAt]
    rw [dif_pos hreg, norm_normalizedFourierSource _ _ zero_lt_one 0]
    simp [physicalTime]
  have hwork : d ≤ (a * K) * ∫ q in Ioc start finish, D q := by
    calc
      _ ≤ ‖∫ q in Ioc start finish, ⟪g q, F q⟫_ℂ‖ := hpair
      _ ≤ ∫ q in Ioc start finish, ‖⟪g q, F q⟫_ℂ‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ q in Ioc start finish, (a * K) * D q := by
        apply integral_mono_ae hint.norm (hD.const_mul (a * K))
        filter_upwards [ae_restrict_mem (show MeasurableSet (Ioc start finish) from measurableSet_Ioc)] with q hq
        calc
          _ ≤ ‖g q‖ * ‖F q‖ := norm_inner_le_norm _ _
          _ ≤ (a * K) * D q := by rw [← hFpoint q hq]; exact mul_le_mul_of_nonneg_right (hpoint q hq) (norm_nonneg _)
      _ = _ := integral_const_mul _ _
  have hpaid := mul_le_mul_of_nonneg_left hwork hν.le
  have hid := hu.viscosity_mul_integral_slice_gradientSquared hν.le hr hrs.le hfinish 0
  change ν * (∫ q in Ioc start finish, D q) = _ at hid
  calc
    ν * d ≤ ν * (a * K * ∫ q in Ioc start finish, D q) := hpaid
    _ = (a * K) * (ν * ∫ q in Ioc start finish, D q) := by ring
    _ = _ := by rw [hid]

end NavierStokes
