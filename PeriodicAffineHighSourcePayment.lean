import PeriodicAffineHighBudgetBound
import PeriodicSourceOwnership

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

/-- The physical source pairing is controlled by the two space-time
    L² norms on its ownership interval. -/
theorem SolvesOn.norm_integral_inner_physicalSource_le
    {T ν r s : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hr : 0 ≤ r) (hs : s < T)
    (g : ℝ → PhysicalPeriodicSource) (hg : MemLp g 2 (ownershipTimeMeasure r s)) :
    let F := normalizedFourierSourceAt hu zero_lt_one 0
    let hF := hu.memLp_physicalPeriodicSource hr hs
    ‖∫ q in Ioc r s, ⟪g q, F q⟫_ℂ‖ ≤ ‖hg.toLp g‖ * ‖hF.toLp F‖ := by
  intro F hF
  have heq : (∫ q in Ioc r s, ⟪g q, F q⟫_ℂ) = ⟪hg.toLp g, hF.toLp F⟫_ℂ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp, hF.coeFn_toLp] with q hqg hqF
    rw [hqg, hqF]
  rw [heq]
  exact norm_inner_le_norm _ _

set_option maxHeartbeats 6000000 in
/-- A high-second-input pairing of size `d` at the paper's power cutoff
    forces the displayed lower bound on the physical source L² norm.
    This is a source-norm payment; it does not assume a dissipation bound. -/
theorem SolvesOn.highSecondSource_payment_of_pairing
    {T ν duration origin M E R L C budget d : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (scale : ℝˣ) (ha : 1 ≤ (scale : ℝ)) (hM : 1 ≤ M) (hMscale : M ≤ (scale : ℝ))
    (hE : 1 ≤ E) (hR : 0 ≤ R) (hlarge : 2 * R < (scale : ℝ)) (hC : 2 ≤ C)
    (hduration : 0 ≤ duration) (horigin : 0 ≤ origin)
    (S : Finset WaveVector)
    (hS : ∀ k ∈ S, C * (scale : ℝ) * Real.sqrt (scale : ℝ) ≤ frequencyMagnitude k)
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : ℝ → Space → Space)
    (hframe : ∀ t ∈ Icc 0 duration, ‖(e t).toContinuousLinearMap‖ ≤ E ∧
      ‖(e t).symm.toContinuousLinearMap‖ ≤ E)
    (hdet : ∀ t ∈ Icc 0 duration, LinearMap.det (e t).toLinearEquiv.toLinearMap = 1)
    (geom : MovingAffineTestGeometry duration R L e Ψ)
    (energy : MovingAffineIntegratedEnergy duration E R budget Ψ) {t : ℝ} (ht : t ∈ Icc 0 duration)
    (hT : physicalTime scale origin t < T)
    (hg : MemLp (fun q => (((scale : ℝ) : ℂ) ^ 2) •
      affineMovingResidualPhysicalTest scale origin M S center e Ψ q)
      2 (ownershipTimeMeasure origin (physicalTime scale origin t)))
    (hd : 0 ≤ d)
    (hpair : d ≤ ‖∫ q in Ioc origin (physicalTime scale origin t),
      ⟪(((scale : ℝ) : ℂ) ^ 2) • affineMovingResidualPhysicalTest scale origin M S center e Ψ q,
        normalizedFourierSourceAt hu zero_lt_one 0 q⟫_ℂ‖) :
    let F := normalizedFourierSourceAt hu zero_lt_one 0
    let hF := hu.memLp_physicalPeriodicSource horigin hT
    d ^ 2 * (C * Real.sqrt (scale : ℝ)) ≤ 2 * budget * ‖hF.toLp F‖ ^ 2 := by
  intro F hF
  let g (q : ℝ) := (((scale : ℝ) : ℂ) ^ 2) •
    affineMovingResidualPhysicalTest scale origin M S center e Ψ q
  have hC0 : 0 < C := by linarith
  have ha0 : 0 < (scale : ℝ) := zero_lt_one.trans_le ha
  have hden : 0 < C * Real.sqrt (scale : ℝ) := mul_pos hC0 (Real.sqrt_pos.mpr ha0)
  have htest := norm_sq_affineMovingHighSecondPhysicalTest_le_powerCutoff scale ha hM hMscale hE hR hlarge
    hC hduration S hS center e Ψ hframe hdet geom energy ht hg
  have hpair' : d ≤ ‖hg.toLp g‖ * ‖hF.toLp F‖ :=
    hpair.trans (hu.norm_integral_inner_physicalSource_le horigin hT g hg)
  have hsquared : d ^ 2 ≤ ‖hg.toLp g‖ ^ 2 * ‖hF.toLp F‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ hd hpair' 2
  have hbound : d ^ 2 ≤ (2 / (C * Real.sqrt (scale : ℝ)) * budget) * ‖hF.toLp F‖ ^ 2 :=
    hsquared.trans (mul_le_mul_of_nonneg_right htest (sq_nonneg _))
  have hmul := mul_le_mul_of_nonneg_right hbound hden.le
  have heq : ((2 / (C * Real.sqrt (scale : ℝ)) * budget) * ‖hF.toLp F‖ ^ 2) *
      (C * Real.sqrt (scale : ℝ)) = 2 * budget * ‖hF.toLp F‖ ^ 2 := by
    field_simp [hden.ne']
  exact hmul.trans_eq heq

end NavierStokes
