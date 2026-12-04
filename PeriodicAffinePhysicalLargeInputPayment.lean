import PeriodicAffineLargeInputPayment
import PeriodicAffineHighSourceWindowBound

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

local instance : IsScalarTower ℝ ℂ PhysicalPeriodicSource := IsScalarTower.restrictScalars ℝ ℂ _

theorem cutoffL2_smul_physicalSource
    {A : Set PeriodicSourceIndex} (hA : MeasurableSet A) (c : ℂ) (u : PhysicalPeriodicSource) :
    cutoffL2 hA (c • u) = c • cutoffL2 hA u := by
  apply Lp.ext
  filter_upwards [ae_cutoffL2_eq hA (c • u), ae_cutoffL2_eq hA u,
    Lp.coeFn_smul c u, Lp.coeFn_smul c (cutoffL2 hA u)] with z hcu hu hsmul hcut
  change (c • u) z = c • u z at hsmul
  change (c • cutoffL2 hA u) z = c • cutoffL2 hA u z at hcut
  rw [hcu, hcut, hu]
  by_cases hz : z ∈ A
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, hsmul]
  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, smul_zero]

set_option maxHeartbeats 6000000 in
/-- Convert a frequency-cutoff slice bound to physical work on the selected
    source interval, keeping the actual normalization factor on both sides. -/
theorem SolvesOn.scaled_cutoff_source_work_or_dissipation
    {T ν r s origin C amp k d : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T)
    (scale : ℝˣ) (hscale : 1 ≤ (scale : ℝ)) (hC : 0 ≤ C) (hamp : 0 ≤ amp) (hk : 1 ≤ k)
    {S : Set PeriodicSourceIndex} (hS : MeasurableSet S)
    {W : Type*} [NormedAddCommGroup W] (w : ℝ → W) (g : ℝ → PhysicalPeriodicSource)
    (hcap : ∀ t ∈ Icc (normalizedTime scale origin r) (normalizedTime scale origin s), ‖w t‖ ≤ amp)
    (hpoint : ∀ t ∈ Icc (normalizedTime scale origin r) (normalizedTime scale origin s),
      (scale : ℝ) ^ 2 * ‖cutoffL2 hS (g t)‖ ^ 2 ≤ C * ‖w t‖ ^ 2) (cell : Space) :
    let F := normalizedFourierSourceAt hu zero_lt_one 0
    let G (t : ℝ) := k • ((((scale : ℝ) : ℂ) ^ 2) • g (normalizedTime scale origin t))
    let large (t : ℝ) := cutoffL2 hS (G t)
    MemLp G 2 (ownershipTimeMeasure r s) →
    k * d ≤ |∫ t in Ioc r s, (⟪G t, F t⟫_ℂ).re| →
    (k * (d / 2) ≤ |∫ t in Ioc r s, (⟪G t - large t, F t⟫_ℂ).re|) ∨
      ν * (d / 2) ≤ ((scale : ℝ) * amp * Real.sqrt C) *
        (dissipationMeasure T ν cell u (Ioc r s)).toReal := by
  intro F G large hG hcharge
  have ha : 0 < (scale : ℝ) := zero_lt_one.trans_le hscale
  have hk' : 0 < k := zero_lt_one.trans_le hk
  let cap := (scale : ℝ) * amp * Real.sqrt C
  have hcap₀ : 0 ≤ cap := by dsimp only [cap]; positivity
  have hbound (x : ℝ) (hx : x ∈ Ioc r s) : ‖large x‖ ≤ k * cap := by
    let t := normalizedTime scale origin x
    have ht : t ∈ Icc (normalizedTime scale origin r) (normalizedTime scale origin s) :=
      ⟨normalizedTime_monotone scale origin hx.1.le, normalizedTime_monotone scale origin hx.2⟩
    have hread : ‖large x‖ = k * ((scale : ℝ) ^ 2 * ‖cutoffL2 hS (g t)‖) := by
      change ‖cutoffL2 hS (k • ((((scale : ℝ) : ℂ) ^ 2) • g t))‖ = _
      simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), cutoffL2_smul_physicalSource, norm_smul, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
      change ‖(k : ℂ)‖ * _ = _
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk']
    have hprojSq : ‖large x‖ ^ 2 ≤ (k * cap) ^ 2 := by
      rw [hread]
      calc
        _ = (k ^ 2 * (scale : ℝ) ^ 2) *
            ((scale : ℝ) ^ 2 * ‖cutoffL2 hS (g t)‖ ^ 2) := by ring
        _ ≤ (k ^ 2 * (scale : ℝ) ^ 2) * (C * ‖w t‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hpoint t ht) (by positivity)
        _ ≤ (k ^ 2 * (scale : ℝ) ^ 2) * (C * amp ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hcap t ht) 2) hC) (by positivity)
        _ = _ := by simp only [cap, mul_pow, Real.sq_sqrt hC]; ring
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hk'.le hcap₀)).mp hprojSq
  rcases hu.cutoff_source_work_or_dissipation hν hr hrs hs G hG cell hS hbound hcharge with hwork | hpay
  · left
    simpa only [mul_div_assoc] using hwork
  · right
    apply (mul_le_mul_iff_right₀ hk').mp
    calc
      k * (ν * (d / 2)) = ν * (k * d / 2) := by ring
      _ ≤ (k * cap) * (dissipationMeasure T ν cell u (Ioc r s)).toReal := hpay
      _ = _ := by dsimp only [cap] <;> ring

theorem SolvesOn.scaled_largeInput_source_work_or_dissipation
    {T ν r s origin A C amp k d : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T)
    (scale : ℝˣ) (hscale : 1 ≤ (scale : ℝ)) (hA : 1 ≤ A) (hC : 0 ≤ C) (hamp : 0 ≤ amp) (hk : 1 ≤ k)
    {W : Type*} [NormedAddCommGroup W] (w : ℝ → W) (g : ℝ → PhysicalPeriodicSource)
    (hcap : ∀ t ∈ Icc (normalizedTime scale origin r) (normalizedTime scale origin s), ‖w t‖ ≤ amp)
    (hpoint : ∀ t ∈ Icc (normalizedTime scale origin r) (normalizedTime scale origin s),
      (scale : ℝ) ^ 2 * ‖cutoffL2 (measurableSet_physicalLargeInputSet (A * (scale : ℝ))) (g t)‖ ^ 2 ≤
        (C / A) * ‖w t‖ ^ 2) (cell : Space) :
    let F := normalizedFourierSourceAt hu zero_lt_one 0
    let G (t : ℝ) := k • ((((scale : ℝ) : ℂ) ^ 2) • g (normalizedTime scale origin t))
    let large (t : ℝ) := cutoffL2 (measurableSet_physicalLargeInputSet (A * (scale : ℝ))) (G t)
    MemLp G 2 (ownershipTimeMeasure r s) →
    k * d ≤ |∫ t in Ioc r s, (⟪G t, F t⟫_ℂ).re| →
    (k * (d / 2) ≤ |∫ t in Ioc r s, (⟪G t - large t, F t⟫_ℂ).re|) ∨
      ν * (d / 2) ≤ ((scale : ℝ) * amp * Real.sqrt (C / A)) *
        (dissipationMeasure T ν cell u (Ioc r s)).toReal :=
  hu.scaled_cutoff_source_work_or_dissipation hν hr hrs hs scale hscale
    (div_nonneg hC (zero_le_one.trans hA)) hamp hk (measurableSet_physicalLargeInputSet (A * (scale : ℝ)))
    w g hcap hpoint cell

#print axioms SolvesOn.scaled_largeInput_source_work_or_dissipation

end NavierStokes
