import PeriodicAffineLargeInputCutoff
import PeriodicPhysicalSourceDissipation

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

set_option maxHeartbeats 6500000 in
/-- A charged physical source either retains half of its work after a
    coordinate cutoff or pays the other half in dissipation on the same interval. -/
theorem SolvesOn.cutoff_source_work_or_dissipation
    {T ν r s cap d : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T)
    (G : ℝ → PhysicalPeriodicSource) (hG : MemLp G 2 (ownershipTimeMeasure r s))
    (cell : Space) {S : Set PeriodicSourceIndex} (hS : MeasurableSet S) :
    let F := normalizedFourierSourceAt hu zero_lt_one 0
    let large (t : ℝ) := cutoffL2 hS (G t)
    (∀ t ∈ Ioc r s, ‖large t‖ ≤ cap) →
    d ≤ |∫ t in Ioc r s, (⟪G t, F t⟫_ℂ).re| →
    d / 2 ≤ |∫ t in Ioc r s, (⟪G t - large t, F t⟫_ℂ).re| ∨
      ν * (d / 2) ≤ cap * (dissipationMeasure T ν cell u (Ioc r s)).toReal := by
  intro F large hlarge hcharge
  let μ := ownershipTimeMeasure r s
  have hF : MemLp F 2 μ := hu.memLp_physicalPeriodicSource hr hs
  have hLargeMeas : AEStronglyMeasurable large μ :=
    (continuous_cutoffL2 hS).comp_aestronglyMeasurable hG.aestronglyMeasurable
  have hLargeLp : MemLp large 2 μ :=
    hG.norm.mono' hLargeMeas (Eventually.of_forall fun t => norm_cutoffL2_le hS (G t))
  have hSmallLp : MemLp (fun t => G t - large t) 2 μ := hG.sub hLargeLp
  have hpair (V : ℝ → PhysicalPeriodicSource) (hV : MemLp V 2 μ) :
      Integrable (fun t => ⟪V t, F t⟫_ℂ) μ := by
    refine (L2.integrable_inner (𝕜 := ℂ) (hV.toLp V) (hF.toLp F)).congr ?_
    filter_upwards [hV.coeFn_toLp, hF.coeFn_toLp] with t hVt hFt
    rw [hVt, hFt]
  have hL := hpair large hLargeLp
  have hSml := hpair (fun t => G t - large t) hSmallLp
  have hEq : (fun t => (⟪G t, F t⟫_ℂ).re) =
      fun t => (⟪G t - large t, F t⟫_ℂ).re + (⟪large t, F t⟫_ℂ).re := by
    funext t
    rw [inner_sub_left, Complex.sub_re, sub_add_cancel]
  have hsplit :
      (∫ t in Ioc r s, (⟪G t, F t⟫_ℂ).re) =
        (∫ t in Ioc r s, (⟪G t - large t, F t⟫_ℂ).re) + ∫ t in Ioc r s, (⟪large t, F t⟫_ℂ).re := by
    rw [hEq]
    exact integral_add hSml.re hL.re
  have habs :
      |∫ t in Ioc r s, (⟪large t, F t⟫_ℂ).re| ≤ cap * ∫ t in Ioc r s, ‖F t‖ := by
    calc
      _ ≤ ∫ t in Ioc r s, |(⟪large t, F t⟫_ℂ).re| := abs_integral_le_integral_abs
      _ ≤ ∫ t in Ioc r s, cap * ‖F t‖ := by
        have hFnorm : Integrable (fun t => ‖F t‖) μ := (hF.integrable (by norm_num)).norm
        apply integral_mono_ae hL.re.abs (hFnorm.const_mul cap)
        filter_upwards [ae_restrict_mem (show MeasurableSet (Ioc r s) from measurableSet_Ioc)] with t ht
        exact ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)).trans
          (mul_le_mul_of_nonneg_right (hlarge t ht) (norm_nonneg _))
      _ = _ := integral_const_mul _ _
  by_cases hh : d / 2 ≤ |∫ t in Ioc r s, (⟪G t - large t, F t⟫_ℂ).re|
  · exact Or.inl hh
  · right
    have hsum := (hsplit ▸ hcharge).trans (abs_add_le _ _)
    have hhalf : d / 2 ≤ |∫ t in Ioc r s, (⟪large t, F t⟫_ℂ).re| := by linarith only [hsum, lt_of_not_ge hh]
    have hpay := hhalf.trans habs
    rw [hu.integral_norm_physicalPeriodicSource_eq_dissipation hν hr hrs hs cell] at hpay
    exact (mul_le_mul_of_nonneg_left hpay hν.le).trans_eq (by field_simp)

theorem SolvesOn.largeInput_source_work_or_dissipation
    {T ν r s R cap d : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T)
    (G : ℝ → PhysicalPeriodicSource) (hG : MemLp G 2 (ownershipTimeMeasure r s))
    (cell : Space) :
    let F := normalizedFourierSourceAt hu zero_lt_one 0
    let large (t : ℝ) := cutoffL2 (measurableSet_physicalLargeInputSet R) (G t)
    (∀ t ∈ Ioc r s, ‖large t‖ ≤ cap) →
    d ≤ |∫ t in Ioc r s, (⟪G t, F t⟫_ℂ).re| →
    d / 2 ≤ |∫ t in Ioc r s, (⟪G t - large t, F t⟫_ℂ).re| ∨
      ν * (d / 2) ≤ cap * (dissipationMeasure T ν cell u (Ioc r s)).toReal :=
  hu.cutoff_source_work_or_dissipation hν hr hrs hs G hG cell (measurableSet_physicalLargeInputSet R)

#print axioms SolvesOn.largeInput_source_work_or_dissipation

end NavierStokes
