import PeriodicAffineCollarErrorAllocation
import EnergyBudget
import PeriodicRecordedAffineTerminalCellPairing

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace NavierStokes

/-- Every period cell measures the same dissipation on a regular owned
    interval, including a cell chosen from the affine receiver geometry. -/
theorem SolvesOn.dissipationMeasure_Ioc_eq_origin
    {T ν a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T) (cell : Space) :
    (dissipationMeasure T ν cell u (Ioc a b)).toReal =
      (dissipationMeasure T ν 0 u (Ioc a b)).toReal := by
  rw [dissipationMeasure_Ioc hu.velocitySmooth hν ha hab hb cell,
    dissipationMeasure_Ioc hu.velocitySmooth hν ha hab hb 0]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hab] at ht
  have ht' : t ∈ Ico 0 T := ⟨ha.trans ht.1, ht.2.trans_lt hb⟩
  let w (x : Space) := u (x, t)
  have hSmooth : ContDiff ℝ ∞ w := smooth_space_slice hu.velocitySmooth ht'
  have hPer : PeriodicField w := (hu.smoothPeriodicSolenoidal_slice ht').2.1
  have hCont : Continuous (gradientSquared w) :=
    continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
      (smooth_coordinateDerivative (smooth_velocity_component hSmooth i) j).continuous.pow 2
  have hGrad (x : Space) (k : Fin 3) : gradientSquared w (x + basis k) = gradientSquared w x := by
    unfold gradientSquared
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [periodic_coordinateDerivative ((smooth_velocity_component hSmooth i).differentiable (by simp))
      (fun y l => congrFun (hPer y l) i) j x k]
  rw [dissipationDensity_slice (hu.velocitySmooth.differentiableOn (by simp)) ht' cell,
    dissipationDensity_slice (hu.velocitySmooth.differentiableOn (by simp)) ht' 0,
    cellIntegral_periodic_real_eq_origin hCont hGrad cell]

/-- The measured dissipation on any owned prefix is controlled by the
    same fixed block and the same upper bound for its root scales. -/
theorem SolvesOn.normalized_owned_dissipation_le_block
    {T ν scale upperScale r s a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (cell : Space)
    (hUpper : 0 ≤ upperScale) (hScale : scale ≤ upperScale) (ha : r ≤ a) (hb : b ≤ s) :
    scale * (dissipationMeasure T ν cell u (Ioc a b)).toReal ≤
      upperScale * (dissipationMeasure T ν cell u (Ioc r s)).toReal := by
  let μ := dissipationMeasure T ν cell u
  letI : IsFiniteMeasure μ := dissipationMeasure_finite hu hν cell
  have hMono : (μ (Ioc a b)).toReal ≤ (μ (Ioc r s)).toReal :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Ioc_subset_Ioc ha hb))
  exact mul_le_mul hScale hMono ENNReal.toReal_nonneg hUpper

/-- After fixing a physical block and a bound for its root scales, one
    collar choice works on every owned subinterval of that block. -/
theorem SolvesOn.exists_periodicAffineCollar_error_on_regularBlock
    {T ν B C c D amp δ duration upperScale r s : ℝ} {u₀ : Space → Space}
    {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    {m : ℕ} (hm : 0 < m) (hν : 0 < ν) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hc : 0 < c) (hD : 0 ≤ D) (hAmp : 0 ≤ amp) (hδ : 0 < δ) (hDuration : 0 < duration)
    (hUpper : 0 ≤ upperScale) (cell : Space) :
    ∃ ε > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∃ Lphase ≥ (0 : ℝ), ∃ Lanchor > (0 : ℝ),
      ((1 + Lphase) ^ m)⁻¹ ≤ ε ∧ Real.sqrt (B * D ^ 3) / (c * Lanchor) ^ m ≤ ε ∧
      ∀ {scale a b width : ℝ}, 0 < scale → scale ≤ upperScale →
        r ≤ a → b ≤ s → width ≤ duration →
        δ / 4 + (ε₀ * width + ((ε * (C * amp) * scale) / ν) *
          (dissipationMeasure T ν cell u (Ioc a b)).toReal) ≤ δ / 2 := by
  let μ := dissipationMeasure T ν cell u
  let budget := upperScale * (μ (Ioc r s)).toReal
  have hBudget : 0 ≤ budget := mul_nonneg hUpper ENNReal.toReal_nonneg
  obtain ⟨ε, hε, ε₀, hε₀, Lphase, hLphase, Lanchor, hLanchor, hPhase, hAnchor, hDebit⟩ :=
    exists_periodicAffineCollar_error_allocation hm hB hC hc hD hAmp hν hδ hDuration hBudget
  refine ⟨ε, hε, ε₀, hε₀, Lphase, hLphase, Lanchor, hLanchor, hPhase, hAnchor, ?_⟩
  intro scale a b width hScale hScaleUpper ha hb hWidth
  have hPay : scale * (μ (Ioc a b)).toReal ≤ budget :=
    hu.normalized_owned_dissipation_le_block hν.le cell hUpper hScaleUpper ha hb
  exact hDebit hScale ENNReal.toReal_nonneg hPay hWidth

end NavierStokes
