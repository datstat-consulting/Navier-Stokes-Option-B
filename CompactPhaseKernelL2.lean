import CompactPhaseKernelIntegral
import ShortTimeFourierAdjointIntegral
import Mathlib.MeasureTheory.Integral.Prod

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Phase" => V × V
local notation "vol" => (volume : Measure V)
local notation "Signal" => Lp ℂ 2 vol

private theorem integral_eq_setIntegral_of_zero_outside {K : Set V} (hK : MeasurableSet K)
    (f : V → ℂ) (hf : ∀ x ∉ K, f x = 0) : (∫ x, f x ∂vol) = ∫ x in K, f x ∂vol := by
  rw [← integral_indicator hK]
  congr 1
  funext x
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx, hf x hx]

/-- A compactly supported output kernel can be integrated as an `L²`
family or pointwise before taking its `L²` class. -/
theorem integral_compactPhaseKernel_eq_toLp
    {μ : Measure Phase} [SFinite μ] {K : Set Phase} (hK : IsCompact K)
    {S : Set V} (hS : IsCompact S) {g : Phase → ℂ} (hg : IntegrableOn g K μ)
    {k : Phase × V → ℂ} (hk : Continuous k) (hSupport : ∀ z ξ, ξ ∉ S → k (z, ξ) = 0)
    (B : Phase → Signal) (hB : Continuous B)
    (hRep : ∀ z, (B z : V → ℂ) =ᵐ[vol] fun ξ => k (z, ξ))
    (l : 𝓢(V, ℂ)) (hl : ∀ ξ, l ξ = ∫ z in K, g z • k (z, ξ) ∂μ) :
    (∫ z in K, g z • B z ∂μ) = l.toLp 2 vol := by
  let ν := (vol).restrict S
  let η := μ.restrict K
  letI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hS.measure_lt_top.ne
  apply ext_inner_left ℂ
  intro f
  have hf : Integrable (f : V → ℂ) ν :=
    ((Lp.memLp f).mono_measure Measure.restrict_le_self).integrable (by norm_num)
  let pair (z : Phase) (ξ : V) := (starRingEnd ℂ) (f ξ) * (g z • k (z, ξ))
  obtain ⟨C, hC⟩ := (hK.prod hS).exists_bound_of_continuousOn hk.continuousOn
  have hKF : ∀ᵐ w ∂η.prod ν, w.1 ∈ K ∧ w.2 ∈ S := by
    filter_upwards [(quasiMeasurePreserving_fst (μ := η) (ν := ν)).ae (ae_restrict_mem hK.isClosed.measurableSet),
      (quasiMeasurePreserving_snd (μ := η) (ν := ν)).ae (ae_restrict_mem hS.isClosed.measurableSet)] with w hw₁ hw₂
    exact ⟨hw₁, hw₂⟩
  have hPair : Integrable (fun w : Phase × V => pair w.1 w.2) (η.prod ν) := by
    have hMeasPair : AEStronglyMeasurable (fun w : Phase × V => pair w.1 w.2) (η.prod ν) :=
      (continuous_star.comp_aestronglyMeasurable hf.aestronglyMeasurable.comp_snd).mul
        (hg.aestronglyMeasurable.comp_fst.smul hk.aestronglyMeasurable)
    refine ((hg.norm.const_mul C).mul_prod hf.norm).mono' hMeasPair ?_
    filter_upwards [hKF] with w hw
    change ‖(starRingEnd ℂ) (f w.2) * (g w.1 • k w)‖ ≤ (C * ‖g w.1‖) * ‖f w.2‖
    rw [norm_mul, RCLike.norm_conj, norm_smul]
    calc
      ‖f w.2‖ * (‖g w.1‖ * ‖k w‖) ≤ ‖f w.2‖ * (‖g w.1‖ * C) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC w hw) (norm_nonneg _)) (norm_nonneg _)
      _ = (C * ‖g w.1‖) * ‖f w.2‖ := by ring
  calc
    ⟪f, (∫ z in K, g z • B z ∂μ)⟫_ℂ = ∫ z in K, ⟪f, g z • B z⟫_ℂ ∂μ :=
      ((innerSL ℂ f).integral_comp_comm (integrableOn_phaseKernel_smul_of_continuous hK hg hB)).symm
    _ = ∫ z in K, ∫ ξ in S, pair z ξ ∂vol ∂μ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun z => ?_
      change ⟪f, g z • B z⟫_ℂ = ∫ ξ in S, pair z ξ ∂vol
      rw [L2.inner_def]
      calc
        _ = ∫ ξ, pair z ξ ∂vol := by
          apply integral_congr_ae
          filter_upwards [Lp.coeFn_smul (g z) (B z), hRep z] with ξ hSmul hξ
          change (g z • B z : Signal) ξ = g z • B z ξ at hSmul
          change ⟪f ξ, (g z • B z : Signal) ξ⟫_ℂ = pair z ξ
          rw [RCLike.inner_apply', hSmul, hξ]
        _ = _ := integral_eq_setIntegral_of_zero_outside hS.isClosed.measurableSet _ fun ξ hξ => by
          simp [pair, hSupport z ξ hξ]
    _ = ∫ ξ in S, ∫ z in K, pair z ξ ∂μ ∂vol := integral_integral_swap hPair
    _ = ∫ ξ in S, (starRingEnd ℂ) (f ξ) * l ξ ∂vol := by
      apply integral_congr_ae
      refine Eventually.of_forall fun ξ => ?_
      change (∫ z in K, pair z ξ ∂μ) = (starRingEnd ℂ) (f ξ) * l ξ
      rw [hl ξ]
      exact integral_const_mul (μ := η) ((starRingEnd ℂ) (f ξ)) (fun z => g z • k (z, ξ))
    _ = ⟪f, l.toLp 2 vol⟫_ℂ := by
      rw [L2.inner_def]
      calc
        _ = ∫ ξ, (starRingEnd ℂ) (f ξ) * l ξ ∂vol :=
          (integral_eq_setIntegral_of_zero_outside hS.isClosed.measurableSet _ fun ξ hξ => by
            have hk₀ (z : Phase) : k (z, ξ) = 0 := hSupport z ξ hξ
            simp [hl ξ, hk₀]).symm
        _ = _ := by
          apply integral_congr_ae
          filter_upwards [l.coeFn_toLp 2 vol] with ξ hξ
          change (starRingEnd ℂ) (f ξ) * l ξ = ⟪f ξ, l.toLp 2 vol ξ⟫_ℂ
          rw [RCLike.inner_apply', hξ]

end NavierStokes
