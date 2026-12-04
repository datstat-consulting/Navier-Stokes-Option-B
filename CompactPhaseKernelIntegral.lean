import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Phase" => V × V

theorem integrableOn_phaseKernel_smul_of_continuous
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {μ : Measure Phase} {K : Set Phase} (hK : IsCompact K)
    {g : Phase → ℂ} (hg : IntegrableOn g K μ) {f : Phase → E} (hf : Continuous f) :
    IntegrableOn (fun z => g z • f z) K μ := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine (hg.norm.const_mul C).mono' (hg.aestronglyMeasurable.smul hf.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with z hz
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_left (hC z hz) (norm_nonneg _)).trans_eq (mul_comm _ _)

private noncomputable def phaseKernelDerivative (k : Phase × V → ℂ) (s : Phase × V) : V →L[ℝ] ℂ :=
  (fderiv ℝ k s).comp (ContinuousLinearMap.inr ℝ Phase V)

private theorem contDiff_phaseKernelDerivative {k : Phase × V → ℂ} (hk : ContDiff ℝ ∞ k) :
    ContDiff ℝ ∞ (phaseKernelDerivative k) := by
  let L := ContinuousLinearMap.inr ℝ Phase V
  let C := (ContinuousLinearMap.compL ℝ V (Phase × V) ℂ).flip L
  have hF : ContDiff ℝ ∞ (fderiv ℝ k) := (contDiff_infty_iff_fderiv.mp hk).2
  exact C.contDiff.comp hF

private theorem hasFDerivAt_compactPhaseKernelIntegral
    {μ : Measure Phase} {K : Set Phase} (hK : IsCompact K)
    {g : Phase → ℂ} (hg : IntegrableOn g K μ)
    {k : Phase × V → ℂ} (hk : ContDiff ℝ ∞ k) (x₀ : V) :
    HasFDerivAt (fun x => ∫ z in K, g z • k (z, x) ∂μ)
      (∫ z in K, g z • phaseKernelDerivative k (z, x₀) ∂μ) x₀ := by
  let D := phaseKernelDerivative k
  have hD : Continuous D := (contDiff_phaseKernelDerivative hk).continuous
  have hSlice (x : V) : Continuous (fun z : Phase => k (z, x)) :=
    hk.continuous.comp (continuous_id.prodMk continuous_const)
  have hDSlice (x : V) : Continuous (fun z : Phase => D (z, x)) :=
    hD.comp (continuous_id.prodMk continuous_const)
  obtain ⟨C, hC⟩ := (hK.prod (isCompact_closedBall x₀ 1)).exists_bound_of_continuousOn hD.continuousOn
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := Metric.ball x₀ 1) (bound := fun z => C * ‖g z‖) (Metric.ball_mem_nhds x₀ zero_lt_one)
    (Eventually.of_forall fun x => (integrableOn_phaseKernel_smul_of_continuous hK hg (hSlice x)).aestronglyMeasurable)
    (integrableOn_phaseKernel_smul_of_continuous hK hg (hSlice x₀))
    (integrableOn_phaseKernel_smul_of_continuous hK hg (hDSlice x₀)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with z hz x hx
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left (hC (z, x) ⟨hz, Metric.ball_subset_closedBall hx⟩)
      (norm_nonneg _)).trans_eq (mul_comm _ _)
  · exact hg.norm.const_mul C
  · refine Eventually.of_forall fun z x _ => ?_
    have hPair : HasFDerivAt (fun y : V => (z, y)) (ContinuousLinearMap.inr ℝ Phase V) x :=
      (hasFDerivAt_const z x).prodMk (hasFDerivAt_id x)
    exact ((hk.differentiable (by simp) (z, x)).hasFDerivAt.comp x hPair).const_smul (g z)

/-- Integrating a jointly smooth kernel against an integrable coefficient
on a compact phase set preserves smoothness in the output coordinate. -/
theorem contDiff_compactPhaseKernelIntegral
    {μ : Measure Phase} {K : Set Phase} (hK : IsCompact K)
    {g : Phase → ℂ} (hg : IntegrableOn g K μ)
    {k : Phase × V → ℂ} (hk : ContDiff ℝ ∞ k) :
    ContDiff ℝ ∞ (fun x => ∫ z in K, g z • k (z, x) ∂μ) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing k with
  | zero =>
      exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x =>
        (hasFDerivAt_compactPhaseKernelIntegral hK hg hk x).continuousAt)
  | succ n ih =>
      change ContDiff ℝ ((n : WithTop ℕ∞) + 1) (fun x => ∫ z in K, g z • k (z, x) ∂μ)
      apply contDiff_succ_iff_fderiv_apply.mpr
      refine ⟨fun x => (hasFDerivAt_compactPhaseKernelIntegral hK hg hk x).differentiableAt, by simp, ?_⟩
      intro y
      have hD := contDiff_phaseKernelDerivative hk
      have hDir : ContDiff ℝ ∞ (fun s => phaseKernelDerivative k s y) := hD.clm_apply contDiff_const
      convert ih hDir using 1
      funext x
      rw [(hasFDerivAt_compactPhaseKernelIntegral hK hg hk x).fderiv]
      have hInt := integrableOn_phaseKernel_smul_of_continuous hK hg
        (hD.continuous.comp (continuous_id.prodMk (continuous_const (y := x))))
      let E := ContinuousLinearMap.apply ℝ ℂ y
      exact (E.integral_comp_comm hInt).symm

/-- A fixed compact phase box and output band give a uniform bound on
the first frequency derivative of the integrated kernel. -/
theorem exists_norm_fderiv_compactPhaseKernelIntegral_le
    {μ : Measure Phase} {K : Set Phase} (hK : IsCompact K)
    {S : Set V} (hS : IsCompact S) {k : Phase × V → ℂ} (hk : ContDiff ℝ ∞ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : Phase → ℂ), IntegrableOn g K μ → ∀ x ∈ S,
      ‖fderiv ℝ (fun ξ => ∫ z in K, g z • k (z, ξ) ∂μ) x‖ ≤ C * ∫ z in K, ‖g z‖ ∂μ := by
  let D := phaseKernelDerivative k
  have hD : Continuous D := (contDiff_phaseKernelDerivative hk).continuous
  obtain ⟨C, hC⟩ := (hK.prod hS).exists_bound_of_continuousOn hD.continuousOn
  refine ⟨max 0 C, le_max_left _ _, fun g hg x hx => ?_⟩
  rw [(hasFDerivAt_compactPhaseKernelIntegral hK hg hk x).fderiv]
  have hDslice : Continuous (fun z : Phase => D (z, x)) :=
    hD.comp (continuous_id.prodMk continuous_const)
  have hInt := integrableOn_phaseKernel_smul_of_continuous hK hg hDslice
  calc
    _ ≤ ∫ z in K, ‖g z • D (z, x)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ z in K, max 0 C * ‖g z‖ ∂μ := by
      refine integral_mono_ae hInt.norm (hg.norm.const_mul _) ?_
      filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with z hz
      rw [norm_smul, mul_comm (max 0 C)]
      exact mul_le_mul_of_nonneg_left ((hC (z, x) ⟨hz, hx⟩).trans (le_max_right _ _)) (norm_nonneg _)
    _ = _ := integral_const_mul _ _

end NavierStokes
