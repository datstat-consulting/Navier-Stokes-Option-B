import HilbertAdjointTerminalConvergence
import AffineMildAutomaticBounds

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NavierStokes

set_option maxHeartbeats 2000000 in
/-- Uniform convergence on a set supporting a finite measure implies
    strong Lp convergence, provided the differences are measurable. -/
theorem tendsto_eLpNorm_sub_of_uniformOn_support
    {X H : Type*} [MeasurableSpace X] [UniformSpace X] [NormedAddCommGroup H]
    {μ : Measure X} [IsFiniteMeasure μ] {p : ℝ≥0∞} {S : Set X}
    (hS : ∀ᵐ x ∂μ, x ∈ S) {f : ℕ → X → H} {g : X → H}
    (hmeas : ∀ n, AEStronglyMeasurable (fun x => f n x - g x) μ)
    (hlim : TendstoUniformlyOn f g atTop S) :
    Tendsto (fun n => (eLpNorm (fun x => f n x - g x) p μ).toReal) atTop (𝓝 0) := by
  let V := (μ univ) ^ p.toReal⁻¹
  have hV : V ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (measure_ne_top μ _)
  let C := V.toReal
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (C + 1)
  have hden : 0 < C + 1 := by linarith
  have hδ : 0 < δ := div_pos hε hden
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim δ hδ] with n hn
  have hae : ∀ᵐ x ∂μ, ‖f n x - g x‖ ≤ δ := by
    filter_upwards [hS] with x hx
    have h := (hn x hx).le
    simpa only [dist_eq_norm, norm_sub_rev] using h
  have hbound : eLpNorm (fun x => f n x - g x) p μ ≤ V * ENNReal.ofReal δ :=
    eLpNorm_le_of_ae_bound hae
  have hfin : V * ENNReal.ofReal δ ≠ ⊤ := ENNReal.mul_ne_top hV ENNReal.ofReal_ne_top
  have hreal := ENNReal.toReal_mono hfin hbound
  change (eLpNorm (fun x => f n x - g x) p μ).toReal ≤ (V * ENNReal.ofReal δ).toReal at hreal
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le] at hreal
  have hδeq : δ * (C + 1) = ε := by dsimp only [δ]; field_simp [ne_of_gt hden]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  change (eLpNorm (fun x => f n x - g x) p μ).toReal < ε
  change (eLpNorm (fun x => f n x - g x) p μ).toReal ≤ C * δ at hreal
  nlinarith only [hreal, hδeq, hδ]

/-- A fixed bounded Sobolev-coordinate operator carries uniform
    trajectory convergence into strong Lp coordinate convergence. -/
theorem tendsto_eLpNorm_clm_sub_of_uniformOn_support
    {X H G : Type*} [MeasurableSpace X] [UniformSpace X]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {μ : Measure X} [IsFiniteMeasure μ] {p : ℝ≥0∞} {S : Set X}
    (hS : ∀ᵐ x ∂μ, x ∈ S) (B : H →L[ℝ] G) {f : ℕ → X → H} {g : X → H}
    (hmeas : ∀ n, AEStronglyMeasurable (fun x => B (f n x) - B (g x)) μ)
    (hlim : TendstoUniformlyOn f g atTop S) :
    Tendsto (fun n => (eLpNorm (fun x => B (f n x) - B (g x)) p μ).toReal) atTop (𝓝 0) :=
  tendsto_eLpNorm_sub_of_uniformOn_support hS hmeas
    (B.uniformContinuous.comp_tendstoUniformlyOn hlim)

end NavierStokes
