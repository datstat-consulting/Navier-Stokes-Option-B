import RootResidualRegistryDual
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Measure.SeparableMeasure

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace ContDiff Topology

namespace NavierStokes

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 / 3 : ℝ≥0∞)) := ⟨by
  apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.div_ne_top (by simp) (by norm_num))).mp
  norm_num [ENNReal.toReal_div]⟩

/-- A unit time test with a smooth compactly supported representative. -/
def rootSmoothResidualTimeTests (μ : Measure ℝ) : Set (Lp H 4 μ) :=
  {u | ‖u‖ = 1 ∧ ∃ f : ℝ → H, u =ᵐ[μ] f ∧ HasCompactSupport f ∧ ContDiff ℝ ∞ f}

/-- Normalization preserves density on the unit sphere of the time test
    space. The measure may be restricted to the detecting interval. -/
theorem mem_closure_rootSmoothResidualTimeTests
    (φ : Lp H 4 μ) (hφ : ‖φ‖ = 1) : φ ∈ closure (rootSmoothResidualTimeTests μ) := by
  let S : Set (Lp H 4 μ) :=
    {u | ∃ f : ℝ → H, u =ᵐ[μ] f ∧ HasCompactSupport f ∧ ContDiff ℝ ∞ f}
  have hd : Dense S := Lp.dense_hasCompactSupport_contDiff (F := H) (μ := μ) (by simp)
  let normalize (u : Lp H 4 μ) := ‖u‖⁻¹ • u
  have hc : ContinuousAt normalize φ :=
    (continuous_norm.continuousAt.inv₀ (by rw [hφ]; exact one_ne_zero)).smul continuousAt_id
  have hnφ : normalize φ = φ := by simp [normalize, hφ]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp hc ε hε
  obtain ⟨u, hu, hnear⟩ := Metric.mem_closure_iff.mp (hd φ) (min δ 1) (lt_min hδ zero_lt_one)
  have huNear : dist u φ < min δ 1 := by simpa only [dist_comm] using hnear
  have hu₀ : u ≠ 0 := by
    intro heq
    have h := huNear.trans_le (min_le_right δ 1)
    rw [heq, dist_zero_left, hφ] at h
    exact (lt_irrefl 1) h
  obtain ⟨f, hf, hcompact, hsmooth⟩ := hu
  refine ⟨normalize u, ⟨?_, ‖u‖⁻¹ • f, ?_, hcompact.smul_left (f := fun _ => ‖u‖⁻¹),
    hsmooth.const_smul _⟩, ?_⟩
  · change ‖‖u‖⁻¹ • u‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀)]
  · filter_upwards [Lp.coeFn_smul ‖u‖⁻¹ u, hf] with t ht hft
    rw [ht, Pi.smul_apply, hft]
    rfl
  · have h := hcont (huNear.trans_le (min_le_left δ 1))
    rw [hnφ] at h
    simpa only [dist_comm] using h

/-- A fixed countable smooth registry can detect every strictly failed
    residual norm on the given time interval. -/
theorem exists_countable_rootSmoothResidual_registry [SecondCountableTopology (Lp H 4 μ)] :
    ∃ tests : Set (Lp H 4 μ), tests.Countable ∧ tests ⊆ rootSmoothResidualTimeTests μ ∧
      ∀ φ : Lp H 4 μ, ‖φ‖ = 1 → φ ∈ closure tests := by
  let S := rootSmoothResidualTimeTests (H := H) μ
  obtain ⟨T, _, hcount, hT⟩ := (dense_univ : Dense (univ : Set S)).exists_countable_dense_subset
  let tests : Set (Lp H 4 μ) := Subtype.val '' T
  have hinc : tests ⊆ S := by
    rintro z ⟨v, _, rfl⟩
    exact v.property
  have hd : S ⊆ closure tests := by
    intro z hz
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨v, hv, hdist⟩ := Metric.mem_closure_iff.mp (hT ⟨z, hz⟩) ε hε
    exact ⟨v, ⟨v, hv, rfl⟩, hdist⟩
  exact ⟨tests, hcount.image _, hinc, fun φ hφ =>
    closure_minimal hd isClosed_closure (mem_closure_rootSmoothResidualTimeTests φ hφ)⟩

/-- The registry supplies a smooth unit witness for a genuine failure
    of the local four-thirds norm tolerance. -/
theorem exists_countable_rootSmoothResidual_registry_detects [SecondCountableTopology (Lp H 4 μ)] :
    ∃ tests : Set (Lp H 4 μ), tests.Countable ∧ tests ⊆ rootSmoothResidualTimeTests μ ∧
      ∀ (z : ℝ → H), AEStronglyMeasurable z μ → Integrable (fun t => ‖z t‖ ^ (4 / 3 : ℝ)) μ →
      ∀ ε : ℝ, 0 ≤ ε → ε < (eLpNorm z (4 / 3) μ).toReal →
      ∃ φ ∈ tests, ε < ∫ t, ⟪z t, φ t⟫_ℝ ∂μ := by
  obtain ⟨tests, hcount, htest, hcover⟩ := exists_countable_rootSmoothResidual_registry (H := H) (μ := μ)
  refine ⟨tests, hcount, htest, fun z hz hi ε hε hlarge => ?_⟩
  have hc (φ : Lp H 4 μ) (hφ : ‖φ‖ = 1) : φ ∈ closure (range (Subtype.val : tests → Lp H 4 μ)) := by
    rw [Subtype.range_coe]
    exact hcover φ hφ
  obtain ⟨φ, hφ⟩ := exists_registryTest_pairing_gt_of_residual_norm_gt z hz hi Subtype.val hc hε hlarge
  exact ⟨φ, φ.property, hφ⟩

/-- The detecting interval on the child clock has one countable smooth
    time registry whenever its spatial coordinate space is separable. -/
theorem exists_countable_rootSmoothResidual_registry_on_Icc [SecondCountableTopology H] (a b : ℝ) :
    let ν := (volume : Measure ℝ).restrict (Icc a b)
    ∃ tests : Set (Lp H 4 ν), tests.Countable ∧ tests ⊆ rootSmoothResidualTimeTests ν ∧
      ∀ (z : ℝ → H), AEStronglyMeasurable z ν → Integrable (fun t => ‖z t‖ ^ (4 / 3 : ℝ)) ν →
      ∀ ε : ℝ, 0 ≤ ε → ε < (eLpNorm z (4 / 3) ν).toReal →
      ∃ φ ∈ tests, ε < ∫ t, ⟪z t, φ t⟫_ℝ ∂ν := by
  intro ν
  letI : Fact ((4 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  letI : MeasurableSpace.CountablyGenerated ℝ := BorelSpace.countablyGenerated
  letI : IsSeparable ν := isSeparable_of_sigmaFinite ν
  letI : SecondCountableTopology (Lp H 4 ν) := Lp.SecondCountableTopology
  exact exists_countable_rootSmoothResidual_registry_detects

/-- Compactness of the actual residual family gives a uniform finite
    selection of smooth tests at any positive tolerance. -/
theorem exists_finite_rootSmoothResidual_registry_on_compact
    (K : Set (Lp H (4 / 3) μ)) (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ tests : Finset (Lp H 4 μ),
      (∀ φ ∈ tests, φ ∈ rootSmoothResidualTimeTests μ) ∧
      (∀ z ∈ K, δ ≤ ‖z‖ → ∃ φ ∈ tests, δ / 2 < ∫ t, ⟪z t, φ t⟫_ℝ ∂μ) := by
  classical
  let S := rootSmoothResidualTimeTests (H := H) μ
  have hcover (φ : Lp H 4 μ) (hφ : ‖φ‖ = 1) : φ ∈ closure (range (Subtype.val : S → Lp H 4 μ)) := by
    rw [Subtype.range_coe]
    exact mem_closure_rootSmoothResidualTimeTests φ hφ
  obtain ⟨I, hI⟩ := exists_finite_rootResidual_registry_on_compact (μ := μ) Subtype.val hcover K hK hδ
  refine ⟨I.image Subtype.val, ?_, ?_⟩
  · intro φ hφ
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hφ
    exact i.property
  · intro z hz hlarge
    obtain ⟨i, hi, htest⟩ := hI z hz hlarge
    exact ⟨i.val, Finset.mem_image_of_mem Subtype.val hi, htest⟩

end NavierStokes
