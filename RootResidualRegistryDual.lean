import RootResidualDualWitness
import AffineEnergyResidual

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {μ : Measure X}

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 / 3 : ℝ≥0∞)) := ⟨by
  apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.div_ne_top (by simp) (by norm_num))).mp
  norm_num [ENNReal.toReal_div]⟩

private theorem memLp_innerSL_fourThirds {z : X → H} (hz : MemLp z (4 / 3) μ) :
    MemLp (fun t => innerSL ℝ (z t)) (4 / 3) μ := by
  apply hz.of_le ((innerSL ℝ).continuous.comp_aestronglyMeasurable hz.aestronglyMeasurable)
  exact Eventually.of_forall fun t => ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w =>
    norm_inner_le_norm (z t) w

/-- Pairing against a fixed four-thirds residual is continuous on the
    `L⁴` test space. -/
noncomputable def rootResidualTimePairing {z : X → H} (hz : MemLp z (4 / 3) μ) :
    Lp H 4 μ →L[ℝ] ℝ := by
  let g (φ : Lp H 4 μ) := ∫ t, ⟪z t, φ t⟫_ℝ ∂μ
  have hint (φ : Lp H 4 μ) : Integrable (fun t => ⟪z t, φ t⟫_ℝ) μ :=
    (integrable_and_abs_integral_energy_residual_le (memLp_innerSL_fourThirds hz) (Lp.memLp φ)).1
  let G : Lp H 4 μ →ₗ[ℝ] ℝ := {
    toFun := g
    map_add' := fun φ ψ => by
      calc
        g (φ + ψ) = ∫ t, (⟪z t, φ t⟫_ℝ + ⟪z t, ψ t⟫_ℝ) ∂μ := by
          apply integral_congr_ae
          filter_upwards [Lp.coeFn_add φ ψ] with t ht
          rw [Pi.add_apply] at ht
          rw [ht, inner_add_right]
        _ = g φ + g ψ := integral_add (hint φ) (hint ψ)
    map_smul' := fun a φ => by
      calc
        g (a • φ) = ∫ t, a • ⟪z t, φ t⟫_ℝ ∂μ := by
          apply integral_congr_ae
          filter_upwards [Lp.coeFn_smul a φ] with t ht
          rw [Pi.smul_apply] at ht
          rw [ht, real_inner_smul_right, smul_eq_mul]
        _ = a • g φ := integral_smul _ _ }
  refine G.mkContinuous ((eLpNorm (fun t => innerSL ℝ (z t)) (4 / 3) μ).toReal) fun φ => ?_
  rw [Real.norm_eq_abs]
  have h := (integrable_and_abs_integral_energy_residual_le (memLp_innerSL_fourThirds hz) (Lp.memLp φ)).2
  exact h

theorem rootResidualTimePairing_apply {z : X → H} (hz : MemLp z (4 / 3) μ) (φ : Lp H 4 μ) :
    rootResidualTimePairing hz φ = ∫ t, ⟪z t, φ t⟫_ℝ ∂μ := rfl

private theorem integrable_and_abs_rootResidual_integral_le
    (z : Lp H (4 / 3) μ) (φ : Lp H 4 μ) :
    Integrable (fun t => ⟪z t, φ t⟫_ℝ) μ ∧ |∫ t, ⟪z t, φ t⟫_ℝ ∂μ| ≤ ‖z‖ * ‖φ‖ := by
  have hd := memLp_innerSL_fourThirds (Lp.memLp z)
  obtain ⟨hi, hb⟩ := integrable_and_abs_integral_energy_residual_le hd (Lp.memLp φ)
  refine ⟨hi, hb.trans ?_⟩
  have hnorm : eLpNorm (fun t => innerSL ℝ (z t)) (4 / 3) μ ≤ eLpNorm z (4 / 3) μ :=
    eLpNorm_mono_ae (Eventually.of_forall fun t =>
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => norm_inner_le_norm (z t) w)
  exact mul_le_mul_of_nonneg_right (ENNReal.toReal_mono (Lp.memLp z).eLpNorm_lt_top.ne hnorm) (norm_nonneg φ)

/-- A fixed registry test reads the signed time ledger additively. -/
noncomputable def rootResidualTimePairingLeft (φ : Lp H 4 μ) : Lp H (4 / 3) μ →+ ℝ where
  toFun z := ∫ t, ⟪z t, φ t⟫_ℝ ∂μ
  map_zero' := by
    rw [← integral_zero (μ := μ) (G := ℝ)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_zero H (4 / 3) μ] with t ht
    simp only [ht, Pi.zero_apply, inner_zero_left]
  map_add' z w := by
    rw [← integral_add (integrable_and_abs_rootResidual_integral_le z φ).1
      (integrable_and_abs_rootResidual_integral_le w φ).1]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add z w] with t ht
    rw [ht, Pi.add_apply, inner_add_left]

@[simp]
theorem rootResidualTimePairingLeft_apply (φ : Lp H 4 μ) (z : Lp H (4 / 3) μ) :
    rootResidualTimePairingLeft φ z = ∫ t, ⟪z t, φ t⟫_ℝ ∂μ := rfl

/-- The pairing with a fixed unit-time test is continuous in the
    residual norm, as well as in the test norm. -/
theorem continuous_rootResidualPairing_left (φ : Lp H 4 μ) :
    Continuous (fun z : Lp H (4 / 3) μ => ∫ t, ⟪z t, φ t⟫_ℝ ∂μ) := by
  apply (LipschitzWith.of_dist_le_mul (K := ‖φ‖₊) ?_).continuous
  intro z z'
  rw [Real.dist_eq, dist_eq_norm, ← integral_sub
      (integrable_and_abs_rootResidual_integral_le z φ).1 (integrable_and_abs_rootResidual_integral_le z' φ).1]
  have heq : (∫ t, (⟪z t, φ t⟫_ℝ - ⟪z' t, φ t⟫_ℝ) ∂μ) = ∫ t, ⟪(z - z') t, φ t⟫_ℝ ∂μ := by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub z z'] with t ht
    change (z - z') t = z t - z' t at ht
    rw [ht, inner_sub_left]
  rw [heq, coe_nnnorm, mul_comm]
  exact (integrable_and_abs_rootResidual_integral_le (z - z') φ).2

/-- Whenever the registered unit tests approximate a norming witness,
    some registered test exceeds any strict residual tolerance. -/
theorem exists_registryTest_pairing_gt_of_residual_norm_gt [TopologicalSpace X]
    {ι : Type*} (z : X → H) (hm : AEStronglyMeasurable z μ)
    (hi : Integrable (fun t => ‖z t‖ ^ (4 / 3 : ℝ)) μ)
    (test : ι → Lp H 4 μ)
    (hcover : ∀ φ : Lp H 4 μ, ‖φ‖ = 1 → φ ∈ closure (range test))
    {ε : ℝ} (hε : 0 ≤ ε) (hlarge : ε < (eLpNorm z (4 / 3) μ).toReal) :
    ∃ i, ε < ∫ t, ⟪z t, test i t⟫_ℝ ∂μ := by
  obtain ⟨hz, hzn⟩ := exists_memLp_fourThirds_norm_eq_integral_rpow z hm hi
  have hpos : 0 < ∫ t, ‖z t‖ ^ (4 / 3 : ℝ) ∂μ := by
    by_contra! hneg
    have hn : 0 ≤ ∫ t, ‖z t‖ ^ (4 / 3 : ℝ) ∂μ :=
      integral_nonneg fun t => Real.rpow_nonneg (norm_nonneg (z t)) (4 / 3 : ℝ)
    rw [le_antisymm hneg hn, Real.zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0), Lp.norm_toLp] at hzn
    exact (hε.trans_lt hlarge).ne' hzn
  obtain ⟨φ, hz', hφ, hunit, hpair, _, _⟩ := exists_fourThirds_time_dual_witness z hm hi hpos
  let F := rootResidualTimePairing hz
  have hf : F (hφ.toLp φ) = (eLpNorm z (4 / 3) μ).toReal := by
    rw [← Lp.norm_toLp z hz', ← hpair]
    apply integral_congr_ae
    filter_upwards [hφ.coeFn_toLp] with t ht
    rw [ht]
  by_contra! htest
  have hclosed : IsClosed {v : Lp H 4 μ | F v ≤ ε} := isClosed_le F.continuous continuous_const
  have hsub : range test ⊆ {v | F v ≤ ε} := range_subset_iff.mpr htest
  have hw := closure_minimal hsub hclosed (hcover _ hunit)
  change F (hφ.toLp φ) ≤ ε at hw
  rw [hf] at hw
  exact (not_le_of_gt hlarge) hw

omit [InnerProductSpace ℝ H] in
private theorem integrable_rootResidual_norm_fourThirds (z : Lp H (4 / 3) μ) :
    Integrable (fun t => ‖z t‖ ^ (4 / 3 : ℝ)) μ := by
  simpa only [ENNReal.toReal_div, ENNReal.toReal_ofNat] using
    (Lp.memLp z).integrable_norm_rpow (by norm_num : (4 / 3 : ℝ≥0∞) ≠ 0)
      (by finiteness : (4 / 3 : ℝ≥0∞) ≠ ⊤)

/-- On a compact residual family one finite part of the registry catches
    every residual of norm at least `δ`, at the smaller tolerance `δ/2`. -/
theorem exists_finite_rootResidual_registry_on_compact [TopologicalSpace X]
    {ι : Type*} (test : ι → Lp H 4 μ)
    (hcover : ∀ φ : Lp H 4 μ, ‖φ‖ = 1 → φ ∈ closure (range test))
    (K : Set (Lp H (4 / 3) μ)) (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ I : Finset ι, ∀ z ∈ K, δ ≤ ‖z‖ → ∃ i ∈ I, δ / 2 < ∫ t, ⟪z t, test i t⟫_ℝ ∂μ := by
  let Klarge := K ∩ {z : Lp H (4 / 3) μ | δ ≤ ‖z‖}
  have hc : IsCompact Klarge := hK.inter_right (isClosed_le continuous_const continuous_norm)
  let U (i : ι) := {z : Lp H (4 / 3) μ | δ / 2 < ∫ t, ⟪z t, test i t⟫_ℝ ∂μ}
  have ho (i : ι) : IsOpen (U i) := isOpen_lt continuous_const (continuous_rootResidualPairing_left (test i))
  have hsub : Klarge ⊆ ⋃ i, U i := by
    intro z hz
    have hzlarge : δ / 2 < (eLpNorm z (4 / 3) μ).toReal :=
      (half_lt_self hδ).trans_le hz.2
    obtain ⟨i, hi⟩ := exists_registryTest_pairing_gt_of_residual_norm_gt z
      (Lp.aestronglyMeasurable z) (integrable_rootResidual_norm_fourThirds z) test hcover (div_nonneg hδ.le (by norm_num))
      hzlarge
    exact mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨I, hI⟩ := hc.elim_finite_subcover U ho hsub
  refine ⟨I, fun z hz hnorm => ?_⟩
  obtain ⟨i, hi, htest⟩ := mem_iUnion₂.mp (hI ⟨hz, hnorm⟩)
  exact ⟨i, hi, htest⟩

/-- A uniform signed comparison on the norming registry controls the
    difference of the represented residuals in the time norm. -/
theorem norm_rootResidual_sub_le_of_registry_comparison [TopologicalSpace X]
    {ι : Type*} (test : ι → Lp H 4 μ)
    (hcover : ∀ φ : Lp H 4 μ, ‖φ‖ = 1 → φ ∈ closure (range test))
    (z z' : Lp H (4 / 3) μ) {ε : ℝ} (hε : 0 ≤ ε)
    (hcompare : ∀ i, (∫ t, ⟪z t, test i t⟫_ℝ ∂μ) - (∫ t, ⟪z' t, test i t⟫_ℝ ∂μ) ≤ ε) :
    ‖z - z'‖ ≤ ε := by
  by_contra! hlarge
  obtain ⟨i, hi⟩ := exists_registryTest_pairing_gt_of_residual_norm_gt (z - z')
    (Lp.aestronglyMeasurable (z - z')) (integrable_rootResidual_norm_fourThirds (z - z'))
    test hcover hε hlarge
  have hpair : (∫ t, ⟪(z - z') t, test i t⟫_ℝ ∂μ) =
      (∫ t, ⟪z t, test i t⟫_ℝ ∂μ) - (∫ t, ⟪z' t, test i t⟫_ℝ ∂μ) := by
    rw [← integral_sub (integrable_and_abs_rootResidual_integral_le z (test i)).1
      (integrable_and_abs_rootResidual_integral_le z' (test i)).1]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub z z'] with t ht
    change (z - z') t = z t - z' t at ht
    rw [ht, inner_sub_left]
  rw [hpair] at hi
  exact (not_le_of_gt hi) (hcompare i)

/-- Equality across a norming registry identifies the residual itself. -/
theorem rootResidual_eq_of_registry_pairings [TopologicalSpace X]
    {ι : Type*} (test : ι → Lp H 4 μ)
    (hcover : ∀ φ : Lp H 4 μ, ‖φ‖ = 1 → φ ∈ closure (range test))
    (z z' : Lp H (4 / 3) μ)
    (hpair : ∀ i, (∫ t, ⟪z t, test i t⟫_ℝ ∂μ) = (∫ t, ⟪z' t, test i t⟫_ℝ ∂μ)) : z = z' := by
  have h := norm_rootResidual_sub_le_of_registry_comparison test hcover z z' le_rfl (fun i => by
    rw [hpair i, sub_self])
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

end NavierStokes
