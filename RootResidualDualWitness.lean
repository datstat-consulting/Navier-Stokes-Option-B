import RootResidualTimeLp
import Mathlib.Analysis.InnerProductSpace.Basic

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A radial dual vector for the four-thirds power of the norm. -/
noncomputable def fourThirdsDualVector (u : H) : H :=
  ‖u‖ ^ (-(2 / 3 : ℝ)) • u

theorem norm_fourThirdsDualVector (u : H) : ‖fourThirdsDualVector u‖ = ‖u‖ ^ (1 / 3 : ℝ) := by
  by_cases h : u = 0
  · subst u
    simp [fourThirdsDualVector]
  have hnorm := norm_pos_iff.mpr h
  rw [fourThirdsDualVector, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hnorm.le _)]
  conv_lhs => arg 2; rw [← Real.rpow_one ‖u‖]
  rw [← Real.rpow_add hnorm, show -(2 / 3 : ℝ) + 1 = 1 / 3 by norm_num]

theorem inner_fourThirdsDualVector (u : H) : ⟪u, fourThirdsDualVector u⟫_ℝ = ‖u‖ ^ (4 / 3 : ℝ) := by
  by_cases h : u = 0
  · subst u
    simp [fourThirdsDualVector, Real.zero_rpow (by norm_num : (4 / 3 : ℝ) ≠ 0)]
  have hnorm := norm_pos_iff.mpr h
  rw [fourThirdsDualVector, real_inner_smul_right, real_inner_self_eq_norm_sq, ← Real.rpow_natCast,
    ← Real.rpow_add hnorm]
  congr 1
  norm_num

theorem continuous_fourThirdsDualVector : Continuous (fourThirdsDualVector : H → H) := by
  refine continuous_iff_continuousAt.mpr fun u => ?_
  by_cases hu : u = 0
  · subst u
    have hz : fourThirdsDualVector (0 : H) = 0 := by simp [fourThirdsDualVector]
    rw [ContinuousAt, hz]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp_rw [norm_fourThirdsDualVector]
    have hr := Real.continuousAt_rpow_const 0 (1 / 3 : ℝ) (Or.inr (by norm_num))
    have hnorm : Tendsto (fun v : H => ‖v‖) (𝓝 (0 : H)) (𝓝 (0 : ℝ)) := by
      simpa only [norm_zero] using continuous_norm.tendsto (0 : H)
    simpa only [Function.comp_apply, Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)]
      using hr.tendsto.comp hnorm
  · have hr := Real.continuousAt_rpow_const ‖u‖ (-(2 / 3 : ℝ))
      (Or.inl (norm_ne_zero_iff.mpr hu))
    exact (hr.comp continuous_norm.continuousAt).smul continuous_id.continuousAt

/-- A nonzero local four-thirds residual has a unit Bochner dual test
    with exact pairing. The test is continuous whenever the represented
    residual is continuous, and stays in its pointwise linear subspace. -/
theorem exists_fourThirds_time_dual_witness
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}
    (z : X → H) (hm : AEStronglyMeasurable z μ)
    (hi : Integrable (fun t => ‖z t‖ ^ (4 / 3 : ℝ)) μ)
    (hpos : 0 < ∫ t, ‖z t‖ ^ (4 / 3 : ℝ) ∂μ) :
    ∃ (φ : X → H) (hz : MemLp z (4 / 3) μ) (hφ : MemLp φ 4 μ),
      ‖hφ.toLp φ‖ = 1 ∧ (∫ t, ⟪z t, φ t⟫_ℝ ∂μ) = ‖hz.toLp z‖ ∧
      (Continuous z → Continuous φ) ∧
      ∀ (P : Submodule ℝ H) t, z t ∈ P → φ t ∈ P := by
  let I := ∫ t, ‖z t‖ ^ (4 / 3 : ℝ) ∂μ
  let a := I ^ (-(1 / 4 : ℝ))
  let g (t : X) := fourThirdsDualVector (z t)
  let φ := a • g
  have ha : 0 ≤ a := Real.rpow_nonneg hpos.le _
  have hgm : AEStronglyMeasurable g μ := continuous_fourThirdsDualVector.comp_aestronglyMeasurable hm
  have hpow (t : X) : ‖g t‖ ^ (4 : ℝ) = ‖z t‖ ^ (4 / 3 : ℝ) := by
    rw [show ‖g t‖ = ‖z t‖ ^ (1 / 3 : ℝ) from norm_fourThirdsDualVector _,
      ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    norm_num
  have hlin : (∫⁻ t, ‖g t‖ₑ ^ (4 : ℝ) ∂μ) = ENNReal.ofReal I := by
    rw [show I = ∫ t, ‖z t‖ ^ (4 / 3 : ℝ) ∂μ from rfl,
      ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
    apply lintegral_congr
    intro t
    rw [← ofReal_norm]
    calc
      _ = ENNReal.ofReal (‖g t‖ ^ (4 : ℝ)) :=
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (g t)) (by norm_num : (0 : ℝ) ≤ 4)
      _ = _ := congrArg ENNReal.ofReal (hpow t)
  have hp₀ : (4 : ℝ≥0∞) ≠ 0 := by norm_num
  have hp_top : (4 : ℝ≥0∞) ≠ ∞ := by simp
  have hg : MemLp g 4 μ := ⟨hgm,
    (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp₀ hp_top).mpr
      (by rw [ENNReal.toReal_ofNat, hlin]; exact ENNReal.ofReal_lt_top)⟩
  have hgn : (eLpNorm g 4 μ).toReal = I ^ (1 / 4 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp_top, ENNReal.toReal_ofNat, hlin,
      ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hpos.le]
  obtain ⟨hz, hzn⟩ := exists_memLp_fourThirds_norm_eq_integral_rpow z hm hi
  have hφ : MemLp φ 4 μ := hg.const_smul a
  refine ⟨φ, hz, hφ, ?_, ?_, ?_, ?_⟩
  · rw [Lp.norm_toLp, show φ = a • g from rfl, eLpNorm_const_smul, ← ofReal_norm,
      Real.norm_of_nonneg ha, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha, hgn]
    dsimp only [a]
    rw [← Real.rpow_add hpos, show -(1 / 4 : ℝ) + 1 / 4 = 0 by norm_num, Real.rpow_zero]
  · have heq (t : X) : ⟪z t, φ t⟫_ℝ = a * ‖z t‖ ^ (4 / 3 : ℝ) := by
      change ⟪z t, a • fourThirdsDualVector (z t)⟫_ℝ = _
      rw [real_inner_smul_right, inner_fourThirdsDualVector]
    simp only [heq, integral_const_mul, hzn]
    change a * I = I ^ (3 / 4 : ℝ)
    dsimp only [a]
    conv_lhs => arg 2; rw [← Real.rpow_one I]
    rw [← Real.rpow_add hpos, show -(1 / 4 : ℝ) + 1 = 3 / 4 by norm_num]
  · intro hc
    exact continuous_const.smul (continuous_fourThirdsDualVector.comp hc)
  · intro P t ht
    exact P.smul_mem a (P.smul_mem _ ht)

end NavierStokes
