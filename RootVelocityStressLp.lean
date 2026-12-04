import AffinePressureL2
import Mathlib.MeasureTheory.Function.Holder

open Filter MeasureTheory
open scoped ENNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
local notation "LpThree" => Lp C³ 3 vol
local notation "LpSix" => Lp C³ 6 vol
local notation "Stress" => Lp ComplexPressureStress 2 vol

local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 / 3 : ℝ≥0∞)) := ⟨by
  apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.div_ne_top (by simp) (by norm_num))).mp
  norm_num [ENNReal.toReal_div]⟩

/-- A spatially constant metric coefficient acts continuously on the
    spatial `L⁶` representatives used in the stress pairing. -/
theorem continuous_rootVelocitySixCoefficient :
    Continuous (fun A : C³ →L[ℂ] C³ => A.compLpL 6 vol) := by
  have h : LipschitzWith 1 (fun A : C³ →L[ℂ] C³ => A.compLpL 6 vol) := by
    refine LipschitzWith.of_dist_le_mul fun A B => ?_
    have hneg : (-B).compLpL 6 vol = -(B.compLpL 6 vol) := by
      simpa only [neg_one_smul] using
        ContinuousLinearMap.smul_compLpL (p := 6) (μ := vol) (-1 : ℂ) B
    have hsub : (A - B).compLpL 6 vol = A.compLpL 6 vol - B.compLpL 6 vol := by
      rw [sub_eq_add_neg, ContinuousLinearMap.add_compLpL, hneg, sub_eq_add_neg]
    change dist (A.compLpL 6 vol) (B.compLpL 6 vol) ≤ (↑(1 : NNReal) : ℝ) * dist A B
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← hsub]
    exact (A - B).norm_compLpL_le
  exact h.continuous

private noncomputable def velocityStressLinear : C³ →ₗ[ℂ] C³ →ₗ[ℂ] ComplexPressureStress :=
  LinearMap.mk₂ ℂ velocityPressureStress
    (fun u v w => by
      apply PiLp.ext
      intro i
      change (u i.1 + v i.1) * w i.2 = u i.1 * w i.2 + v i.1 * w i.2
      exact add_mul _ _ _)
    (fun c u v => by
      apply PiLp.ext
      intro i
      change (c * u i.1) * v i.2 = c * (u i.1 * v i.2)
      exact mul_assoc _ _ _)
    (fun u v w => by
      apply PiLp.ext
      intro i
      change u i.1 * (v i.2 + w i.2) = u i.1 * v i.2 + u i.1 * w i.2
      exact mul_add _ _ _)
    (fun c u v => by
      apply PiLp.ext
      intro i
      change u i.1 * (c * v i.2) = c * (u i.1 * v i.2)
      exact mul_left_comm _ _ _)

private theorem velocityStressLinear_bound (u v : C³) :
    ‖velocityStressLinear u v‖ ≤ 1 * ‖u‖ * ‖v‖ := by
  change ‖velocityPressureStress u v‖ ≤ 1 * ‖u‖ * ‖v‖
  rw [norm_velocityPressureStress, one_mul]

private noncomputable def velocityStressBilinear : C³ →L[ℂ] C³ →L[ℂ] ComplexPressureStress :=
  velocityStressLinear.mkContinuous₂ 1 velocityStressLinear_bound

private theorem norm_velocityStressBilinear_le_one : ‖velocityStressBilinear‖ ≤ 1 :=
  LinearMap.mkContinuous₂_norm_le _ zero_le_one _

private local instance : ENNReal.HolderTriple 3 6 2 := by
  have h₃ : (3 : ℝ≥0∞)⁻¹ = 2 * (6 : ℝ≥0∞)⁻¹ := by
    rw [show (6 : ℝ≥0∞) = 2 * 3 by norm_num, ENNReal.mul_inv (by simp) (by simp),
      ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have h₂ : (2 : ℝ≥0∞)⁻¹ = 3 * (6 : ℝ≥0∞)⁻¹ := by
    rw [show (6 : ℝ≥0∞) = 3 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp),
      ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  refine ⟨?_⟩
  calc
    _ = 2 * (6 : ℝ≥0∞)⁻¹ + 1 * (6 : ℝ≥0∞)⁻¹ := by rw [h₃, one_mul]
    _ = 3 * (6 : ℝ≥0∞)⁻¹ := by rw [← add_mul]; norm_num
    _ = _ := h₂.symm

/-- The pressure-free stress as an `L²` tensor, with the two
    spatial factors in `L³` and `L⁶`. -/
noncomputable def rootVelocityStressL2 : LpThree →L[ℂ] LpSix →L[ℂ] Stress :=
  velocityStressBilinear.holderL vol 3 6 2

theorem coeFn_rootVelocityStressL2 (u : LpThree) (v : LpSix) :
    (rootVelocityStressL2 u v : V → ComplexPressureStress) =ᵐ[vol]
      fun x => velocityPressureStress (u x) (v x) :=
  velocityStressBilinear.coeFn_holder u v

theorem norm_rootVelocityStressL2_le_one : ‖rootVelocityStressL2‖ ≤ 1 :=
  velocityStressBilinear.norm_holderL_le.trans norm_velocityStressBilinear_le_one

/-- The integrable and square-integrable tensors represent the same
    pressure-free stress when the velocity slices agree. -/
theorem ae_velocityPressureStressL1_eq_rootVelocityStressL2
    (D : C³ →L[ℂ] C³) (u : Packet) (u₃ : LpThree) (u₆ : LpSix)
    (h₃ : (u : V → C³) =ᵐ[vol] (u₃ : V → C³))
    (h₆ : (u : V → C³) =ᵐ[vol] (u₆ : V → C³)) :
    (velocityPressureStressL1 u (D.compLpL 2 vol u) : V → ComplexPressureStress) =ᵐ[vol]
      (rootVelocityStressL2 u₃ (D.compLpL 6 vol u₆) : V → ComplexPressureStress) := by
  filter_upwards [coeFn_velocityPressureStressL1 u (D.compLpL 2 vol u),
    coeFn_rootVelocityStressL2 u₃ (D.compLpL 6 vol u₆),
    D.coeFn_compLpL (p := 2) (μ := vol) u, D.coeFn_compLpL (p := 6) (μ := vol) u₆, h₃, h₆]
    with x hL1 hL2 hD2 hD6 h₃x h₆x
  rw [hL1, hL2, hD2, hD6]
  exact congrArg₂ velocityPressureStress h₃x (congrArg D h₆x)

private local instance : ENNReal.HolderTriple 4 2 (4 / 3) := by
  have h₂ : (2 : ℝ≥0∞)⁻¹ = 2 * (4 : ℝ≥0∞)⁻¹ := by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp),
      ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  refine ⟨?_⟩
  calc
    _ = 1 * (4 : ℝ≥0∞)⁻¹ + 2 * (4 : ℝ≥0∞)⁻¹ := by rw [one_mul, h₂]
    _ = 3 * (4 : ℝ≥0∞)⁻¹ := by rw [← add_mul]; norm_num
    _ = _ := by rw [ENNReal.inv_div (by simp) (by simp), div_eq_mul_inv]

/-- Time Hölder bounds the actual spatial tensor in the four-thirds
    norm. The two factors use the time norms given by interpolation
    and dissipation. -/
theorem exists_memLp_rootVelocityStressL2_fourThirds
    {T : Type*} [MeasurableSpace T] {μ : Measure T}
    (u : T → LpThree) (v : T → LpSix) (hu : MemLp u 4 μ) (hv : MemLp v 2 μ) :
    let S := fun t => rootVelocityStressL2 (u t) (v t)
    ∃ hS : MemLp S (4 / 3) μ, ‖hS.toLp S‖ ≤ ‖hu.toLp u‖ * ‖hv.toLp v‖ := by
  intro S
  have hS : MemLp S (4 / 3) μ := rootVelocityStressL2.memLp_of_bilin (4 / 3) hu hv
  let W := rootVelocityStressL2.holder (4 / 3) (hu.toLp u) (hv.toLp v)
  have heq : hS.toLp S = W := by
    apply Lp.ext
    filter_upwards [hS.coeFn_toLp, rootVelocityStressL2.coeFn_holder (r := 4 / 3) (hu.toLp u) (hv.toLp v),
      hu.coeFn_toLp, hv.coeFn_toLp] with t hS₀ hW hu₀ hv₀
    change W t = rootVelocityStressL2 ((hu.toLp u) t) ((hv.toLp v) t) at hW
    rw [hS₀, hW, hu₀, hv₀]
  refine ⟨hS, ?_⟩
  rw [heq]
  exact (rootVelocityStressL2.norm_holder_apply_apply_le (r := 4 / 3) (hu.toLp u) (hv.toLp v)).trans
    (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right norm_rootVelocityStressL2_le_one
        (norm_nonneg _)) (norm_nonneg _))

end NavierStokes
