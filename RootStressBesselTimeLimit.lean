import RootStressBesselTimeSplit
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter MeasureTheory
open scoped ENNReal Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "L¹" F:max => Lp F 1 vol
local notation "L²" F:max => Lp F 2 vol

/-- A vanishing (L^{4/3}_tL^1_x) stress with uniformly bounded
    order-minus-one divergence has vanishing divergence in every
    strictly lower Bessel order on the fixed time domain. -/
theorem tendsto_root_affineBesselStressDivergence_of_frequency_split
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {s K M : ℝ}
    (hs : 1 < s) (hK : 0 ≤ K)
    (G : ℕ → X → C³ ≃L[ℂ] C³)
    (S : ℕ → X → L¹ ComplexPressureStress) (T : ℕ → X → L² ComplexPressureStress)
    (hframe : ∀ n, ∀ᵐ t ∂μ, ‖(G n t).symm.toContinuousLinearMap‖ * ‖(G n t).toContinuousLinearMap‖ ≤ K)
    (hST : ∀ n, ∀ᵐ t ∂μ, (S n t : V → ComplexPressureStress) =ᵐ[vol] (T n t : V → ComplexPressureStress))
    (hS : ∀ n, MemLp (S n) (4 / 3) μ)
    (hS₀ : Tendsto (fun n => (eLpNorm (S n) (4 / 3) μ).toReal) atTop (𝓝 0))
    (hT : ∀ n, MemLp (fun t => affineBesselStressDivergence (G n t) 1 le_rfl (T n t)) (4 / 3) μ)
    (hTcap : ∀ n, (eLpNorm (fun t => affineBesselStressDivergence (G n t) 1 le_rfl (T n t))
      (4 / 3) μ).toReal ≤ M)
    (hm : ∀ n, AEStronglyMeasurable (fun t => affineBesselStressDivergence (G n t) s hs.le (T n t)) μ) :
    Tendsto (fun n => (eLpNorm (fun t => affineBesselStressDivergence (G n t) s hs.le (T n t))
      (4 / 3) μ).toReal) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  let η := (s - 1) / 2
  have hη : 0 < η := div_pos (sub_pos.mpr hs) (by norm_num)
  have hbase : Tendsto (fun R : ℝ => 1 + R ^ 2) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (max 1 b)] with R hR
    have hR₁ : 1 ≤ R := (le_max_left _ _).trans hR
    exact ((le_max_right _ _).trans hR).trans (by nlinarith)
  have hdecay : Tendsto (fun R : ℝ => (1 + R ^ 2) ^ (-η) * M) atTop (𝓝 0) := by
    have hv := tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hη).comp hbase)
    have hEq (R : ℝ) : ((1 + R ^ 2) ^ η)⁻¹ = (1 + R ^ 2) ^ (-η) :=
      (Real.rpow_neg (by positivity) η).symm
    simpa only [Function.comp_apply, hEq, zero_mul] using hv.mul_const M
  obtain ⟨R, hR, hFast⟩ :=
    ((eventually_ge_atTop (0 : ℝ)).and
      ((tendsto_order.1 hdecay).2 (ε / 2) (by positivity))).exists
  let C := K * (3 * ((2 * Real.pi) * Real.sqrt (4 * Real.pi / 3))) * R ^ (5 / 2 : ℝ)
  let D := (1 + R ^ 2) ^ (-(s - 1) / 2)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hFast' : D * M < ε / 2 := by simpa only [D, η, neg_div] using hFast
  have hLo : Tendsto (fun n => C * (eLpNorm (S n) (4 / 3) μ).toReal) atTop (𝓝 0) := by
    simpa only [mul_zero] using hS₀.const_mul C
  filter_upwards [(tendsto_order.1 hLo).2 (ε / 2) (by positivity)] with n hLow
  let z₁ := fun t => affineBesselStressDivergence (G n t) 1 le_rfl (T n t)
  let z := fun t => affineBesselStressDivergence (G n t) s hs.le (T n t)
  have hbound : eLpNorm z (4 / 3) μ ≤
      ENNReal.ofReal C * eLpNorm (S n) (4 / 3) μ + ENNReal.ofReal D * eLpNorm z₁ (4 / 3) μ :=
    (memLp_root_affineBesselStressDivergence_of_frequency_split hs.le hR hK
      (G n) (S n) (T n) (hframe n) (hST n) (hS n) (hT n) (hm n)).2
  have hCfin : ENNReal.ofReal C * eLpNorm (S n) (4 / 3) μ ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hS n).eLpNorm_lt_top.ne
  have hDfin : ENNReal.ofReal D * eLpNorm z₁ (4 / 3) μ ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hT n).eLpNorm_lt_top.ne
  have hb := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hCfin, hDfin⟩) hbound
  rw [ENNReal.toReal_add hCfin hDfin, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hC, ENNReal.toReal_ofReal hD] at hb
  rw [dist_zero_right, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact hb.trans_lt ((add_lt_add hLow ((mul_le_mul_of_nonneg_left (hTcap n) hD).trans_lt hFast')).trans_eq
    (by ring))

end NavierStokes
