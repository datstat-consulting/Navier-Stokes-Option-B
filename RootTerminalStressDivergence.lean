import RootAffineStressIncrementTime
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
local notation "Stress" => Lp ComplexPressureStress 2 vol

local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 / 3 : ℝ≥0∞)) := ⟨by
  apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.div_ne_top (by simp) (by norm_num))).mp
  norm_num [ENNReal.toReal_div]⟩

/-- A bounded affine frame controls the time norm of the actual projected
    divergence of a square-integrable spatial stress. -/
theorem exists_memLp_affineBesselStressDivergence_time_norm_le
    {T : Type*} [MeasurableSpace T] {μ : Measure T} {s L : ℝ} (hs : 1 ≤ s) (hL : 0 ≤ L)
    (G : T → C³ ≃L[ℂ] C³) (S : T → Stress) (hS : MemLp S (4 / 3) μ)
    (hframe : ∀ᵐ t ∂μ, ‖(G t).symm.toContinuousLinearMap‖ * ‖(G t).toContinuousLinearMap‖ ≤ L)
    (hm : AEStronglyMeasurable (fun t => affineBesselStressDivergence (G t) s hs (S t)) μ) :
    let D := fun t => affineBesselStressDivergence (G t) s hs (S t)
    ∃ hD : MemLp D (4 / 3) μ,
      ‖hD.toLp D‖ ≤ (L * (3 * (2 * Real.pi))) * ‖hS.toLp S‖ := by
  intro D
  let c := L * (3 * (2 * Real.pi))
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  let a := c • (fun t => ‖S t‖)
  have ha : MemLp a (4 / 3) μ := hS.norm.const_smul c
  have hpoint : ∀ᵐ t ∂μ, ‖D t‖ ≤ ‖a t‖ := by
    filter_upwards [hframe] with t ht
    have hconst : 0 ≤ (3 : ℝ) * (2 * Real.pi) := by positivity
    calc
      _ ≤ (‖(G t).symm.toContinuousLinearMap‖ * ‖(G t).toContinuousLinearMap‖ *
            (3 * (2 * Real.pi))) * ‖S t‖ := norm_affineBesselStressDivergence_apply_le (G t) s hs (S t)
      _ ≤ c * ‖S t‖ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht hconst) (norm_nonneg _)
      _ = ‖a t‖ := by
        change c * ‖S t‖ = ‖c * ‖S t‖‖
        rw [Real.norm_of_nonneg (mul_nonneg hc (norm_nonneg _))]
  have hD := ha.of_le hm hpoint
  refine ⟨hD, ?_⟩
  calc
    ‖hD.toLp D‖ ≤ (eLpNorm a (4 / 3) μ).toReal := by
      rw [Lp.norm_toLp]
      exact ENNReal.toReal_mono ha.eLpNorm_lt_top.ne (eLpNorm_mono_ae hpoint)
    _ = _ := by
      dsimp only [a]
      rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hc, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hc, eLpNorm_norm, Lp.norm_toLp]

private theorem exists_memLp_top_norm_le_of_ae_cap
    {T E : Type*} [MeasurableSpace T] [NormedAddCommGroup E] {μ : Measure T}
    {u : T → E} (hm : AEStronglyMeasurable u μ) {A : ℝ} (hA : 0 ≤ A)
    (ha : ∀ᵐ t ∂μ, ‖u t‖ ≤ A) : ∃ h : MemLp u ∞ μ, ‖h.toLp u‖ ≤ A := by
  have hb : eLpNorm u ∞ μ ≤ ENNReal.ofReal A := by
    rw [eLpNorm_exponent_top]
    exact eLpNormEssSup_le_of_ae_bound ha
  have h : MemLp u ∞ μ := ⟨hm, hb.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨h, ?_⟩
  rw [Lp.norm_toLp, ← ENNReal.toReal_ofReal hA]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hb

private theorem tendsto_terminal_rootStress_majorant_zero
    {q : ℕ → ℝ} (hq : Tendsto q atTop atTop) (C MW MZ K L : ℝ) :
    Tendsto (fun n => (L * (3 * (2 * Real.pi))) *
      (K * (Real.sqrt (C * Real.sqrt ((q n)⁻¹) * MZ) * (2 * MW + MZ)))) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n => (q n)⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero.comp hq
  have hsqrt : Tendsto (fun n => Real.sqrt ((q n)⁻¹)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hinv
  have hprod : Tendsto (fun n => C * Real.sqrt ((q n)⁻¹) * MZ) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (hsqrt.const_mul C).mul_const MZ
  have h := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hprod
  simpa only [Function.comp_apply, Real.sqrt_zero, zero_mul, mul_zero] using
    (((h.mul_const (2 * MW + MZ)).const_mul K).const_mul (L * (3 * (2 * Real.pi))))

set_option maxHeartbeats 850000 in
/-- The represented terminal quadratic increment vanishes strongly in the
    time norm of its order-minus-one projected Bessel coordinate. -/
theorem exists_terminalRootAffineStressDivergence_one_tendsto_zero
    {T : Type*} [MeasurableSpace T] {μ : Measure T}
    (G : ℕ → T → C³ ≃L[ℂ] C³) (gInv : ℕ → T → C³ →L[ℂ] C³)
    {K L C MW MZ : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hmetric : ∀ n, ∀ᵐ t ∂μ, ‖gInv n t‖ ≤ K)
    (hframe : ∀ n, ∀ᵐ t ∂μ, ‖(G n t).symm.toContinuousLinearMap‖ * ‖(G n t).toContinuousLinearMap‖ ≤ L)
    {q : ℕ → ℝ} (hqlim : Tendsto q atTop atTop)
    (W Z : ℕ → T → Packet) (W₆ Z₆ : ℕ → T → Lp C³ 6 vol) (Z₃ : ℕ → T → Lp C³ 3 vol)
    (hW₆ : ∀ n, MemLp (W₆ n) 2 μ) (hZ₆ : ∀ n, MemLp (Z₆ n) 2 μ)
    (hWcap : ∀ n, (eLpNorm (W₆ n) 2 μ).toReal ≤ MW) (hZcap : ∀ n, (eLpNorm (Z₆ n) 2 μ).toReal ≤ MZ)
    (hZm : ∀ n, AEStronglyMeasurable (Z n) μ) (hZ₃ : ∀ n, AEStronglyMeasurable (Z₃ n) μ)
    (hZsmall : ∀ n, ∀ᵐ t ∂μ, ‖Z n t‖ ≤ C * Real.sqrt ((q n)⁻¹))
    (hWrep : ∀ n, ∀ᵐ t ∂μ, (W n t : V → C³) =ᵐ[vol] (W₆ n t : V → C³))
    (hZ₂₃ : ∀ n, ∀ᵐ t ∂μ, (Z n t : V → C³) =ᵐ[vol] (Z₃ n t : V → C³))
    (hZ₃₆ : ∀ n, ∀ᵐ t ∂μ, (Z₃ n t : V → C³) =ᵐ[vol] (Z₆ n t : V → C³))
    (S : ℕ → T → Stress) (hS : ∀ n, AEStronglyMeasurable (S n) μ)
    (hSrep : ∀ n, ∀ᵐ t ∂μ,
      (rootAffineStressIncrement (gInv n t) (W n t) (Z n t) : V → ComplexPressureStress) =ᵐ[vol]
        (S n t : V → ComplexPressureStress))
    (hDm : ∀ n, AEStronglyMeasurable (fun t => affineBesselStressDivergence (G n t) 1 le_rfl (S n t)) μ) :
    let A := fun n => C * Real.sqrt ((q n)⁻¹)
    let B := fun n => K * (Real.sqrt (A n * MZ) * (2 * MW + MZ))
    let D := fun n t => affineBesselStressDivergence (G n t) 1 le_rfl (S n t)
    ∃ (hStress : ∀ n, MemLp (S n) (4 / 3) μ) (hDiv : ∀ n, MemLp (D n) (4 / 3) μ),
      (∀ n, ‖(hStress n).toLp (S n)‖ ≤ B n) ∧
      (∀ n, ‖(hDiv n).toLp (D n)‖ ≤ (L * (3 * (2 * Real.pi))) * ‖(hStress n).toLp (S n)‖) ∧
      Tendsto (fun n => (hDiv n).toLp (D n)) atTop (𝓝 0) := by
  intro A B D
  have hA (n : ℕ) : 0 ≤ A n := mul_nonneg hC (Real.sqrt_nonneg _)
  have hZtop (n : ℕ) : ∃ h : MemLp (Z n) ∞ μ, ‖h.toLp (Z n)‖ ≤ A n :=
    exists_memLp_top_norm_le_of_ae_cap (hZm n) (hA n) (hZsmall n)
  choose hZ₂ hZ₂cap using hZtop
  have hStressBound (n : ℕ) : ∃ h : MemLp (S n) (4 / 3) μ, ‖h.toLp (S n)‖ ≤ B n := by
    obtain ⟨h, hb⟩ := exists_memLp_rootAffineStressIncrement_L2_fourThirds (μ := μ)
      (gInv n) hK (hmetric n) (W n) (Z n) (W₆ n) (Z₆ n) (Z₃ n)
      (hW₆ n) (hZ₂ n) (hZ₆ n) (hZ₃ n) (hWrep n) (hZ₂₃ n) (hZ₃₆ n) (S n) (hS n) (hSrep n)
    have hw : ‖(hW₆ n).toLp (W₆ n)‖ ≤ MW := by rw [Lp.norm_toLp]; exact hWcap n
    have hz : ‖(hZ₆ n).toLp (Z₆ n)‖ ≤ MZ := by rw [Lp.norm_toLp]; exact hZcap n
    have hSqrt := Real.sqrt_le_sqrt (mul_le_mul (hZ₂cap n) hz (norm_nonneg _) (hA n))
    have hSum := add_le_add (mul_le_mul_of_nonneg_left hw (by norm_num : (0 : ℝ) ≤ 2)) hz
    refine ⟨h, hb.trans ?_⟩
    exact mul_le_mul_of_nonneg_left (mul_le_mul hSqrt hSum (by positivity) (Real.sqrt_nonneg _)) hK
  choose hStress hSbound using hStressBound
  have hDivBound (n : ℕ) : ∃ h : MemLp (D n) (4 / 3) μ,
      ‖h.toLp (D n)‖ ≤ (L * (3 * (2 * Real.pi))) * ‖(hStress n).toLp (S n)‖ :=
    exists_memLp_affineBesselStressDivergence_time_norm_le le_rfl hL (G n) (S n) (hStress n)
      (hframe n) (hDm n)
  choose hDiv hDbound using hDivBound
  have hlim : Tendsto (fun n => (L * (3 * (2 * Real.pi))) * B n) atTop (𝓝 0) :=
    tendsto_terminal_rootStress_majorant_zero hqlim C MW MZ K L
  refine ⟨hStress, hDiv, hSbound, hDbound, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  exact squeeze_zero (fun n => norm_nonneg _) (fun n =>
    (hDbound n).trans (mul_le_mul_of_nonneg_left (hSbound n) (by positivity))) hlim

end NavierStokes
