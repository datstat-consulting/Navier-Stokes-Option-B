import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter MeasureTheory Set
open scoped ENNReal

namespace NavierStokes

/-- A normalized child interval of length at most `Ct` has root-time
    measure at most `Ct / q²` under the inverse parabolic clock. -/
theorem rootTimeMeasure_childIcc_le {q a b Ct origin : ℝ} (hq : 0 < q)
    (hab : a ≤ b) (hlen : b - a ≤ Ct) :
    (((volume : Measure ℝ).restrict (Icc (origin + a / q ^ 2) (origin + b / q ^ 2)))
      Set.univ).toReal ≤ Ct / q ^ 2 := by
  rw [Measure.restrict_apply_univ, Real.volume_Icc, ENNReal.toReal_ofReal]
  · rw [show origin + b / q ^ 2 - (origin + a / q ^ 2) = (b - a) / q ^ 2 by ring]
    exact div_le_div_of_nonneg_right hlen (pow_nonneg hq.le 2)
  · exact sub_nonneg.mpr (add_le_add le_rfl (div_le_div_of_nonneg_right hab (pow_nonneg hq.le 2)))

private theorem childFloor_negativeBesselWeight_le {s c q r : ℝ} (hs : 0 ≤ s)
    (hc : 0 < c) (hq : 0 < q) (hr : c * q ≤ r) :
    (1 + r ^ 2) ^ (-s / 2) ≤ c ^ (-s) * q ^ (-s) := by
  have hcq : 0 < c * q := mul_pos hc hq
  have hbase : (c * q) ^ 2 ≤ 1 + r ^ 2 := by
    have hsq := pow_le_pow_left₀ hcq.le hr 2
    linarith
  calc
    _ ≤ ((c * q) ^ 2) ^ (-s / 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hbase (by linarith)
    _ = _ := by
      rw [← Real.rpow_natCast (c * q) 2, ← Real.rpow_mul hcq.le,
        show (↑(2 : ℕ) : ℝ) * (-s / 2) = -s by ring, Real.mul_rpow hc.le hq.le]

/-- The negative Bessel norm on the active child window has factor `q⁻ˢ`.
    The activation contribution uses the `q⁻¹` snapshot mass, `q⁻²` window
    measure, and `q⁴` Taylor constants. The input derivative contribution
    remains as its phase integral divided by `q`. -/
theorem norm_toLp_rootCollarDerivative_le_childScale
    {E : Type*} [NormedAddCommGroup E] {μ : Measure ℝ} [IsFiniteMeasure μ]
    {s c q r Ct Cm CL L : ℝ} (hs : 0 ≤ s) (hc : 0 < c) (hq : 0 < q) (hr : c * q ≤ r)
    (hCt : 0 ≤ Ct) (hCm : 0 ≤ Cm) (hCL : 0 ≤ CL) (hL₀ : 0 ≤ L) (hL : L ≤ CL * q ^ 4)
    (hμ : (μ Set.univ).toReal ≤ Ct / q ^ 2)
    {T : ℝ → E} (hT : MemLp T (4 / 3) μ) (Mv Ω : ℝ → ℝ)
    (hMv₀ : ∀ᵐ t ∂μ, 0 ≤ Mv t) (hΩ₀ : ∀ᵐ t ∂μ, 0 ≤ Ω t) (hΩ : Integrable Ω μ)
    (hΩbound : ∀ᵐ t ∂μ, Ω t ≤ Cm / q)
    (hbound : ‖hT.toLp T‖ ≤ (1 + r ^ 2) ^ (-s / 2) *
      Real.sqrt (2 * ((∫ t, Mv t ∂μ) + 4 * L * (∫ t, Ω t ∂μ))) *
      (μ Set.univ).toReal ^ (1 / 4 : ℝ)) :
    ‖hT.toLp T‖ ≤ c ^ (-s) * q ^ (-s) *
      Real.sqrt (2 * ((∫ t, Mv t ∂μ) / q + 4 * CL * Cm * Ct)) * Ct ^ (1 / 4 : ℝ) := by
  let m := (μ Set.univ).toReal
  let A := ∫ t, Mv t ∂μ
  let B := ∫ t, Ω t ∂μ
  have hA : 0 ≤ A := integral_nonneg_of_ae hMv₀
  have hB : 0 ≤ B := integral_nonneg_of_ae hΩ₀
  have hBcap : B ≤ Cm * Ct / q ^ 3 := by
    calc
      B ≤ ∫ _ : ℝ, Cm / q ∂μ := integral_mono_ae hΩ (integrable_const _) hΩbound
      _ = (Cm / q) * m := by rw [integral_const, smul_eq_mul, mul_comm]; rfl
      _ ≤ (Cm / q) * (Ct / q ^ 2) := mul_le_mul_of_nonneg_left hμ (div_nonneg hCm hq.le)
      _ = Cm * Ct / q ^ 3 := by field_simp [hq.ne']
  have hLB : L * B ≤ (CL * Cm * Ct) * q := by
    calc
      _ ≤ (CL * q ^ 4) * (Cm * Ct / q ^ 3) := mul_le_mul hL hBcap hB (by positivity)
      _ = _ := by field_simp [hq.ne']
  let D := 2 * (A / q + 4 * CL * Cm * Ct)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hener : 2 * (A + 4 * L * B) ≤ q * D := by
    calc
      _ ≤ 2 * (A + 4 * ((CL * Cm * Ct) * q)) := by linarith
      _ = _ := by dsimp only [D]; field_simp [hq.ne']
  have htime : m ^ (1 / 4 : ℝ) ≤ Ct ^ (1 / 4 : ℝ) * q ^ (-(1 / 2) : ℝ) := by
    calc
      _ ≤ (Ct / q ^ 2) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow ENNReal.toReal_nonneg hμ (by norm_num)
      _ = _ := by
        rw [Real.div_rpow hCt (sq_nonneg q), ← Real.rpow_natCast q 2, ← Real.rpow_mul hq.le,
          show (↑(2 : ℕ) : ℝ) * (1 / 4) = 1 / 2 by norm_num,
          Real.rpow_neg hq.le, div_eq_mul_inv]
  have hcancel : Real.sqrt q * q ^ (-(1 / 2) : ℝ) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hq]
    norm_num
  calc
    ‖hT.toLp T‖ ≤ (1 + r ^ 2) ^ (-s / 2) * Real.sqrt (2 * (A + 4 * L * B)) * m ^ (1 / 4 : ℝ) := hbound
    _ ≤ (c ^ (-s) * q ^ (-s)) * Real.sqrt (q * D) * (Ct ^ (1 / 4 : ℝ) * q ^ (-(1 / 2) : ℝ)) := by
      gcongr
      exact childFloor_negativeBesselWeight_le hs hc hq hr
    _ = _ := by
      change (c ^ (-s) * q ^ (-s)) * Real.sqrt (q * D) * (Ct ^ (1 / 4 : ℝ) * q ^ (-(1 / 2) : ℝ)) =
        (c ^ (-s) * q ^ (-s)) * Real.sqrt D * Ct ^ (1 / 4 : ℝ)
      rw [Real.sqrt_mul hq.le]
      calc
        _ = (c ^ (-s) * q ^ (-s)) * Real.sqrt D * Ct ^ (1 / 4 : ℝ) *
            (Real.sqrt q * q ^ (-(1 / 2) : ℝ)) := by ring
        _ = _ := by rw [hcancel, mul_one]

end NavierStokes
