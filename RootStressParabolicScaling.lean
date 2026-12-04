import RootForceHomogeneousScaling
import Mathlib.Tactic.FieldSimp

open MeasureTheory

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "vol" => (volume : Measure V)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The stress whose divergence scales as a parabolic momentum force. -/
def rootStressParabolicScale (q : ℝ) (S : ℝ → V → F) (t : ℝ) (x : V) : F :=
  q ^ 2 • S (q ^ 2 * t) (q • x)

noncomputable def rootStressL1TimeDensity (S : ℝ → V → F) (t : ℝ) : ℝ :=
  (∫ x : V, ‖S t x‖) ^ (4 / 3 : ℝ)

/-- The mixed (L^{4/3}_tL^1_x) stress size scales by (q^{-5/2}). -/
theorem rootStressL1TimeDensity_scale
    {q : ℝ} (hq : 0 < q) (S : ℝ → V → F)
    (hS : ∀ t, Integrable (S t) vol)
    (hT : Integrable (rootStressL1TimeDensity S) volume) :
    (∀ t, Integrable (rootStressParabolicScale q S t) vol) ∧
    Integrable (rootStressL1TimeDensity (rootStressParabolicScale q S)) volume ∧
    (∫ t : ℝ, rootStressL1TimeDensity (rootStressParabolicScale q S) t) ^ (3 / 4 : ℝ) =
      q ^ (-5 / 2 : ℝ) * (∫ t : ℝ, rootStressL1TimeDensity S t) ^ (3 / 4 : ℝ) := by
  let J := rootStressL1TimeDensity S
  have hpoint (t : ℝ) : rootStressL1TimeDensity (rootStressParabolicScale q S) t =
      q ^ (-4 / 3 : ℝ) * J (q ^ 2 • t) := by
    have hspace : (∫ x : V, ‖rootStressParabolicScale q S t x‖) =
        q⁻¹ * ∫ x : V, ‖S (q ^ 2 * t) x‖ := by
      simp only [rootStressParabolicScale, norm_smul, Real.norm_of_nonneg (sq_nonneg q)]
      rw [integral_const_mul, (volume : Measure V).integral_comp_smul_of_nonneg
        (fun x => ‖S (q ^ 2 * t) x‖) q (hR := hq.le),
        show Module.finrank ℝ V = 3 by simp [finrank_euclideanSpace], smul_eq_mul, ← mul_assoc]
      congr 1
      field_simp [hq.ne']
    unfold rootStressL1TimeDensity
    rw [hspace, Real.mul_rpow (inv_nonneg.mpr hq.le) (integral_nonneg fun _ => norm_nonneg _),
      show q⁻¹ = q ^ (-1 : ℝ) by rw [Real.rpow_neg hq.le, Real.rpow_one],
      ← Real.rpow_mul hq.le, show (-1 : ℝ) * (4 / 3) = -4 / 3 by norm_num]
    rfl
  refine ⟨fun t => ((hS (q ^ 2 * t)).comp_smul hq.ne').smul (q ^ 2), ?_, ?_⟩
  · rw [funext hpoint]
    exact (hT.comp_smul (pow_ne_zero 2 hq.ne')).const_mul (q ^ (-4 / 3 : ℝ))
  · simp only [hpoint]
    rw [integral_const_mul, (volume : Measure ℝ).integral_comp_smul_of_nonneg J (q ^ 2)
      (hR := sq_nonneg q), Module.finrank_self, pow_one, smul_eq_mul, ← mul_assoc,
      ← Real.rpow_natCast, ← Real.rpow_neg hq.le, ← Real.rpow_add hq]
    have hJ : 0 ≤ ∫ t : ℝ, J t :=
      integral_nonneg fun t => Real.rpow_nonneg (integral_nonneg fun _ => norm_nonneg _) _
    rw [Real.mul_rpow (Real.rpow_nonneg hq.le _) hJ, ← Real.rpow_mul hq.le,
      show (-4 / 3 + -((2 : ℕ) : ℝ)) * (3 / 4) = (-5 / 2 : ℝ) by norm_num]

end NavierStokes
