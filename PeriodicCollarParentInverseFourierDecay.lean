import PeriodicCollarParentCenteredLift
import AffineAnnularTransport

open MeasureTheory
open scoped FourierTransform InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

private theorem norm_schwartz_fourierInv_le_integral_norm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (P : 𝓢(V, E)) (y : V) :
    ‖(𝓕⁻ P : 𝓢(V, E)) y‖ ≤ ∫ ξ : V, ‖P ξ‖ := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_))
  simp only [Circle.norm_smul]

private theorem norm_schwartz_fourierInv_iterate_lineDeriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (P : 𝓢(V, E)) (b y : V) (m : ℕ) :
    ‖(𝓕⁻ (((LineDeriv.lineDerivOp b : 𝓢(V, E) → 𝓢(V, E)))^[m] P) : 𝓢(V, E)) y‖ =
      ((2 * Real.pi) * |⟪y, b⟫_ℝ|) ^ m * ‖(𝓕⁻ P : 𝓢(V, E)) y‖ := by
  have hWeight : Function.HasTemperateGrowth (fun x : V => ⟪x, b⟫_ℝ) := by
    have he : (fun x : V => ⟪x, b⟫_ℝ) = (innerSL ℝ b : V →L[ℝ] ℝ) :=
      funext fun x => (real_inner_comm x b).symm
    rw [he]
    exact (innerSL ℝ b).hasTemperateGrowth
  have hC : ‖(2 : ℂ) * (Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    norm_num
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', SchwartzMap.fourierInv_lineDerivOp_eq]
    simp only [SchwartzMap.smul_apply, SchwartzMap.smulLeftCLM_apply_apply hWeight, norm_smul, norm_neg,
      Real.norm_eq_abs, hC]
    rw [ih, pow_succ]
    ring

set_option maxHeartbeats 2900000 in
/-- A uniform Fourier L¹ cap and a cap on the sixth directional
    derivatives give the Euclidean tail required by the centered periodic
    image payment. The estimate uses the physical cubical coordinate norm. -/
theorem norm_schwartz_fourierInv_physical_le_of_directional_derivatives
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (P : 𝓢(V, E)) {B : ℝ}
    (h₀ : (∫ ξ : V, ‖P ξ‖) ≤ B)
    (h₆ : ∀ i : Fin 3, let b := chart.symm (basis i)
      (∫ ξ : V, ‖(((LineDeriv.lineDerivOp b : 𝓢(V, E) → 𝓢(V, E))))^[(6 : ℕ)] P ξ‖) ≤
        (2 * Real.pi) ^ (6 : ℕ) * B) (x : Space) :
    ‖(𝓕⁻ P : 𝓢(V, E)) (chart.symm x)‖ ≤ (2 : ℝ) ^ (6 : ℕ) * B / (1 + ‖x‖) ^ (6 : ℕ) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3)) (fun i => |x i|) Finset.univ_nonempty
  have hxi : ‖x‖ = |x i| := le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
    (fun j => hi j (Finset.mem_univ _))) (norm_le_pi_norm x i)
  let b := chart.symm (basis i)
  have hci : ⟪chart.symm x, b⟫_ℝ = x i := by
    simp only [PiLp.inner_apply, b]
    change (∑ j : Fin 3, basis i j * x j) = _
    simp [basis, Pi.single_apply, ite_mul]
  have hb : ‖((𝓕⁻ ((((LineDeriv.lineDerivOp b : 𝓢(V, E) → 𝓢(V, E))))^[(6 : ℕ)] P)) : 𝓢(V, E)) (chart.symm x)‖ ≤
      (2 * Real.pi) ^ (6 : ℕ) * B := (norm_schwartz_fourierInv_le_integral_norm _ _).trans (h₆ i)
  rw [norm_schwartz_fourierInv_iterate_lineDeriv, hci, ← hxi, mul_pow, mul_assoc] at hb
  have hScaled := le_of_mul_le_mul_left hb (pow_pos (by positivity : 0 < 2 * Real.pi) _)
  exact le_two_pow_mul_div_one_add_pow_of_le 6 (norm_nonneg _) (norm_nonneg _)
    ((norm_schwartz_fourierInv_le_integral_norm _ _).trans h₀) hScaled

#print axioms norm_schwartz_fourierInv_physical_le_of_directional_derivatives

end NavierStokes
