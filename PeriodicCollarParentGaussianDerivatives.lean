import PeriodicGaussianWindow
import Mathlib.Analysis.Calculus.ContDiff.Bounds

open scoped ContDiff

namespace NavierStokes

/-- The real continuum Gaussian in the normalized annular frequency
    variables. -/
noncomputable def terminalFrequencyGaussian (x : Space) : ℝ :=
  Real.exp (-(∑ i : Fin 3, ((2 * Real.pi) * x i) ^ 2) / 2)

private noncomputable def terminalFrequencyGaussianCoordinate (i : Fin 3) (x : Space) : ℝ :=
  Real.exp (-((2 * Real.pi) * x i) ^ 2 / 2)

private theorem terminalFrequencyGaussian_eq_prod : terminalFrequencyGaussian =
    fun x => ∏ i : Fin 3, terminalFrequencyGaussianCoordinate i x := by
  funext x
  unfold terminalFrequencyGaussian terminalFrequencyGaussianCoordinate
  rw [← Real.exp_sum]
  congr 1
  rw [← Finset.sum_neg_distrib, Finset.sum_div]

private theorem contDiff_terminalFrequencyGaussianCoordinate (i : Fin 3) :
    ContDiff ℝ ∞ (terminalFrequencyGaussianCoordinate i) :=
  (((contDiff_const.mul (contDiff_apply ℝ ℝ i)).pow 2).neg.div_const 2).exp

theorem contDiff_terminalFrequencyGaussian : ContDiff ℝ ∞ terminalFrequencyGaussian := by
  rw [terminalFrequencyGaussian_eq_prod]
  simp only [Fin.prod_univ_three]
  exact ((contDiff_terminalFrequencyGaussianCoordinate 0).mul (contDiff_terminalFrequencyGaussianCoordinate 1)).mul
    (contDiff_terminalFrequencyGaussianCoordinate 2)

private theorem exists_norm_iteratedFDeriv_terminalFrequencyGaussianCoordinate_le (m N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ r ≤ m, ∀ (i : Fin 3) (x : Space),
      ‖iteratedFDeriv ℝ r (terminalFrequencyGaussianCoordinate i) x‖ ≤
        C / (1 + (2 * Real.pi) * |x i|) ^ N := by
  classical
  choose B hB hGaussian using fun r : ℕ => exists_abs_iteratedDeriv_exp_neg_sq_half_le r N
  let C := ∑ r ∈ Finset.range (m + 1), B r * (2 * Real.pi) ^ r
  refine ⟨C, Finset.sum_nonneg (fun r _ => by positivity [hB r]), ?_⟩
  intro r hr i x
  let L : Space →L[ℝ] ℝ := (2 * Real.pi) • ContinuousLinearMap.proj i
  let f (y : ℝ) := Real.exp (-y ^ 2 / 2)
  have hf : ContDiff ℝ ∞ f := ((contDiff_id.pow 2).neg.div_const 2).exp
  have hL : ‖L‖ ≤ 2 * Real.pi := by
    apply L.opNorm_le_bound (by positivity)
    intro y
    change ‖(2 * Real.pi) * y i‖ ≤ (2 * Real.pi) * ‖y‖
    rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm y i) (by positivity)
  have hEq : terminalFrequencyGaussianCoordinate i = f ∘ L := rfl
  rw [hEq, L.iteratedFDeriv_comp_right hf x (i := r) (by exact_mod_cast le_top)]
  refine ((iteratedFDeriv ℝ r f (L x)).norm_compContinuousLinearMap_le (fun _ => L)).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    Real.norm_eq_abs]
  have hAt := hGaussian r (L x)
  have hNorm : |L x| = (2 * Real.pi) * |x i| := by
    change |(2 * Real.pi) * x i| = _
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
  rw [hNorm] at hAt
  have hFact := pow_le_pow_left₀ (norm_nonneg L) hL r
  calc
    _ ≤ (B r / (1 + (2 * Real.pi) * |x i|) ^ N) * (2 * Real.pi) ^ r :=
      mul_le_mul hAt hFact (pow_nonneg (norm_nonneg L) _) (by positivity [hB r])
    _ = (B r * (2 * Real.pi) ^ r) / (1 + (2 * Real.pi) * |x i|) ^ N := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (Finset.single_le_sum (f := fun t : ℕ => B t * (2 * Real.pi) ^ t)
        (fun t _ => by positivity [hB t]) (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)))
      (by positivity)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4800000 in
/-- Every spatial derivative of the translated continuum Gaussian has
    polynomial decay in the normalized modulation displacement. -/
theorem exists_norm_iteratedFDeriv_terminalFrequencyGaussian_le (m N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (q x : Space),
      ‖iteratedFDeriv ℝ m (fun y => terminalFrequencyGaussian (y - q)) x‖ ≤
        C / (1 + (2 * Real.pi) * ‖x - q‖) ^ N := by
  classical
  obtain ⟨B, hB, hCoord⟩ := exists_norm_iteratedFDeriv_terminalFrequencyGaussianCoordinate_le m N
  let S := (Finset.univ : Finset (Fin 3)).sym m
  let C := (∑ p ∈ S, ((↑p : Multiset (Fin 3)).countPerms : ℝ)) * (B * B ^ (2 : ℕ))
  refine ⟨C, by dsimp only [C]; positivity, fun q x => ?_⟩
  rw [sub_eq_add_neg]
  change ‖iteratedFDeriv ℝ m (fun y => terminalFrequencyGaussian (y + -q)) x‖ ≤ _
  rw [iteratedFDeriv_comp_add_right]
  let y := x + -q
  obtain ⟨i, hi, hMax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3)) (fun i => |y i|) Finset.univ_nonempty
  have hNorm : ‖y‖ = |y i| := le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
    (fun j => hMax j (Finset.mem_univ _))) (norm_le_pi_norm y i)
  let T := (1 + (2 * Real.pi) * ‖y‖) ^ N
  have hT : 0 < T := by dsimp only [T]; positivity
  rw [terminalFrequencyGaussian_eq_prod]
  refine (norm_iteratedFDeriv_prod_le (u := (Finset.univ : Finset (Fin 3)))
    (fun i _ => contDiff_terminalFrequencyGaussianCoordinate i) (x := y) (n := m) (by exact_mod_cast le_top)).trans ?_
  change (∑ p ∈ S, _) ≤ C / T
  dsimp only [C]
  rw [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_le_sum fun p _ => ?_
  let U (j : Fin 3) := ‖iteratedFDeriv ℝ (Multiset.count j (↑p : Multiset (Fin 3)))
    (terminalFrequencyGaussianCoordinate j) y‖
  have hU (j : Fin 3) : U j ≤ B / (1 + (2 * Real.pi) * |y j|) ^ N :=
    hCoord _ ((Multiset.count_le_card _ _).trans_eq Sym.card_coe) j y
  have hU₀ (j : Fin 3) : U j ≤ B := (hU j).trans (div_le_self hB
    (one_le_pow₀ (by linarith only [mul_nonneg (by positivity : 0 ≤ 2 * Real.pi) (abs_nonneg (y j))])))
  have hEr : (∏ j ∈ (Finset.univ : Finset (Fin 3)).erase i, U j) ≤ B ^ (2 : ℕ) := by
    have hCard : ((Finset.univ : Finset (Fin 3)).erase i).card = 2 := by
      rw [Finset.card_erase_of_mem hi, Finset.card_univ, Fintype.card_fin]
    rw [← hCard, ← Finset.prod_const]
    exact Finset.prod_le_prod (fun j _ => norm_nonneg _) (fun j _ => hU₀ j)
  change ((↑p : Multiset (Fin 3)).countPerms : ℝ) * (∏ j : Fin 3, U j) ≤ _
  rw [← Finset.mul_prod_erase _ U hi, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hi' : U i ≤ B / T := by
    dsimp only [T]
    rw [hNorm]
    exact hU i
  exact (mul_le_mul hi' hEr (Finset.prod_nonneg fun _ _ => norm_nonneg _) (div_nonneg hB hT.le)).trans_eq (by ring)

#print axioms exists_norm_iteratedFDeriv_terminalFrequencyGaussian_le

end NavierStokes
