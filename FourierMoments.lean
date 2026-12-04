import GalerkinWeightedMass
import Mathlib.Analysis.PSeries

/-!
# Dominated Fourier series from uniform polynomial moments

The reciprocal sixth weight is summable on the three-dimensional frequency
lattice. A uniform higher moment therefore supplies a single summable
majorant for each lower weighted coefficient, independent of time.
-/

namespace NavierStokes

theorem waveWeight_pos (p : ℕ) (k : WaveVector) : 0 < waveWeight p k :=
  pow_pos (add_pos_of_pos_of_nonneg zero_lt_one (waveSize_nonneg k)) _

theorem waveWeight_add_exponent (p q : ℕ) (k : WaveVector) :
    waveWeight (p + q) k = waveWeight p k * waveWeight q k := pow_add _ _ _

private theorem summable_mul_pair {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf : Summable f) (hg : Summable g) (hnf : 0 ≤ f) (hng : 0 ≤ g) :
    Summable (fun z : α × β => f z.1 * g z.2) := by
  apply (summable_prod_of_nonneg fun z => mul_nonneg (hnf z.1) (hng z.2)).mpr
  refine ⟨fun x => hg.mul_left (f x), ?_⟩
  simpa only [hg.tsum_mul_left] using hf.mul_right (∑' y, g y)

private theorem summable_prod_fin {g : ℤ → ℝ} (hg : Summable g) (hng : 0 ≤ g) (n : ℕ) :
    Summable (fun k : Fin n → ℤ => ∏ i, g (k i)) := by
  induction n with
  | zero =>
    letI : Unique (Fin 0 → ℤ) := ⟨⟨fun i => Fin.elim0 i⟩, fun f => funext fun i => Fin.elim0 i⟩
    exact (hasSum_fintype _).summable
  | succ n ih =>
    apply (Fin.consEquiv (fun _ : Fin (n + 1) => ℤ)).summable_iff.mp
    simpa only [Function.comp_apply, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ] using summable_mul_pair hg ih hng (fun k => Finset.prod_nonneg fun i _ => hng (k i))

private theorem summable_inv_sq_add_abs : Summable (fun n : ℤ => ((1 + |(n : ℝ)|) ^ 2)⁻¹) := by
  have hn := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).mpr
    ((Real.summable_one_div_nat_pow (p := 2)).mpr (by decide))
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor
  · convert hn using 1
    funext n
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n), inv_eq_one_div, Nat.cast_add,
      Nat.cast_one, add_comm 1]
  · convert hn using 1
    funext n
    rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg n), inv_eq_one_div,
      Nat.cast_add, Nat.cast_one, add_comm 1]

theorem summable_inv_waveWeight_six : Summable (fun k : WaveVector => (waveWeight 6 k)⁻¹) := by
  have hg : Summable (fun k : WaveVector => ∏ i : Fin 3, ((1 + |(k i : ℝ)|) ^ 2)⁻¹) :=
    summable_prod_fin summable_inv_sq_add_abs (fun _ => by positivity) 3
  refine hg.of_nonneg_of_le (fun k => inv_nonneg.mpr (waveWeight_nonneg 6 k)) (fun k => ?_)
  rw [Finset.prod_inv_distrib, inv_eq_one_div, inv_eq_one_div]
  apply one_div_le_one_div_of_le (Finset.prod_pos fun i _ => by positivity)
  calc
    _ ≤ ∏ _i : Fin 3, (1 + waveSize k) ^ 2 := by
      apply Finset.prod_le_prod (fun _ _ => sq_nonneg _)
      intro i _
      apply pow_le_pow_left₀ (by positivity) _ 2
      have hi : |(k i : ℝ)| ≤ waveSize k :=
        Finset.single_le_sum (fun j _ => abs_nonneg (k j : ℝ)) (Finset.mem_univ i)
      exact add_le_add le_rfl hi
    _ = waveWeight 6 k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]; rfl

/-- A uniform moment six orders higher gives a summable uniform majorant. -/
theorem exists_summable_waveWeight_majorant {J E : Type*} [NormedAddCommGroup E]
    (v : J → WaveVector → E) (p : ℕ) {K : ℝ}
    (h : ∀ t, Summable (fun k => waveWeight (p + 6) k * ‖v t k‖) ∧
      (∑' k, waveWeight (p + 6) k * ‖v t k‖) ≤ K) :
    ∃ g : WaveVector → ℝ, Summable g ∧ ∀ t k, waveWeight p k * ‖v t k‖ ≤ g k := by
  refine ⟨fun k => K * (waveWeight 6 k)⁻¹, summable_inv_waveWeight_six.mul_left K, fun t k => ?_⟩
  change waveWeight p k * ‖v t k‖ ≤ K * (waveWeight 6 k)⁻¹
  rw [← div_eq_mul_inv, le_div_iff₀ (waveWeight_pos 6 k)]
  calc
    _ = waveWeight (p + 6) k * ‖v t k‖ := by rw [waveWeight_add_exponent]; ring
    _ ≤ (∑' l, waveWeight (p + 6) l * ‖v t l‖) :=
      (h t).1.le_tsum k (fun l _ => mul_nonneg (waveWeight_nonneg _ l) (norm_nonneg _))
    _ ≤ _ := (h t).2

end NavierStokes
