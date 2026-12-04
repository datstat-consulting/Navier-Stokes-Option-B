import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-!
# Registry remainder estimates

A summable envelope controls the tail of the registry independently of which
of its finitely many retained entries pass the saturation thresholds.
In FINAL_LASTPASS this is the tail estimate needed in addition to the finite
tolerance budget `eq:rec-diagonal-registry-tolerances`.
-/

open Filter
open scoped Topology

namespace NavierStokes

/-- Dyadic decay one power faster than the label count gives a summable
    envelope. This can be used when Gevrey bounds hold uniformly for the
    relevant coefficient family on the selected regular block. -/
theorem summable_registry_of_dyadic_bound {Label : ℕ → Type*} [∀ k, Fintype (Label k)]
    {a : ∀ k, Label k → ℝ} {A B : ℝ} {d : ℕ} (hA : 0 ≤ A)
    (hcount : ∀ k, (Fintype.card (Label k) : ℝ) ≤ B * (2 : ℝ) ^ (d * k))
    (hdecay : ∀ k j, |a k j| ≤ A * (2 : ℝ)⁻¹ ^ ((d + 1) * k)) :
    Summable (fun p : Σ k, Label k => |a p.1 p.2|) := by
  have hbin (k : ℕ) : (∑' j : Label k, |a k j|) ≤ (B * A) * (2 : ℝ)⁻¹ ^ k := by
    have hpow : (2 : ℝ) ^ (d * k) * (2 : ℝ)⁻¹ ^ ((d + 1) * k) = (2 : ℝ)⁻¹ ^ k := by
      rw [Nat.add_mul, one_mul, pow_add, ← mul_assoc, inv_pow, mul_inv_cancel₀ (by positivity), one_mul]
    rw [tsum_fintype]
    calc
      (∑ j : Label k, |a k j|) ≤ ∑ _ : Label k, A * (2 : ℝ)⁻¹ ^ ((d + 1) * k) :=
        Finset.sum_le_sum fun j _ => hdecay k j
      _ = (Fintype.card (Label k) : ℝ) * (A * (2 : ℝ)⁻¹ ^ ((d + 1) * k)) := by
        simp [nsmul_eq_mul]
      _ ≤ (B * (2 : ℝ) ^ (d * k)) * (A * (2 : ℝ)⁻¹ ^ ((d + 1) * k)) :=
        mul_le_mul_of_nonneg_right (hcount k) (by positivity)
      _ = (B * A) * (2 : ℝ)⁻¹ ^ k := by
        rw [← hpow]
        ring
  refine (summable_sigma_of_nonneg (fun p => abs_nonneg (a p.1 p.2))).mpr
    ⟨fun k => summable_of_hasFiniteSupport (Set.toFinite _), ?_⟩
  have hgeom := (summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).mul_left (B * A)
  exact hgeom.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => abs_nonneg _) hbin

/-- A uniform summable envelope is sufficient for choosing the finite registry
    and its tolerances before running the saturation queue. -/
theorem registry_remainder_small {bound : ℕ → ℝ} (hbound : Summable bound)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℕ → ℝ,
      (∀ j < N, |r j| ≤ δ) → (∀ j ≥ N, |r j| ≤ bound j) →
      Summable r ∧ (∑' j, |r j|) < ε := by
  have htend : Tendsto (fun N => ∑' j, bound (j + N)) atTop (𝓝 0) :=
    tendsto_sum_nat_add bound
  obtain ⟨N, hN⟩ := ((tendsto_order.mp htend).2 (ε / 2) (by positivity)).exists
  let δ := ε / (2 * ((N : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  refine ⟨N, δ, hδ, fun r hfront htail => ?_⟩
  have hbt : Summable fun j => bound (j + N) := (summable_nat_add_iff N).mpr hbound
  have hat : Summable fun j => |r (j + N)| :=
    hbt.of_nonneg_of_le (fun _ => abs_nonneg _) (fun j => htail _ (Nat.le_add_left _ _))
  have ha : Summable fun j => |r j| := (summable_nat_add_iff N).mp hat
  refine ⟨summable_norm_iff.mp (by simpa [Real.norm_eq_abs] using ha), ?_⟩
  have hf : (∑ j ∈ Finset.range N, |r j|) ≤ (N : ℝ) * δ := calc
    (∑ j ∈ Finset.range N, |r j|) ≤ ∑ _ ∈ Finset.range N, δ :=
      Finset.sum_le_sum fun j hj => hfront j (Finset.mem_range.mp hj)
    _ = _ := by simp [nsmul_eq_mul]
  have hd : (N : ℝ) * δ ≤ ε / 2 := by
    rw [show ε / 2 = ((N : ℝ) + 1) * δ by dsimp [δ]; field_simp]
    exact mul_le_mul_of_nonneg_right (by linarith) hδ.le
  have ht : (∑' j, |r (j + N)|) < ε / 2 :=
    (hat.tsum_le_tsum (fun j => htail _ (Nat.le_add_left _ _)) hbt).trans_lt hN
  rw [← ha.sum_add_tsum_nat_add N]
  linarith [hf.trans hd]

theorem finite_above_threshold_of_tendsto_zero {a : ℕ → ℝ} {δ : ℝ}
    (ha : Tendsto a atTop (𝓝 0)) (hδ : 0 < δ) : {j | δ ≤ a j}.Finite := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp ha).2 δ hδ)
  refine (Set.finite_le_nat N).subset fun j hj => ?_
  exact (lt_of_not_ge fun h => hj.not_gt (hN j h)).le

/-- Keep the actual insertion history of a finite saturation. A bounded
    rank that grows at each insertion bounds the length of the history. -/
theorem exists_finite_saturation_chain {State : Type*}
    (rank : State → ℕ) (limit : ℕ) (valid terminal : State → Prop) (step : State → State → Prop)
    (hbound : ∀ x, valid x → rank x ≤ limit)
    (hadvance : ∀ x, valid x → terminal x ∨ ∃ y, step x y ∧ valid y ∧ rank x < rank y)
    (initial : State) (hinit : valid initial) :
    ∃ history : List State,
      (initial :: history).IsChain step ∧
      (∀ x ∈ initial :: history, valid x) ∧
      terminal ((initial :: history).getLast (by simp)) ∧
      history.length ≤ limit - rank initial := by
  let result (x : State) := ∃ history : List State,
    (x :: history).IsChain step ∧ (∀ y ∈ x :: history, valid y) ∧
      terminal ((x :: history).getLast (by simp)) ∧ history.length ≤ limit - rank x
  have h (n : ℕ) : ∀ x, limit - rank x = n → valid x → result x := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hx hn
      rcases hadvance x hn with ht | ⟨y, hxy, hy, hlt⟩
      · exact ⟨[], by simp, by simpa, ht, by simp⟩
      · have hby := hbound y hy
        have hdecrease : limit - rank y < n := by omega
        obtain ⟨history, hchain, hvalid, hterminal, hlen⟩ :=
          ih (limit - rank y) hdecrease y rfl hy
        refine ⟨y :: history, List.isChain_cons_cons.mpr ⟨hxy, hchain⟩, ?_, ?_, ?_⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact hn
          · exact hvalid z hz'
        · simpa only [List.getLast_cons_cons] using hterminal
        · simp only [List.length_cons]
          omega
  exact h _ initial rfl hinit

/-- Decay of individual tests, even with a finite list above each positive
    threshold, does not imply that the omitted pairings are summable. -/
theorem vanishing_registry_can_have_divergent_remainder :
    ∃ a : ℕ → ℝ, (∀ j, 0 ≤ a j) ∧ Tendsto a atTop (𝓝 0) ∧
      ∀ S : Finset ℕ, ¬ Summable (fun j => if j ∈ S then 0 else a j) := by
  let a : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hns : ¬ Summable a := by
    exact fun h => Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp (by
      simpa [a, Nat.cast_add] using h))
  have ht : Tendsto a atTop (𝓝 0) := by
    have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    simpa [a, Function.comp_def, Nat.cast_add, one_div] using
      (tendsto_inv_atTop_zero.comp (hcast.comp (tendsto_add_atTop_nat 1)))
  refine ⟨a, fun j => by dsimp [a]; positivity, ht, ?_⟩
  intro S hs
  obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range S
  have hz (j : ℕ) : j + N ∉ S := fun h =>
    (Finset.mem_range.mp (hN h)).not_ge (Nat.le_add_left _ _)
  have : Summable (fun j => a (j + N)) := by
    have htail := (summable_nat_add_iff N).mpr hs
    simpa only [hz, if_false] using htail
  exact hns ((summable_nat_add_iff N).mp this)

end NavierStokes
