import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic

/-!
# Infinite rays of the stopped tree

This is the finite-branching step of structural classification. The PDE
argument must supply arbitrarily deep paths that avoid absorption.
-/

open Filter Set
open scoped NNReal Topology

namespace NavierStokes

inductive UnabsorbedPath {V : Type*} (child : V → V → Prop) (absorbed : V → Prop) :
    ℕ → V → Prop where
  | root {x : V} (hx : ¬ absorbed x) : UnabsorbedPath child absorbed 0 x
  | extend {n : ℕ} {x y : V} (hx : ¬ absorbed x) (hxy : child x y)
      (hy : UnabsorbedPath child absorbed n y) : UnabsorbedPath child absorbed (n + 1) x

theorem UnabsorbedPath.initial {V : Type*} {child : V → V → Prop} {absorbed : V → Prop}
    {n : ℕ} {x : V} (h : UnabsorbedPath child absorbed n x) : ¬ absorbed x := by
  cases h with
  | root hx => exact hx
  | extend hx _ _ => exact hx

theorem UnabsorbedPath.shorten {V : Type*} {child : V → V → Prop} {absorbed : V → Prop}
    {m : ℕ} {x : V} (h : UnabsorbedPath child absorbed m x) {n : ℕ} (hn : n ≤ m) :
    UnabsorbedPath child absorbed n x := by
  induction h generalizing n with
  | root hx =>
    have : n = 0 := Nat.eq_zero_of_le_zero hn
    subst n
    exact .root hx
  | @extend m x y hx hxy hp ih =>
    cases n with
    | zero => exact .root hx
    | succ n => exact .extend hx hxy (ih (Nat.le_of_succ_le_succ hn))

private theorem infinite_child_of_unabsorbed_paths {V : Type*} {child : V → V → Prop}
    {absorbed : V → Prop} {x : V} (hfin : {y | child x y}.Finite)
    (h : ∀ n, UnabsorbedPath child absorbed n x) :
    ∃ y, child x y ∧ ∀ n, UnabsorbedPath child absorbed n y := by
  classical
  by_contra! H
  have bad : ∀ y : {y | child x y}, ∃ n, ¬ UnabsorbedPath child absorbed n y :=
    fun y => H y y.property
  choose depth hdepth using bad
  letI : Fintype {y | child x y} := hfin.fintype
  let N := Finset.univ.sup depth
  have hlong := h (N + 1)
  cases hlong with
  | extend _ hxy hy =>
    let y' : {y | child x y} := ⟨_, hxy⟩
    exact hdepth y' (hy.shorten (Finset.le_sup (f := depth) (Finset.mem_univ y')))

/-- König extraction of a nonabsorbing ray, with no well-foundedness or
    countability assumption on the ambient vertex type. -/
theorem exists_unabsorbed_ray {V : Type*} {child : V → V → Prop} {absorbed : V → Prop}
    {root : V} (hfin : ∀ x, {y | child x y}.Finite)
    (hdepth : ∀ n, UnabsorbedPath child absorbed n root) :
    ∃ ray : ℕ → V, ray 0 = root ∧ (∀ n, child (ray n) (ray (n + 1))) ∧
      ∀ n, ¬ absorbed (ray n) := by
  let Infinite := {v : V | ∀ n, UnabsorbedPath child absorbed n v}
  have hstep (x : Infinite) : ∃ y : Infinite, child x.val y.val := by
    obtain ⟨y, hxy, hy⟩ := infinite_child_of_unabsorbed_paths (hfin x.val) x.property
    exact ⟨⟨y, hy⟩, hxy⟩
  choose next hnext using hstep
  let r : ℕ → Infinite := Nat.rec ⟨root, hdepth⟩ (fun _ x => next x)
  exact ⟨fun n => (r n).val, rfl, fun n => hnext (r n), fun n => ((r n).property 0).initial⟩

private theorem finite_of_separated_times {V : Type*} {s : Set V} {time : V → ℝ} {T δ : ℝ}
    (hδ : 0 < δ) (htime : ∀ v ∈ s, time v ∈ Icc 0 T)
    (hsep : ∀ v ∈ s, ∀ w ∈ s, v ≠ w → δ ≤ |time v - time w|) : s.Finite := by
  let bin (v : V) : ℤ := Int.floor (time v / δ)
  have hbins : bin '' s ⊆ Icc (Int.floor (0 / δ)) (Int.floor (T / δ)) := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨Int.floor_mono (div_le_div_of_nonneg_right (htime v hv).1 hδ.le),
      Int.floor_mono (div_le_div_of_nonneg_right (htime v hv).2 hδ.le)⟩
  refine ((finite_Icc _ _).subset hbins).of_finite_image ?_
  intro v hv w hw hbin
  by_contra hne
  have hclose₁ : time v / δ < time w / δ + 1 := calc
    _ < (bin v : ℝ) + 1 := Int.lt_floor_add_one _
    _ = (bin w : ℝ) + 1 := by rw [hbin]
    _ ≤ time w / δ + 1 := add_le_add (Int.floor_le _) le_rfl
  have hclose₂ : time w / δ < time v / δ + 1 := calc
    _ < (bin w : ℝ) + 1 := Int.lt_floor_add_one _
    _ = (bin v : ℝ) + 1 := by rw [hbin]
    _ ≤ time v / δ + 1 := add_le_add (Int.floor_le _) le_rfl
  have hclose : |time v / δ - time w / δ| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  rw [← sub_div, abs_div, abs_of_pos hδ, div_lt_iff₀ hδ, one_mul] at hclose
  exact (not_lt_of_ge (hsep v hv w hw hne)) hclose

/-- At a finite registry stage, positive hysteresis gaps and bounded variation rates permit
    only finitely many recorded upper hits. Each repeated label has a lower reset between hits. -/
theorem finite_of_hysteresis_hits {V Label : Type*} [Finite Label]
    {T : ℝ} {time : V → ℝ} {label : V → Label} {amplitude : Label → ℝ → ℝ}
    {lower upper : Label → ℝ} (L : Label → ℝ≥0)
    (hL : ∀ i, LipschitzOnWith (L i) (amplitude i) (Ico 0 T))
    (htime : ∀ v, time v ∈ Ico 0 T) (hgap : ∀ i, lower i < upper i)
    (hhit : ∀ v, upper (label v) ≤ amplitude (label v) (time v))
    (hreset : ∀ v w, v ≠ w → label v = label w →
      ∃ r ∈ Icc (min (time v) (time w)) (max (time v) (time w)), amplitude (label v) r ≤ lower (label v)) :
    (univ : Set V).Finite := by
  have hfinite (i : Label) : {v | label v = i}.Finite := by
    let δ := (upper i - lower i) / ((L i : ℝ) + 1)
    have hδ : 0 < δ := div_pos (sub_pos.mpr (hgap i)) (by positivity)
    refine finite_of_separated_times (time := time) (T := T) hδ
      (fun v _ => Ico_subset_Icc_self (htime v)) ?_
    intro v hv w hw hne
    change label v = i at hv
    change label w = i at hw
    obtain ⟨r, hr, hlo⟩ := hreset v w hne (hv.trans hw.symm)
    rw [hv] at hlo
    let b := max (time v) (time w)
    have hb : b ∈ Ico 0 T := ⟨(htime v).1.trans (le_max_left _ _), max_lt (htime v).2 (htime w).2⟩
    have hr' : r ∈ Ico 0 T := ⟨(le_min (htime v).1 (htime w).1).trans hr.1, hr.2.trans_lt hb.2⟩
    have hhi : upper i ≤ amplitude i b := by
      rcases le_total (time v) (time w) with yle | yle
      · simpa only [b, max_eq_right yle, hw] using hhit w
      · simpa only [b, max_eq_left yle, hv] using hhit v
    have hLip := (lipschitzOnWith_iff_dist_le_mul.mp (hL i)) b hb r hr'
    have hdiff : upper i - lower i ≤ (L i : ℝ) * (b - r) := calc
      _ ≤ amplitude i b - amplitude i r := sub_le_sub hhi hlo
      _ ≤ |amplitude i b - amplitude i r| := le_abs_self _
      _ ≤ _ := by
        have hbr₀ : 0 ≤ b - r := sub_nonneg.mpr hr.2
        simpa only [Real.dist_eq, abs_of_nonneg hbr₀] using hLip
    have hbr : b - r ≤ |time v - time w| := by
      calc
        _ ≤ b - min (time v) (time w) := sub_le_sub_left hr.1 b
        _ = _ := (max_sub_min_eq_abs _ _).trans (abs_sub_comm _ _)
    apply (div_le_iff₀ (by positivity : 0 < (L i : ℝ) + 1)).mpr
    calc
      _ ≤ (L i : ℝ) * (b - r) := hdiff
      _ ≤ (L i : ℝ) * |time v - time w| := mul_le_mul_of_nonneg_left hbr (by positivity)
      _ ≤ ((L i : ℝ) + 1) * |time v - time w| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ = _ := mul_comm _ _
  refine (finite_iUnion hfinite).subset ?_
  intro v _
  exact mem_iUnion.mpr ⟨label v, rfl⟩

/-- On a compact block, continuity and a lower reset separate repeated
    upper hits of each fixed label by a positive time gap. -/
theorem finite_of_continuous_hysteresis_hits {V Label : Type*} [Finite Label]
    {r s : ℝ} {time : V → ℝ} {label : V → Label} {amplitude : Label → ℝ → ℝ}
    {lower upper : Label → ℝ} (hcont : ∀ i, ContinuousOn (amplitude i) (Icc r s))
    (htime : ∀ v, time v ∈ Icc r s) (hgap : ∀ i, lower i < upper i)
    (hhit : ∀ v, upper (label v) ≤ amplitude (label v) (time v))
    (hreset : ∀ v w, v ≠ w → label v = label w →
      ∃ t ∈ Icc (min (time v) (time w)) (max (time v) (time w)), amplitude (label v) t ≤ lower (label v)) :
    (univ : Set V).Finite := by
  have hfinite (i : Label) : {v | label v = i}.Finite := by
    have hu := isCompact_Icc.uniformContinuousOn_of_continuous (hcont i)
    obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp hu (upper i - lower i) (sub_pos.mpr (hgap i))
    let shifted (v : V) := time v - r
    refine finite_of_separated_times (time := shifted) (T := s - r) hδ
      (fun v _ => ⟨sub_nonneg.mpr (htime v).1, sub_le_sub_right (htime v).2 _⟩) ?_
    intro v hv w hw hne
    change label v = i at hv
    change label w = i at hw
    obtain ⟨t, ht, hlo⟩ := hreset v w hne (hv.trans hw.symm)
    rw [hv] at hlo
    let b := max (time v) (time w)
    have hb : b ∈ Icc r s := ⟨(htime v).1.trans (le_max_left _ _), max_le (htime v).2 (htime w).2⟩
    have ht' : t ∈ Icc r s := ⟨(le_min (htime v).1 (htime w).1).trans ht.1, ht.2.trans hb.2⟩
    have hhi : upper i ≤ amplitude i b := by
      rcases le_total (time v) (time w) with h | h
      · simpa only [b, max_eq_right h, hw] using hhit w
      · simpa only [b, max_eq_left h, hv] using hhit v
    have hdist : |b - t| ≤ |time v - time w| := calc
      _ = b - t := abs_of_nonneg (sub_nonneg.mpr ht.2)
      _ ≤ b - min (time v) (time w) := sub_le_sub_left ht.1 b
      _ = _ := (max_sub_min_eq_abs _ _).trans (abs_sub_comm _ _)
    by_contra! hsmall
    have hsmall' : dist b t < δ := by
      rw [Real.dist_eq]
      apply hdist.trans_lt
      simpa only [shifted, sub_sub_sub_cancel_right] using hsmall
    have hdiff := hclose b hb t ht' hsmall'
    rw [Real.dist_eq] at hdiff
    linarith only [hhi, hlo, le_abs_self (amplitude i b - amplitude i t), hdiff]
  refine (finite_iUnion hfinite).subset ?_
  intro v _
  exact mem_iUnion.mpr ⟨label v, rfl⟩

theorem tendsto_frequency_of_finite_sublevels {V : Type*} (frequency : V → ℕ)
    (hfinite : ∀ Q, {v | frequency v ≤ Q}.Finite) {ray : ℕ → V} (hray : Function.Injective ray) :
    Tendsto (frequency ∘ ray) atTop atTop := by
  apply tendsto_atTop.2
  intro Q
  obtain ⟨N, hN⟩ := ((hfinite Q).preimage hray.injOn).bddAbove
  filter_upwards [eventually_ge_atTop (N + 1)] with n hn
  apply le_of_not_ge
  intro hsmall
  have hn' : n ≤ N := hN (show n ∈ ray ⁻¹' {v | frequency v ≤ Q} from hsmall)
  omega

theorem tendsto_eventTime_of_finite_prefixes {V : Type*} {T : ℝ} (time : V → ℝ)
    (hT : ∀ v, time v < T) (hfinite : ∀ b < T, {v | time v ≤ b}.Finite)
    {ray : ℕ → V} (hray : Function.Injective ray) : Tendsto (time ∘ ray) atTop (𝓝 T) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    obtain ⟨N, hN⟩ := ((hfinite b hb).preimage hray.injOn).bddAbove
    filter_upwards [eventually_ge_atTop (N + 1)] with n hn
    apply lt_of_not_ge
    intro hsmall
    have hn' : n ≤ N := hN (show n ∈ ray ⁻¹' {v | time v ≤ b} from hsmall)
    omega
  · intro b hb
    exact Filter.Eventually.of_forall fun n => (hT (ray n)).trans hb

end NavierStokes
