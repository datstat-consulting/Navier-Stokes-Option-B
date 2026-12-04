import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic

/-!
# Compact ancient-orbit energy rigidity

This is the compactness and dissipation step of the manuscript's ancient
rigidity theorem, including the time-dependent metric energy case. The
application must identify the dissipation of the limiting PDE and its zero set.
-/

open Filter MeasureTheory Set

namespace NavierStokes

theorem ancient_zero_of_compact_energy {E : Type*} [NormedAddCommGroup E]
    {u : ℝ → E} {energy : ℝ → ℝ} {dissipation : E → ℝ} {a c C B : ℝ}
    (ha : 0 < a) (hc : 0 < c)
    (hcompact : IsCompact (closure (u '' Iic 0)))
    (hlsc : LowerSemicontinuous dissipation)
    (hnonneg : ∀ x, 0 ≤ dissipation x)
    (hzero : ∀ x, dissipation x = 0 → x = 0)
    (henergy : ∀ t ≤ 0, c * ‖u t‖ ^ 2 ≤ energy t ∧ energy t ≤ C * ‖u t‖ ^ 2 ∧ energy t ≤ B)
    (hint : ∀ s t : ℝ, s ≤ t → t ≤ 0 → IntervalIntegrable (dissipation ∘ u) volume s t)
    (hbalance : ∀ s t : ℝ, s ≤ t → t ≤ 0 →
      energy t + a * (∫ r in s..t, dissipation (u r)) ≤ energy s) :
    ∀ t ≤ 0, u t = 0 := by
  intro t ht
  by_contra hne
  have hEt : 0 < energy t :=
    (mul_pos hc (pow_pos (norm_pos_iff.mpr hne) _)).trans_le (henergy t ht).1
  let K := closure (u '' Iic 0) ∩ {x | energy t ≤ C * ‖x‖ ^ 2}
  have hK : IsCompact K := hcompact.inter_right
    (isClosed_le continuous_const (continuous_const.mul (continuous_norm.pow 2)))
  have hKu (s : ℝ) (hs : s ≤ t) : u s ∈ K := by
    have h₀ : 0 ≤ ∫ r in s..t, dissipation (u r) :=
      intervalIntegral.integral_nonneg hs fun r _ => hnonneg (u r)
    have hEs : energy t ≤ energy s :=
      (le_add_of_nonneg_right (mul_nonneg ha.le h₀)).trans (hbalance s t hs ht)
    exact ⟨subset_closure ⟨s, hs.trans ht, rfl⟩, hEs.trans (henergy s (hs.trans ht)).2.1⟩
  obtain ⟨x, hx, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn
    ⟨u t, hKu t le_rfl⟩ hK (hlsc.lowerSemicontinuousOn K)
  have hd : 0 < dissipation x := by
    apply lt_of_le_of_ne (hnonneg x)
    intro hd
    have hxne : x ≠ 0 := by
      intro h
      have hm := hx.2
      change energy t ≤ C * ‖x‖ ^ 2 at hm
      rw [h] at hm
      exact hEt.not_ge (by simpa using hm)
    exact hxne (hzero x hd.symm)
  have hab : 0 < a * dissipation x := mul_pos ha hd
  obtain ⟨N, hN⟩ := exists_nat_gt (B / (a * dissipation x))
  let s := t - (N : ℝ)
  have hs : s ≤ t := sub_le_self _ (Nat.cast_nonneg _)
  have hlong : B < a * dissipation x * (N : ℝ) := by
    simpa [mul_comm] using (div_lt_iff₀ hab).mp hN
  have hlower : dissipation x * (N : ℝ) ≤ ∫ r in s..t, dissipation (u r) := by
    have hint' : IntervalIntegrable (fun r => dissipation (u r)) volume s t := hint s t hs ht
    have hconst : IntervalIntegrable (fun _ => dissipation x) volume s t :=
      intervalIntegrable_const (hc := enorm_ne_top)
    have H := intervalIntegral.integral_mono_on hs hconst hint' fun r hr =>
      isMinOn_iff.mp hmin _ (hKu r hr.2)
    simpa [s, intervalIntegral.integral_const, mul_comm] using H
  have hb := hbalance s t hs ht
  have hbudget := (henergy s (hs.trans ht)).2.2
  have hspent := mul_le_mul_of_nonneg_left hlower ha.le
  rw [← mul_assoc] at hspent
  linarith

/-- The gradient can be represented by continuous linear tests, as in the
    weak integration-by-parts argument. Taking a bounded supremum of their
    squares gives a lower semicontinuous dissipation even at rough snapshots. -/
theorem ancient_zero_of_separating_tests_on_strips {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nonempty ι]
    {u : ℝ → E} {energy dissipation : ℝ → ℝ} {a c C B : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hu : Measurable u)
    (hcompact : IsCompact (closure (u '' Iic 0)))
    (test : ι → E →L[ℝ] ℝ) (hsep : ∀ x, (∀ i, test i x = 0) → x = 0)
    (htest : ∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ᵐ r ∂volume.restrict (Ioc s t),
      ∀ i, (test i (u r)) ^ 2 ≤ dissipation r)
    (henergy : ∀ t ≤ 0, c * ‖u t‖ ^ 2 ≤ energy t ∧ energy t ≤ C * ‖u t‖ ^ 2 ∧ energy t ≤ B)
    (hint : ∀ s t : ℝ, s ≤ t → t ≤ 0 → IntervalIntegrable dissipation volume s t)
    (hbalance : ∀ s t : ℝ, s ≤ t → t ≤ 0 →
      energy t + a * (∫ r in s..t, dissipation r) ≤ energy s) :
    ∀ t ≤ 0, u t = 0 := by
  let D (x : E) := ⨆ i, min 1 ((test i x) ^ 2)
  have hDbd (x : E) : BddAbove (range fun i => min 1 ((test i x) ^ 2)) := by
    exact ⟨1, fun _ ⟨_, hi⟩ => hi ▸ min_le_left _ _⟩
  have hlsc : LowerSemicontinuous D := lowerSemicontinuous_ciSup hDbd fun i =>
    (continuous_const.min ((test i).continuous.pow 2)).lowerSemicontinuous
  have hDnonneg (x : E) : 0 ≤ D x := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact (le_min zero_le_one (sq_nonneg (test i x))).trans (le_ciSup (hDbd x) i)
  have hDupper (x : E) : D x ≤ 1 := ciSup_le fun _ => min_le_left _ _
  have hDzero (x : E) (hx : D x = 0) : x = 0 := by
    apply hsep x
    intro i
    by_contra hi
    have hpos : 0 < min 1 ((test i x) ^ 2) := lt_min zero_lt_one (sq_pos_of_ne_zero hi)
    exact hpos.not_ge (hx ▸ le_ciSup (hDbd x) i)
  have hmeas : Measurable (D ∘ u) := hlsc.measurable.comp hu
  have hDint (s t : ℝ) : IntervalIntegrable (D ∘ u) volume s t := by
    rw [intervalIntegrable_iff]
    exact volume.integrableOn_of_bounded (measure_Ioc_lt_top.ne) hmeas.aestronglyMeasurable
      (Eventually.of_forall fun r => by simpa [Real.norm_of_nonneg (hDnonneg (u r))] using hDupper (u r))
  apply ancient_zero_of_compact_energy ha hc hcompact hlsc hDnonneg hDzero henergy
    (fun s t _ _ => hDint s t)
  intro s t hs ht
  have hle : (∫ r in s..t, D (u r)) ≤ ∫ r in s..t, dissipation r := by
    rw [intervalIntegral.integral_of_le hs, intervalIntegral.integral_of_le hs]
    have hDintegrable := (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).mp (hDint s t)
    have hdIntegrable := (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).mp (hint s t hs ht)
    exact integral_mono_ae hDintegrable hdIntegrable
      ((htest s t hs ht).mono fun r hr => ciSup_le fun i => (min_le_right _ _).trans (hr i))
  calc
    energy t + a * (∫ r in s..t, D (u r)) ≤
        energy t + a * (∫ r in s..t, dissipation r) := by gcongr
    _ ≤ energy s := hbalance s t hs ht

/-- Globally valid gradient-test bounds restrict to each ancient time strip. -/
theorem ancient_zero_of_separating_tests {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nonempty ι]
    {u : ℝ → E} {energy dissipation : ℝ → ℝ} {a c C B : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hu : Measurable u)
    (hcompact : IsCompact (closure (u '' Iic 0)))
    (test : ι → E →L[ℝ] ℝ) (hsep : ∀ x, (∀ i, test i x = 0) → x = 0)
    (htest : ∀ᵐ t ∂volume, ∀ i, (test i (u t)) ^ 2 ≤ dissipation t)
    (henergy : ∀ t ≤ 0, c * ‖u t‖ ^ 2 ≤ energy t ∧ energy t ≤ C * ‖u t‖ ^ 2 ∧ energy t ≤ B)
    (hint : ∀ s t : ℝ, s ≤ t → t ≤ 0 → IntervalIntegrable dissipation volume s t)
    (hbalance : ∀ s t : ℝ, s ≤ t → t ≤ 0 →
      energy t + a * (∫ r in s..t, dissipation r) ≤ energy s) :
    ∀ t ≤ 0, u t = 0 :=
  ancient_zero_of_separating_tests_on_strips ha hc hu hcompact test hsep
    (fun _ _ _ _ => ae_restrict_of_ae htest) henergy hint hbalance

end NavierStokes
