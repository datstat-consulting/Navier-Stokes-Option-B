import RootHalfScaleShellOccupation
import RootTerminalChildScale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter
open scoped Topology

namespace NavierStokes

/-- The normalized source tolerance at the first row controls its work at
    any future-minimum relative scale. -/
theorem tendsto_rootInitialEnergyWork_weightedSource
    {q ε : ℕ → ℝ} {root : ℕ → ℕ} (hq : ∀ n, 1 ≤ q n)
    (hε : ∀ j, 0 ≤ ε j) (hεsum : Summable ε) (hroot : Tendsto root atTop atTop) :
    Tendsto (fun n => ε (root n) * (q n) ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => mul_nonneg (hε _) (Real.rpow_nonneg (zero_le_one.trans (hq n)) _))
    (fun n => ?_) (hεsum.tendsto_atTop_zero.comp hroot)
  have hq' : 0 < q n := zero_lt_one.trans_le (hq n)
  have hhalf : (q n) ^ (-(1 / 2) : ℝ) ≤ 1 := by
    have h := rootHalfScaleWeight_eq_sqrt_ratio (base := 1) (q := q n) zero_lt_one hq'
    rw [div_one, Real.sqrt_one] at h
    rw [h]
    exact (div_le_one₀ (Real.sqrt_pos.2 hq')).mpr
      (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (hq n))
  exact mul_le_of_le_one_right (hε _) hhalf

/-- A uniformly bounded child source contributes vanishing terminal work
    when its relative scale diverges. -/
theorem tendsto_rootTerminalEnergyWork_weightedSource
    {q E : ℕ → ℝ} {M : ℝ} (hq : ∀ n, 1 ≤ q n)
    (hscale : Tendsto q atTop atTop) (hE₀ : ∀ n, 0 ≤ E n) (hE : ∀ n, E n ≤ M) :
    Tendsto (fun n => E n * (q n) ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) := by
  have hhalf := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hscale
  have hlimit : Tendsto (fun n => M * (q n) ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hhalf.const_mul M
  have hn (n : ℕ) : 0 ≤ (q n) ^ (-(1 / 2) : ℝ) :=
    Real.rpow_nonneg (zero_le_one.trans (hq n)) _
  exact squeeze_zero (fun n => mul_nonneg (hE₀ n) (hn n))
    (fun n => mul_le_mul_of_nonneg_right (hE n) (hn n)) hlimit

/-- The least uninserted original child selected after the chronological
    prefix has vanishing terminal energy scale for a bounded source class. -/
theorem exists_root_first_uninserted_child_with_vanishing_energyScale
    {scale : ℕ → ℝ} (hscale : Tendsto scale atTop atTop) (hscale₀ : ∀ j, 0 < scale j)
    (root stage : ℕ → ℕ) (active : ℕ → ℕ → Prop) (inserted : ℕ → ℕ → Finset ℕ)
    (hPrefix : ∀ k N j, root k ≤ j → j < N → active k j → j ∈ inserted k N)
    (hMissing : ∀ k N, root k ≤ N → ∃ j, root k ≤ j ∧ active k j ∧ j ∉ inserted k N) :
    ∃ terminal child : ℕ → ℕ, StrictMono terminal ∧
      (∀ k, root k ≤ terminal k ∧ stage k ≤ terminal k) ∧
      (∀ k, terminal k ≤ child k ∧ active k (child k) ∧ child k ∉ inserted k (terminal k) ∧
        ∀ j, root k ≤ j → active k j → j ∉ inserted k (terminal k) → child k ≤ j) ∧
      ∀ {E : ℕ → ℝ} {M : ℝ}, (∀ n, 0 ≤ E n) → (∀ n, E n ≤ M) →
        Tendsto (fun n => E n * (scale (child n) / scale (root n)) ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) := by
  obtain ⟨terminal, child, hMono, hRoot, hStage, hChild, hRatio, hlarge⟩ :=
    exists_root_terminal_depths_and_first_uninserted_child hscale hscale₀ root stage active inserted hPrefix hMissing
  refine ⟨terminal, child, hMono, fun k => ⟨hRoot k, hStage k⟩, hChild, ?_⟩
  intro E M hE₀ hE
  exact tendsto_rootTerminalEnergyWork_weightedSource (fun n =>
    (le_add_of_nonneg_left (Nat.cast_nonneg n)).trans (hRatio n)) hlarge hE₀ hE

end NavierStokes
