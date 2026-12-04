import BranchLedger

open Filter
open scoped Topology

namespace NavierStokes

/-- For each future-minimum root, a later finite prefix can be chosen
    with arbitrarily large terminal relative scale. The choices can be
    made strictly chronological and cofinal in any prescribed stages. -/
theorem exists_root_terminal_depths {scale : ℕ → ℝ}
    (hscale : Tendsto scale atTop atTop) (hpositive : ∀ n, 0 < scale n)
    (root stage : ℕ → ℕ) :
    ∃ terminal : ℕ → ℕ, StrictMono terminal ∧ (∀ k, root k ≤ terminal k) ∧
      (∀ k, stage k ≤ terminal k) ∧
      Tendsto (fun k => scale (terminal k) / scale (root k)) atTop atTop := by
  have hlarge (k : ℕ) :
      ∃ N, ∀ j ≥ N, ((k : ℝ) + 1) * scale (root k) ≤ scale j :=
    tendsto_atTop_atTop.mp hscale (((k : ℝ) + 1) * scale (root k))
  choose N hN using hlarge
  let floor (k : ℕ) := max (max (root k) (stage k)) (N k)
  let terminal : ℕ → ℕ := Nat.rec (floor 0) (fun k j => max (j + 1) (floor (k + 1)))
  have hfloor (k : ℕ) : floor k ≤ terminal k := by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  have hgrow (k : ℕ) : terminal k < terminal (k + 1) :=
    (Nat.lt_succ_self _).trans_le (le_max_left _ _)
  have hbound (k : ℕ) : (k : ℝ) ≤ scale (terminal k) / scale (root k) := by
    apply (le_div_iff₀ (hpositive (root k))).mpr
    have htop : N k ≤ terminal k := (le_max_right _ _).trans (hfloor k)
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (hpositive (root k)).le).trans (hN k _ htop)
  refine ⟨terminal, strictMono_nat_of_lt_succ hgrow, ?_, ?_, ?_⟩
  · intro k
    exact (le_max_left _ _).trans ((le_max_left _ _).trans (hfloor k))
  · intro k
    exact (le_max_right _ _).trans ((le_max_left _ _).trans (hfloor k))
  · apply tendsto_atTop_atTop.mpr
    intro b
    obtain ⟨N, hcast⟩ := tendsto_atTop_atTop.mp
      (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop) b
    exact ⟨N, fun k hk => (hcast k hk).trans (hbound k)⟩

/-- The normalized backward lifespans on a chronological root sequence
    exhaust every compact backward time interval after a fixed reset. -/
theorem tendsto_root_backward_length {scale time : ℕ → ℝ} {r T : ℝ}
    (hscale : Tendsto scale atTop atTop) (htime : Tendsto time atTop (𝓝 T))
    (hr : r < T) {root : ℕ → ℕ} (hroot : Tendsto root atTop atTop) :
    Tendsto (fun k => scale (root k) ^ 2 * (time (root k) - r)) atTop atTop := by
  let gap := (T - r) / 2
  have hgap : 0 < gap := by dsimp only [gap]; linarith
  have hrGap : r + gap < T := by dsimp only [gap]; linarith
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [(tendsto_order.mp (htime.comp hroot)).1 (r + gap) hrGap,
    (tendsto_atTop.mp (hscale.comp hroot)) (max 1 (b / gap))] with k htimek hscalek
  have hscale₁ : 1 ≤ scale (root k) := (le_max_left _ _).trans hscalek
  have hscale₀ : 0 ≤ scale (root k) := zero_le_one.trans hscale₁
  calc
    b ≤ scale (root k) * gap := (div_le_iff₀ hgap).mp ((le_max_right _ _).trans hscalek)
    _ ≤ scale (root k) ^ 2 * gap := mul_le_mul_of_nonneg_right
      (by rw [sq]; exact le_mul_of_one_le_right hscale₀ hscale₁) hgap.le
    _ ≤ _ := mul_le_mul_of_nonneg_left (by change r + gap < time (root k) at htimek; linarith)
      (sq_nonneg _)

end NavierStokes
