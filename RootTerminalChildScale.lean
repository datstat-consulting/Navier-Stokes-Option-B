import RootChartDepth

open Filter

namespace NavierStokes

/-- The terminal prefix can be chosen so every later child has large
    relative scale. No monotonicity of the scales is required. -/
theorem exists_root_terminal_depths_with_tail_scale
    {scale : ℕ → ℝ} (hscale : Tendsto scale atTop atTop) (hpositive : ∀ n, 0 < scale n)
    (root stage : ℕ → ℕ) :
    ∃ terminal : ℕ → ℕ, StrictMono terminal ∧ (∀ k, root k ≤ terminal k) ∧
      (∀ k, stage k ≤ terminal k) ∧
      (∀ k j, terminal k ≤ j → (k : ℝ) + 1 ≤ scale j / scale (root k)) := by
  have hLarge (k : ℕ) : ∃ N, ∀ j ≥ N, ((k : ℝ) + 1) * scale (root k) ≤ scale j :=
    tendsto_atTop_atTop.mp hscale (((k : ℝ) + 1) * scale (root k))
  choose floor hFloor using hLarge
  obtain ⟨terminal, hMono, hRoot, hStage, _⟩ :=
    exists_root_terminal_depths hscale hpositive root (fun k => max (stage k) (floor k))
  refine ⟨terminal, hMono, hRoot, fun k => (le_max_left _ _).trans (hStage k), ?_⟩
  intro k j hj
  apply (le_div_iff₀ (hpositive (root k))).mpr
  exact hFloor k j ((le_max_right _ _).trans ((hStage k).trans hj))

/-- For a chronological finite prefix, take the least active original
    child outside the inserted registry. The tail scale estimate applies
    to this selected child's index, even when it lies beyond the prefix. -/
theorem exists_root_terminal_depths_and_first_uninserted_child
    {scale : ℕ → ℝ} (hscale : Tendsto scale atTop atTop) (hpositive : ∀ n, 0 < scale n)
    (root stage : ℕ → ℕ) (active : ℕ → ℕ → Prop) (inserted : ℕ → ℕ → Finset ℕ)
    (hPrefix : ∀ k N j, root k ≤ j → j < N → active k j → j ∈ inserted k N)
    (hMissing : ∀ k N, root k ≤ N → ∃ j, root k ≤ j ∧ active k j ∧ j ∉ inserted k N) :
    ∃ terminal child : ℕ → ℕ, StrictMono terminal ∧
      (∀ k, root k ≤ terminal k) ∧ (∀ k, stage k ≤ terminal k) ∧
      (∀ k, terminal k ≤ child k ∧ active k (child k) ∧ child k ∉ inserted k (terminal k) ∧
        ∀ j, root k ≤ j → active k j → j ∉ inserted k (terminal k) → child k ≤ j) ∧
      (∀ k : ℕ, (k : ℝ) + 1 ≤ scale (child k) / scale (root k)) ∧
      Tendsto (fun k => scale (child k) / scale (root k)) atTop atTop := by
  classical
  obtain ⟨terminal, hMono, hRoot, hStage, hTail⟩ :=
    exists_root_terminal_depths_with_tail_scale hscale hpositive root stage
  have hExists (k : ℕ) : ∃ j, root k ≤ j ∧ active k j ∧ j ∉ inserted k (terminal k) :=
    hMissing k (terminal k) (hRoot k)
  let child (k : ℕ) := Nat.find (hExists k)
  have hSelected (k : ℕ) : root k ≤ child k ∧ active k (child k) ∧ child k ∉ inserted k (terminal k) :=
    Nat.find_spec (hExists k)
  have hChronological (k : ℕ) : terminal k ≤ child k := by
    by_contra! hEarlier
    exact (hSelected k).2.2
      (hPrefix k (terminal k) (child k) (hSelected k).1 hEarlier (hSelected k).2.1)
  have hRatio (k : ℕ) : (k : ℝ) + 1 ≤ scale (child k) / scale (root k) :=
    hTail k (child k) (hChronological k)
  refine ⟨terminal, child, hMono, hRoot, hStage, ?_, hRatio, ?_⟩
  · intro k
    refine ⟨hChronological k, (hSelected k).2.1, (hSelected k).2.2, ?_⟩
    intro j hjRoot hjActive hjMissing
    exact Nat.find_min' (hExists k) ⟨hjRoot, hjActive, hjMissing⟩
  · apply tendsto_atTop_atTop.mpr
    intro b
    obtain ⟨N, hNat⟩ := tendsto_atTop_atTop.mp
      (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop) b
    exact ⟨N, fun k hk => (hNat k hk).trans
      ((le_add_of_nonneg_right zero_le_one).trans (hRatio k))⟩

end NavierStokes
