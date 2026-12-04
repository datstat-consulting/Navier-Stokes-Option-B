import Continuation

open Filter MeasureTheory Set

namespace NavierStokes

/-- The selected recurrent shell window is an ownership interval at the
    same physical endpoints and scale. Its right endpoint is a regular reset. -/
theorem exists_affineRecurrentShell_paidInterval
    {T ν origin a b r reset charge : ℝ} {u : Velocity}
    (scale : ℝˣ) (hscale : 0 < (scale : ℝ))
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hr : r ∈ Ico a b) (hreset : reset ≤ physicalTime scale origin r)
    (hpay : charge * (scale : ℝ)⁻¹ ≤ (dissipationMeasure T ν 0 u
      (Ioc (physicalTime scale origin r) (physicalTime scale origin b))).toReal) :
    ∃ w : PaidStoppingInterval (dissipationMeasure T ν 0 u) T charge,
      w.left = physicalTime scale origin r ∧ w.right = physicalTime scale origin b ∧
      w.scale = (scale : ℝ) ∧ reset ≤ w.left ∧ reset < w.right ∧ w.right ∈ Ico 0 T := by
  have hleft := hclock (Ico_subset_Icc_self hr)
  have hright := hclock (show b ∈ Icc a b from ⟨hr.1.trans hr.2.le, le_rfl⟩)
  have hlt : physicalTime scale origin r < physicalTime scale origin b := by
    unfold physicalTime
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hr.2 (sq_pos_of_pos (inv_pos.mpr hscale))) le_rfl
  exact ⟨⟨_, _, _, hleft.1, hlt, hright.2, hscale, hpay⟩,
    rfl, rfl, rfl, hreset, hreset.trans_lt hlt, hright⟩

/-- Consecutive paid shell intervals can reuse the exact right endpoint
    as the next reset. Half-open ownership intervals remain disjoint and
    the physical Leray budget bounds their reciprocal-scale payments. -/
theorem SolvesOn.affineRecurrentShell_endpoint_chain_budget
    {T ν charge : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν)
    (w : ℕ → PaidStoppingInterval (dissipationMeasure T ν 0 u) T charge)
    (hnext : ∀ i, (w i).right ≤ (w (i + 1)).left) :
    let owned (i : ℕ) := Ioc (w i).left (w i).right
    (∀ i, (w i).right ∈ Ico 0 T) ∧
    Pairwise (fun i j => Disjoint (owned i) (owned j)) ∧
    ∀ N, (∑ i ∈ Finset.range N, charge * (w i).scale⁻¹) ≤ cellEnergy 0 u₀ / 2 := by
  intro owned
  have hmono : StrictMono (fun i => (w i).left) :=
    strictMono_nat_of_lt_succ fun i => (w i).leftLtRight.trans_le (hnext i)
  have hbefore {i j : ℕ} (hij : i < j) : (w i).right ≤ (w j).left :=
    (hnext i).trans (hmono.monotone (Nat.succ_le_of_lt hij))
  have hnot {i j : ℕ} {x : ℝ} (hij : i < j) (hi : x ∈ owned i) (hj : x ∈ owned j) : False :=
    hj.1.not_ge (hi.2.trans (hbefore hij))
  have hdisjoint : Pairwise (fun i j => Disjoint (owned i) (owned j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact hnot h hi hj
    · exact hnot h hj hi
  refine ⟨fun i => ⟨(w i).leftNonneg.trans (w i).leftLtRight.le, (w i).rightLtTerminal⟩,
    hdisjoint, ?_⟩
  intro N
  have hoverlap (x : ℝ) : {i | i < N ∧ x ∈ owned i}.ncard ≤ 1 := by
    have hfinite : {i | i < N ∧ x ∈ owned i}.Finite := (finite_Iio N).subset fun _ hx => hx.1
    apply (ncard_le_one hfinite).mpr
    intro i hi j hj
    by_contra hij
    exact (Set.disjoint_left.mp (hdisjoint hij)) hi.2 hj.2
  calc
    _ ≤ ∑ i ∈ Finset.range N, (dissipationMeasure T ν 0 u (owned i)).toReal :=
      Finset.sum_le_sum fun i _ => (w i).payment
    _ ≤ _ := by
      simpa only [Nat.cast_one, one_mul] using
        dissipation_ownership_prefix_le hu hν 0 owned (fun _ => measurableSet_Ioc) N 1 hoverlap

end NavierStokes
