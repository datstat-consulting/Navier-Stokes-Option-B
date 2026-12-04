import PeriodicAffineHighClusterReset
import PeriodicAffineOwnershipParent

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

/-- Rebase a locally active input cluster while retaining its crossing
    level, including the value at the reset endpoint. -/
theorem SolvesOn.affineInputCluster_global_parent_with_activity
    {T ν r a q cutoff level : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hr : 0 ≤ r) (hra : r ≤ a) (hq : q < T)
    (hcutoff : 0 < cutoff) (hlevel : 0 < level) (P : Finset OwnershipInputPacketIndex)
    (hband : ∀ n ∈ ownershipInputClusterModes P, frequencyMagnitude n ≤ 4 * cutoff)
    (hactivity : ∃ t ∈ Ioo a q, level ≤ hu.ownershipInputClusterPower P t) :
    P.Nonempty ∧ ∃ v ∈ Ico r q,
      level ≤ hu.ownershipInputClusterPower P v ∧
      (v = r ∨ hu.ownershipInputClusterPower P v = level ∧
        ∀ t ∈ Ico r v, hu.ownershipInputClusterPower P t < level) ∧
      HeatInputVelocityParent u r v cutoff level P := by
  classical
  obtain ⟨t, ht, htlevel⟩ := hactivity
  have hne : P.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, SolvesOn.ownershipInputClusterPower, Finset.sum_empty] at htlevel
    exact hlevel.not_ge htlevel
  obtain ⟨v, hv, hwhen, hval, hprior⟩ : ∃ v ∈ Ico r q,
      (v = r ∨ hu.ownershipInputClusterPower P v = level ∧
        ∀ z ∈ Ico r v, hu.ownershipInputClusterPower P z < level) ∧
      level ≤ hu.ownershipInputClusterPower P v ∧
      ∀ z ∈ Ico r v, hu.ownershipInputClusterPower P z < hu.ownershipInputClusterPower P v := by
    by_cases hreset : level ≤ hu.ownershipInputClusterPower P r
    · refine ⟨r, ⟨le_rfl, (hra.trans_lt ht.1).trans ht.2⟩, Or.inl rfl, hreset, ?_⟩
      intro z hz
      exact (hz.1.not_gt hz.2).elim
    · have hrt : r < t := hra.trans_lt ht.1
      have hcont : ContinuousOn (hu.ownershipInputClusterPower P) (Icc r t) :=
        (hu.continuousOn_ownershipInputClusterPower (ht.2.trans hq) P).mono (Icc_subset_Icc_left hr)
      obtain ⟨v, hv, hvlevel, hvfirst⟩ := exists_first_crossing hrt.le hcont (lt_of_not_ge hreset) htlevel
      refine ⟨v, ⟨hv.1.le, hv.2.trans_lt ht.2⟩, Or.inr ⟨hvlevel, hvfirst⟩, hvlevel.ge, ?_⟩
      intro z hz
      exact (hvfirst z hz).trans_eq hvlevel.symm
  obtain ⟨test, hsupp, hsol, hnorm, htest, hfirst⟩ := hu.exists_velocity_test_at_input_cluster_first_crossing
    hr hv.1 (hv.2.trans hq) (hlevel.trans_le hval) (mul_pos (by norm_num) hcutoff) P hband rfl hprior
  refine ⟨hne, v, hv, hval, hwhen, hband, ?_, test, hsupp, hsol, hnorm, ?_, hfirst⟩
  · exact hval.trans (hu.ownershipInputClusterPower_le_bandGradient ⟨hr.trans hv.1, hv.2.trans hq⟩ P)
  · exact (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hval) (by positivity)).trans htest

/-- A cluster below the prescribed level at reset has a strict later
    first crossing whenever it becomes active before the endpoint. -/
theorem SolvesOn.affineInputCluster_strict_parent
    {T ν r a q cutoff level : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hr : 0 ≤ r) (hra : r ≤ a) (hq : q < T)
    (hcutoff : 0 < cutoff) (hlevel : 0 < level) (P : Finset OwnershipInputPacketIndex)
    (hband : ∀ n ∈ ownershipInputClusterModes P, frequencyMagnitude n ≤ 4 * cutoff)
    (hreset : hu.ownershipInputClusterPower P r < level)
    (hactivity : ∃ t ∈ Ioo a q, level ≤ hu.ownershipInputClusterPower P t) :
    P.Nonempty ∧ ∃ v ∈ Ioo r q,
      hu.ownershipInputClusterPower P v = level ∧
      (∀ t ∈ Ico r v, hu.ownershipInputClusterPower P t < level) ∧
      HeatInputVelocityParent u r v cutoff level P := by
  obtain ⟨hne, v, hv, hval, hwhen, hparent⟩ :=
    hu.affineInputCluster_global_parent_with_activity hr hra hq hcutoff hlevel P hband hactivity
  have hneReset : v ≠ r := fun h => (not_le_of_gt hreset) (h ▸ hval)
  have hvstrict : r < v := lt_of_le_of_ne hv.1 (Ne.symm hneReset)
  rcases hwhen with hreset' | ⟨hcross, hfirst⟩
  · exact (hneReset hreset').elim
  · exact ⟨hne, v, ⟨hvstrict, hv.2⟩, hcross, hfirst, hparent⟩

end NavierStokes
