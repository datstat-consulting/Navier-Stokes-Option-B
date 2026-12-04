import PeriodicDiscreteConvectionRows

namespace NavierStokes

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize

/-- The labels of a finite sampled list on one specified shell. -/
noncomputable def periodicDiscreteConvectionShellLabels (J : Finset GridPhase) (k : ℤ) :
    Finset (PeriodicConvectionGridPacket k) := by
  classical
  let Jk := J.filter fun z : GridPhase => z.1 = k
  let label (z : {z : GridPhase // z ∈ Jk}) : PeriodicConvectionGridPacket k := by
    have hz : z.1.1 = k :=
      (Finset.mem_filter.mp (show z.1 ∈ J.filter (fun a : GridPhase => a.1 = k) from z.2)).2
    exact cast (congrArg PeriodicConvectionGridPacket hz) z.1.2
  exact Jk.attach.image label

theorem mem_periodicDiscreteConvectionShellLabels (J : Finset GridPhase) (k : ℤ)
    (x : PeriodicConvectionGridPacket k) :
    x ∈ periodicDiscreteConvectionShellLabels J k ↔ (⟨k, x⟩ : GridPhase) ∈ J := by
  classical
  unfold periodicDiscreteConvectionShellLabels
  constructor
  · intro hx
    obtain ⟨⟨⟨l, u⟩, hu⟩, _, hEq⟩ := Finset.mem_image.mp hx
    have h := (Finset.mem_filter.mp
      (show (⟨l, u⟩ : GridPhase) ∈ J.filter (fun a : GridPhase => a.1 = k) from hu)).2
    change l = k at h
    subst l
    change u = x at hEq
    subst x
    exact (Finset.mem_filter.mp hu).1
  · intro hx
    let z : {z : GridPhase // z ∈ J.filter (fun a : GridPhase => a.1 = k)} :=
      ⟨⟨k, x⟩, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
    refine Finset.mem_image.mpr ⟨z, Finset.mem_attach _ _, ?_⟩
    rfl

/-- Group a sampled list by its shell without adding or deleting any of
    its actual ownership labels. -/
theorem sum_periodicDiscreteConvection_by_shell {A : Type*} [AddCommMonoid A]
    (J : Finset GridPhase) (F : GridPhase → A) :
    (∑ z ∈ J, F z) = ∑ k ∈ J.image Sigma.fst, ∑ z ∈ periodicDiscreteConvectionShellLabels J k, F ⟨k, z⟩ := by
  classical
  have hJ : (J.image Sigma.fst).sigma (periodicDiscreteConvectionShellLabels J) = J := by
    ext z
    rcases z with ⟨k, x⟩
    rw [Finset.mem_sigma, mem_periodicDiscreteConvectionShellLabels]
    exact ⟨And.right, fun hx => ⟨Finset.mem_image_of_mem Sigma.fst hx, hx⟩⟩
  calc
    _ = ∑ z ∈ (J.image Sigma.fst).sigma (periodicDiscreteConvectionShellLabels J), F z :=
      congrArg (fun S : Finset GridPhase => ∑ z ∈ S, F z) hJ.symm
    _ = _ := Finset.sum_sigma _ _ F

end NavierStokes
