import PeriodicSourcePrefixProjection

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

/-- Projecting to a finite Fourier span removes every coefficient outside
    the chosen pair set. -/
theorem physicalSourceFourierProjection_repr_eq_zero_of_notMem
    (D : Finset PeriodicSourceIndex) (F : PhysicalPeriodicSource) (i : PeriodicSourceIndex) (hi : i ∉ D) :
    physicalPeriodicSourceBasis.repr (physicalSourceFourierProjection D F) i = 0 := by
  let L := innerSL ℂ (physicalPeriodicSourceBasis i)
  have hspan : physicalSourceFourierSpan D ≤ L.toLinearMap.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, hk, rfl⟩
    change ⟪physicalPeriodicSourceBasis i, physicalPeriodicSourceBasis k⟫_ℂ = 0
    rw [← HilbertBasis.repr_apply_apply, HilbertBasis.repr_self]
    have hik : i ≠ k := fun h => hi (h ▸ hk)
    simp [lp.coeFn_single, hik]
  have h := hspan (physicalSourceFourierProjection_mem D F)
  change L (physicalSourceFourierProjection D F) = 0 at h
  simpa only [HilbertBasis.repr_apply_apply, L] using h

/-- The finite Fourier projection can be transferred between the two
    arguments of the physical source pairing. -/
theorem inner_physicalSourceFourierProjection (D : Finset PeriodicSourceIndex)
    (F G : PhysicalPeriodicSource) :
    ⟪physicalSourceFourierProjection D F, G⟫_ℂ =
      ⟪F, physicalSourceFourierProjection D G⟫_ℂ := by
  let V := physicalSourceFourierSpan D
  have hperpG : G - physicalSourceFourierProjection D G ∈ Vᗮ := by
    change G - V.starProjection G ∈ Vᗮ
    exact Submodule.sub_starProjection_mem_orthogonal G
  have hperpF : F - physicalSourceFourierProjection D F ∈ Vᗮ := by
    change F - V.starProjection F ∈ Vᗮ
    exact Submodule.sub_starProjection_mem_orthogonal F
  have h₁ : ⟪physicalSourceFourierProjection D F, G - physicalSourceFourierProjection D G⟫_ℂ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (physicalSourceFourierProjection_mem D F) hperpG
  have h₂ : ⟪physicalSourceFourierProjection D G, F - physicalSourceFourierProjection D F⟫_ℂ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (physicalSourceFourierProjection_mem D G) hperpF
  have h₂' : ⟪F - physicalSourceFourierProjection D F, physicalSourceFourierProjection D G⟫_ℂ = 0 := by
    rw [← inner_conj_symm, h₂]
    simp
  rw [inner_sub_right, sub_eq_zero] at h₁
  rw [inner_sub_left, sub_eq_zero] at h₂'
  exact h₁.trans h₂'.symm

end NavierStokes
