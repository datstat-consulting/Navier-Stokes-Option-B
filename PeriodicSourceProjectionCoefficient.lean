import PeriodicSourceProjectionSupport

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

/-- The finite Fourier projection preserves coefficients in its span. -/
theorem physicalSourceFourierProjection_repr_of_mem
    (D : Finset PeriodicSourceIndex) (F : PhysicalPeriodicSource) (i : PeriodicSourceIndex) (hi : i ∈ D) :
    physicalPeriodicSourceBasis.repr (physicalSourceFourierProjection D F) i =
      physicalPeriodicSourceBasis.repr F i := by
  let V := physicalSourceFourierSpan D
  have hiV : physicalPeriodicSourceBasis i ∈ V := Submodule.subset_span ⟨i, hi, rfl⟩
  have hperp : F - physicalSourceFourierProjection D F ∈ Vᗮ := by
    change F - V.starProjection F ∈ Vᗮ
    exact Submodule.sub_starProjection_mem_orthogonal F
  have h := Submodule.inner_right_of_mem_orthogonal hiV hperp
  rw [inner_sub_right, sub_eq_zero] at h
  simpa only [HilbertBasis.repr_apply_apply] using h.symm

/-- A Fourier support condition survives finite orthogonal projection. -/
theorem physicalSourceFourierProjection_preserves_support
    (D : Finset PeriodicSourceIndex) (F : PhysicalPeriodicSource) (S : Set PeriodicSourceIndex)
    (hF : ∀ i ∉ S, physicalPeriodicSourceBasis.repr F i = 0) :
    ∀ i ∉ S, physicalPeriodicSourceBasis.repr (physicalSourceFourierProjection D F) i = 0 := by
  intro i hi
  by_cases hD : i ∈ D
  · rw [physicalSourceFourierProjection_repr_of_mem D F i hD]
    exact hF i hi
  · exact physicalSourceFourierProjection_repr_eq_zero_of_notMem D F i hD

end NavierStokes
