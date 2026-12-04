import PeriodicAffineCoreCell

open Set

namespace NavierStokes

/-- A moving affine core fits in a unit cell centred at the moving chart
    centre; the corner may vary with time. -/
theorem moving_affineCore_fits_centered_cells
    {X : Type*} [NormedAddCommGroup X] {J : Set ℝ} {scale R : ℝ}
    (hscale : 0 < scale) (hlarge : 2 * R < scale)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space) {ψ : Space → X}
    (hcore : ∀ t ∈ J, ∀ y ∈ tsupport ψ, ‖F t y‖ ≤ R) :
    ∀ t ∈ J, tsupport ψ ⊆ affinePosition scale (center t) (F t) ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (center t i - 1 / 2) (center t i - 1 / 2 + 1)} := by
  intro t ht
  exact tsupport_subset_affine_unitCell_of_core hscale hlarge (F t) (center t) (hcore t ht)

end NavierStokes
