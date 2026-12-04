import PeriodicAffineFourierSampling

open Set

namespace NavierStokes

/-- A normalized test supported in the affine core fits inside one
    physical unit cell once the root scale exceeds twice the core radius. -/
theorem tsupport_subset_affine_unitCell_of_core
    {E : Type*} [NormedAddCommGroup E]
    {scale R : ℝ} (hscale : 0 < scale) (hlarge : 2 * R < scale)
    (e : Space ≃L[ℝ] Space) (center : Space) {F : Space → E}
    (hcore : ∀ y ∈ tsupport F, ‖e y‖ ≤ R) :
    tsupport F ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (center i - 1 / 2) (center i - 1 / 2 + 1)} := by
  intro y hy i
  have hcoord (i : Fin 3) : |e y i| ≤ R := by
    have h := (norm_le_pi_norm (e y) i).trans (hcore y hy)
    simpa only [Real.norm_eq_abs] using h
  have hdiv : R / scale < (1 / 2 : ℝ) := by
    apply (div_lt_iff₀ hscale).2
    linarith
  have hcoord' : |scale⁻¹ * e y i| ≤ R / scale := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hscale.le), div_eq_mul_inv, mul_comm R]
    exact mul_le_mul_of_nonneg_left (hcoord i) (inv_nonneg.mpr hscale.le)
  have hlower := (abs_le.mp hcoord').1
  have hupper := (abs_le.mp hcoord').2
  change center i - 1 / 2 < (affinePosition scale center e y) i ∧
    (affinePosition scale center e y) i ≤ center i - 1 / 2 + 1
  simp only [affinePosition, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  constructor <;> linarith

end NavierStokes
