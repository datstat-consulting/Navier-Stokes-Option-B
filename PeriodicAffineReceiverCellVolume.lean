import PeriodicAffineFourierSampling

open Filter MeasureTheory Set

namespace NavierStokes

/-- A continuous chart profile supported in the preimage of the half-open
    physical cell has the exact inverse-volume scaling in that cell. -/
theorem integral_unitCell_affinePullback_eq_invCube
    {scale : ℝ} (hscale : 0 < scale) (e : Space ≃L[ℝ] Space)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (center corner : Space) {F : Space → ℝ} (hF : Continuous F)
    (hcore : tsupport F ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ j, x j ∈ Ioc (corner j) (corner j + 1)}) :
    (∫ x in {x : Space | ∀ j, x j ∈ Ioc (corner j) (corner j + 1)}, F (scale • e.symm (x - center))) =
      scale⁻¹ ^ 3 * ∫ y, F y := by
  let cell : Set Space := {x | ∀ j, x j ∈ Ioc (corner j) (corner j + 1)}
  let pos := affinePosition scale center e
  let G (x : Space) := F (scale • e.symm (x - center))
  have hcell : MeasurableSet cell := MeasurableSet.univ_pi' fun _ => measurableSet_Ioc
  have hG : Continuous G := hF.comp (continuous_const.smul
    (e.symm.continuous.comp (continuous_id.sub continuous_const)))
  have hback (y : Space) : G (pos y) = F y := by
    simp [G, pos, affinePosition, smul_smul, hscale.ne']
  have hChange : (∫ y, F y) = scale ^ 3 * ∫ x in cell, G x := by
    calc
      _ = ∫ y in pos ⁻¹' cell, F y :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy =>
          image_eq_zero_of_notMem_tsupport (fun h => hy (hcore h))).symm
      _ = ∫ y in pos ⁻¹' cell, G (pos y) :=
        integral_congr_ae (Eventually.of_forall fun y => (hback y).symm)
      _ = _ := setIntegral_affinePosition_smul hscale center e hdet hG hcell
  change (∫ x in cell, G x) = _
  rw [hChange, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hscale.ne'), one_mul]

/-- The physical receiver size in the sampled far-mass bound is the
    normalized chart size multiplied by the inverse cell volume scale. -/
theorem integral_affineReceiver_cell_lone_eq_invCube
    {scale : ℝ} (hscale : 0 < scale) (e : Space ≃L[ℝ] Space)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (center corner : Space) {Ψ : Space → Space} (hΨ : Continuous Ψ)
    (hcore : tsupport Ψ ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ j, x j ∈ Ioc (corner j) (corner j + 1)}) :
    (∫ x in {x : Space | ∀ j, x j ∈ Ioc (corner j) (corner j + 1)},
      ∑ j : Fin 3, |e (Ψ (scale • e.symm (x - center))) j|) =
      scale⁻¹ ^ 3 * ∫ y, ∑ j : Fin 3, |e (Ψ y) j| := by
  let F (y : Space) := ∑ j : Fin 3, |e (Ψ y) j|
  have hF : Continuous F := continuous_finset_sum _ fun j _ =>
    ((continuous_apply j).comp (e.continuous.comp hΨ)).abs
  have hSupp : tsupport F ⊆ tsupport Ψ := by
    apply closure_mono
    intro y hy hz
    exact hy (by simp [F, hz])
  exact integral_unitCell_affinePullback_eq_invCube hscale e hdet center corner hF (hSupp.trans hcore)

end NavierStokes
