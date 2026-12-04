import PeriodicAffineHighReceiverCell
import PeriodicConvectionSynthesis
import OwnershipVelocityParent

open MeasureTheory Set

namespace NavierStokes

set_option maxHeartbeats 1750000 in
/-- Physical energy of the projected receiver on the finite output
    section is bounded by its chart energy times the volume factor. -/
theorem sum_sq_norm_periodicSolenoidalSectionSignal_affineHighOutputReceiver_le
    (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    {scale : ℝ} (hscale : 0 < scale) (e : Space ≃L[ℝ] Space)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (center corner : Space) {Ψ : Space → Space} (hΨ : Continuous Ψ)
    (hcore : tsupport Ψ ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)}) :
    let v := affineHighOutputReceiver scale e center Ψ
    (∑ i : Fin 3, ‖periodicSolenoidalSectionSignal E hE₀ v i‖ ^ 2) ≤
      scale⁻¹ ^ 3 * ∑ i : Fin 3, ∫ y, |e (Ψ y) i| ^ 2 := by
  intro v
  have hnorm (i : Fin 3) :
      ‖periodicSolenoidalSectionSignal E hE₀ v i‖ ^ 2 =
        ∑ q ∈ E, ‖lerayMode q (v q) i‖ ^ 2 := by
    change ‖periodicModeSynthesis E (fun q => lerayMode q (v q) i)‖ ^ 2 = _
    exact norm_sq_periodicModeSynthesis _ _
  simp_rw [hnorm]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ q ∈ E, ∑ i : Fin 3, ‖v q i‖ ^ 2 :=
      Finset.sum_le_sum fun q _ => sum_sq_norm_lerayMode_le q (v q)
    _ = ∑ i : Fin 3, ∑ q ∈ E, ‖v q i‖ ^ 2 := Finset.sum_comm
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ =>
        sum_sq_norm_affineHighOutputReceiver_apply_le hscale e hdet center corner hΨ hcore E i

end NavierStokes
