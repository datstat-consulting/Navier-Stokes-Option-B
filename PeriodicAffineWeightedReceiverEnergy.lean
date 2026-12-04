import PeriodicAffineHighReceiverEnergy

open MeasureTheory Set

namespace NavierStokes

/-- A scalar Fourier multiplier of modulus at most one preserves the
    physical energy bound for the projected affine receiver. -/
theorem sum_sq_norm_weighted_affineOutputSignal_le
    (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    {scale : ℝ} (hscale : 0 < scale) (e : Space ≃L[ℝ] Space)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (center corner : Space) {θ : Space → Space} (hθ : Continuous θ)
    (hCell : tsupport θ ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    (w : WaveVector → ℂ) (hw : ∀ q ∈ E, ‖w q‖ ≤ 1) :
    let v := affineHighOutputReceiver scale e center θ
    (∑ i : Fin 3, ‖periodicSolenoidalSectionSignal E hE₀ (fun q => w q • v q) i‖ ^ 2) ≤
      scale⁻¹ ^ 3 * ∑ i : Fin 3, ∫ y, |e (θ y) i| ^ 2 := by
  intro v
  refine le_trans ?_ (sum_sq_norm_periodicSolenoidalSectionSignal_affineHighOutputReceiver_le
    E hE₀ hscale e hdet center corner hθ hCell)
  apply Finset.sum_le_sum
  intro i _
  change ‖periodicModeSynthesis E (fun q => lerayMode q (w q • v q) i)‖ ^ 2 ≤
    ‖periodicModeSynthesis E (fun q => lerayMode q (v q) i)‖ ^ 2
  rw [norm_sq_periodicModeSynthesis, norm_sq_periodicModeSynthesis]
  apply Finset.sum_le_sum
  intro q hq
  have hL : lerayMode q (w q • v q) = w q • lerayMode q (v q) := by
    change periodicLerayModeLinear q (w q • v q) = w q • periodicLerayModeLinear q (v q)
    exact map_smul _ _ _
  rw [hL, Pi.smul_apply, norm_smul]
  exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_le_of_le_one_left (norm_nonneg _) (hw q hq)) 2

#print axioms sum_sq_norm_weighted_affineOutputSignal_le

end NavierStokes
