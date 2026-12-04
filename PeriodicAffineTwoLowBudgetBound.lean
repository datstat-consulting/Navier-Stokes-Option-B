import PeriodicAffineTwoLowEnergyControl

open MeasureTheory Set

namespace NavierStokes

/-- The existing common test-energy budget controls the two-low affine
    test with the additional cutoff-to-root ratio. -/
theorem norm_sq_affineMovingTwoLowPhysicalTest_le_budget_ratio
    {duration origin M E R L budget : ℝ} (scale : ℝˣ) (ha : 1 ≤ (scale : ℝ))
    (hM : 1 ≤ M) (hMscale : M ≤ (scale : ℝ)) (hE : 1 ≤ E) (hR : 0 ≤ R)
    (hlarge : 2 * R < (scale : ℝ)) (hduration : 0 ≤ duration)
    (S : Finset WaveVector) (hS : (0 : WaveVector) ∉ S)
    (hSupper : ∀ k ∈ S, frequencyMagnitude k ≤ M)
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : ℝ → Space → Space)
    (hframe : ∀ t ∈ Icc 0 duration, ‖(e t).toContinuousLinearMap‖ ≤ E ∧
      ‖(e t).symm.toContinuousLinearMap‖ ≤ E)
    (hdet : ∀ t ∈ Icc 0 duration, LinearMap.det (e t).toLinearEquiv.toLinearMap = 1)
    (geom : MovingAffineTestGeometry duration R L e Ψ)
    (energy : MovingAffineIntegratedEnergy duration E R budget Ψ)
    {t : ℝ} (ht : t ∈ Icc 0 duration)
    (hg : MemLp (fun q => (((scale : ℝ) : ℂ) ^ 2) •
      affineMovingResidualPhysicalTest scale origin M S center e Ψ q)
      2 (ownershipTimeMeasure origin (physicalTime scale origin t))) :
    ‖hg.toLp (fun q => (((scale : ℝ) : ℂ) ^ 2) •
      affineMovingResidualPhysicalTest scale origin M S center e Ψ q)‖ ^ 2 ≤
      (M / (scale : ℝ)) * (2 * budget) := by
  obtain ⟨K, hK, hsmooth, hsupp, _, _⟩ := geom.support
  have hsupp' : ∃ K : Set Space, IsCompact K ∧ ∀ q ∈ Icc 0 duration,
      ContDiff ℝ 1 (Ψ q) ∧ tsupport (Ψ q) ⊆ K :=
    ⟨K, hK, fun q hq => ⟨hsmooth q hq, hsupp q hq⟩⟩
  obtain ⟨hint, hbound⟩ := energy.twoLow_prefix geom hduration ht
  have hsource := norm_sq_affineMovingTwoLowPhysicalTest_le_energy_ratio scale ha hM hMscale hE hR hlarge
    S hS hSupper center e Ψ hframe hdet hsupp' geom.core ht hint hg
  exact hsource.trans (mul_le_mul_of_nonneg_left hbound (div_nonneg (zero_le_one.trans hM) (zero_le_one.trans ha)))

end NavierStokes
