import PeriodicAffineTwoLowCrossing

open MeasureTheory Set

namespace NavierStokes

set_option maxHeartbeats 6000000 in
/-- The high-input test inherits a root-independent norm bound from the
    integrated spatial energy of the moving affine test. -/
theorem norm_affineHighInputPhysicalTest_le_energy
    {origin M low duration E R L budget t : ℝ} (scale : ℝˣ)
    (ha : 1 ≤ (scale : ℝ)) (hM : 1 ≤ M) (hMscale : M ≤ (scale : ℝ))
    (hlow : 1 ≤ low) (hlowM : low ≤ M) (hE : 1 ≤ E) (hR : 0 ≤ R)
    (hlarge : 2 * R < (scale : ℝ)) (hduration : 0 ≤ duration) (hbudget : 0 ≤ budget)
    (S : Finset WaveVector) (hS : (0 : WaveVector) ∉ S)
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : ℝ → Space → Space)
    (hframe : ∀ q ∈ Icc 0 duration, ‖(e q).toContinuousLinearMap‖ ≤ E ∧
      ‖(e q).symm.toContinuousLinearMap‖ ≤ E)
    (hdet : ∀ q ∈ Icc 0 duration, LinearMap.det (e q).toLinearEquiv.toLinearMap = 1)
    (geom : MovingAffineTestGeometry duration R L e Ψ)
    (energy : MovingAffineIntegratedEnergy duration E R budget Ψ) (ht : t ∈ Icc 0 duration)
    (hg : MemLp (fun q => (((scale : ℝ) : ℂ) ^ 2) •
      affineMovingResidualPhysicalTest scale origin M S center e Ψ q)
      2 (ownershipTimeMeasure origin (physicalTime scale origin t)))
    (hgl : MemLp (fun q => (((scale : ℝ) : ℂ) ^ 2) •
      affineMovingResidualPhysicalTest scale origin low (S ∩ annularCutoffModes low) center e Ψ q)
      2 (ownershipTimeMeasure origin (physicalTime scale origin t))) :
    ‖(hg.sub hgl).toLp (fun q => (((scale : ℝ) : ℂ) ^ 2) •
        affineMovingResidualPhysicalTest scale origin M S center e Ψ q -
      (((scale : ℝ) : ℂ) ^ 2) •
        affineMovingResidualPhysicalTest scale origin low (S ∩ annularCutoffModes low) center e Ψ q)‖ ≤
      2 * Real.sqrt budget := by
  obtain ⟨K, hK, hsmooth, hsupp, _, _⟩ := geom.support
  have hsupp' : ∃ K : Set Space, IsCompact K ∧ ∀ q ∈ Icc 0 duration,
      ContDiff ℝ 1 (Ψ q) ∧ tsupport (Ψ q) ⊆ K :=
    ⟨K, hK, fun q hq => ⟨hsmooth q hq, hsupp q hq⟩⟩
  have hslow : (0 : WaveVector) ∉ S ∩ annularCutoffModes low := fun h => hS (Finset.mem_inter.mp h).1
  have hfull := norm_sq_affineMovingResidualPhysicalTest_le_integrated_energy scale ha hM hMscale hE hR hlarge S hS
    center e Ψ hframe hdet hsupp' geom.core ht (energy.prefix_integrable hduration ht) hg
  have hlow' := norm_sq_affineMovingResidualPhysicalTest_le_integrated_energy scale ha hlow (hlowM.trans hMscale)
    hE hR hlarge (S ∩ annularCutoffModes low) hslow center e Ψ hframe hdet hsupp' geom.core ht
    (energy.prefix_integrable hduration ht) hgl
  have hfullNorm : ‖hg.toLp _‖ ≤ Real.sqrt budget := by
    have h := Real.sqrt_le_sqrt (hfull.trans (energy.prefix_le hduration ht))
    rwa [Real.sqrt_sq (norm_nonneg _)] at h
  have hlowNorm : ‖hgl.toLp _‖ ≤ Real.sqrt budget := by
    have h := Real.sqrt_le_sqrt (hlow'.trans (energy.prefix_le hduration ht))
    rwa [Real.sqrt_sq (norm_nonneg _)] at h
  change ‖(hg.sub hgl).toLp
    ((fun q => (((scale : ℝ) : ℂ) ^ 2) • affineMovingResidualPhysicalTest scale origin M S center e Ψ q) -
     (fun q => (((scale : ℝ) : ℂ) ^ 2) •
       affineMovingResidualPhysicalTest scale origin low (S ∩ annularCutoffModes low) center e Ψ q))‖ ≤ _
  rw [MemLp.toLp_sub hg hgl]
  calc
    _ ≤ ‖hg.toLp _‖ + ‖hgl.toLp _‖ := norm_sub_le _ _
    _ ≤ 2 * Real.sqrt budget := by linarith

end NavierStokes
