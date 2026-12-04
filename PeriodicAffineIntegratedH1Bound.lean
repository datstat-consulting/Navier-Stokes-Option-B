import PeriodicAffineEnergySobolevBridge
import PeriodicDynamicAffineAutomaticSource

open MeasureTheory Set

namespace NavierStokes

/-- The spatial H¹ energy of a smooth affine test. -/
noncomputable def affineTestSpatialH1Energy (Ψ : Space → Space) : ℝ :=
  (∫ y, ‖Ψ y‖ ^ 2) + ∫ y, ‖fderiv ℝ Ψ y‖ ^ 2

private theorem continuousOn_integrals_norm_and_sq {F : Type*} [NormedAddCommGroup F]
    {I : Set ℝ} {f : ℝ → Space → F} {K : Set Space} (hK : IsCompact K)
    (hf : ContinuousOn (fun z : ℝ × Space => f z.1 z.2) (I ×ˢ (univ : Set Space)))
    (hzero : ∀ t ∈ I, ∀ y ∉ K, f t y = 0) :
    ContinuousOn (fun t => ∫ y, ‖f t y‖) I ∧
      ContinuousOn (fun t => ∫ y, ‖f t y‖ ^ 2) I := by
  constructor
  · exact continuousOn_integral_of_compact_support hK hf.norm (by
      intro t y ht hy
      simp [hzero t ht y hy])
  · exact continuousOn_integral_of_compact_support hK (hf.norm.pow 2) (by
      intro t y ht hy
      simp [hzero t ht y hy])

/-- Joint smooth-test geometry makes both the spatial H¹ energy and the
    affine residual test energy continuous in normalized time. -/
theorem MovingAffineTestGeometry.continuousOn_energies
    {duration E R L : ℝ} {e : ℝ → Space ≃L[ℝ] Space} {Ψ : ℝ → Space → Space}
    (geom : MovingAffineTestGeometry duration R L e Ψ) :
    ContinuousOn (fun t => affineTestSpatialH1Energy (Ψ t)) (Icc 0 duration) ∧
    ContinuousOn (fun t => affineResidualTestEnergy E R (Ψ t)) (Icc 0 duration) := by
  obtain ⟨K, hK, _, hsupp, hΨ, hDΨ⟩ := geom.support
  have hz (t : ℝ) (ht : t ∈ Icc 0 duration) (y : Space) (hy : y ∉ K) : Ψ t y = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hy (hsupp t ht h))
  have hDz (t : ℝ) (ht : t ∈ Icc 0 duration) (y : Space) (hy : y ∉ K) :
      fderiv ℝ (Ψ t) y = 0 :=
    fderiv_of_notMem_tsupport ℝ (fun h => hy (hsupp t ht h))
  obtain ⟨hu, hu₂⟩ := continuousOn_integrals_norm_and_sq hK hΨ hz
  obtain ⟨hd, hd₂⟩ := continuousOn_integrals_norm_and_sq hK hDΨ hDz
  constructor
  · exact hu₂.add hd₂
  · have hU := ((hu.pow 2).const_mul 2).add hu₂
    have hD := ((hd.pow 2).const_mul 2).add hd₂
    have hA := hD.const_mul ((729 * ((((2 * Real.pi) ^ 2)⁻¹) ^ 2 + 160 / (2 * Real.pi)) + 29160) * E ^ 4)
    have hB := ((hU.const_mul (E ^ 6)).add (hD.const_mul (E ^ 4 * R ^ 2))).const_mul 1640250
    have hC := ((hD.const_mul (162 * E ^ 4)).add hB).const_mul 36
    simpa only [affineResidualTestEnergy] using
      (hA.add hC).const_mul 2

/-- A fourth-power-in-time H¹ bound supplies a single integrated affine
    residual energy budget for all roots with the same frame bound. -/
theorem MovingAffineTestGeometry.integratedEnergy_of_spatialH1_fourth
    {duration E R L B : ℝ} {e : ℝ → Space ≃L[ℝ] Space} {Ψ : ℝ → Space → Space}
    (geom : MovingAffineTestGeometry duration R L e Ψ) (hduration : 0 ≤ duration)
    (hE : 1 ≤ E) (hR : 0 ≤ R)
    (hframe : ∀ t ∈ Icc 0 duration, ‖(e t).symm.toContinuousLinearMap‖ ≤ E)
    (hfour : (∫ t in (0 : ℝ)..duration, (affineTestSpatialH1Energy (Ψ t)) ^ 2) ≤ B) :
    MovingAffineIntegratedEnergy duration E R
      (affineResidualSpatialEnergyConstant E R * Real.sqrt (duration * B)) Ψ := by
  let W (t : ℝ) := affineTestSpatialH1Energy (Ψ t)
  let C := affineResidualSpatialEnergyConstant E R
  have hC : 0 ≤ C := by
    dsimp only [C, affineResidualSpatialEnergyConstant]
    positivity
  have hW : ContinuousOn W (Icc 0 duration) := (geom.continuousOn_energies (E := E)).1
  have hV := geom.continuousOn_energies (E := E) |>.2
  have hW0 (t : ℝ) : 0 ≤ W t :=
    add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  have hpoint (t : ℝ) (ht : t ∈ Icc 0 duration) :
      affineResidualTestEnergy E R (Ψ t) ≤ C * W t := by
    obtain ⟨_, _, hsm, _, _, _⟩ := geom.support
    exact affineResidualTestEnergy_le_spatialH1 hE hR (e t) (hframe t ht) (hsm t ht) (geom.core t ht)
  have htotal : (∫ t in (0 : ℝ)..duration, W t) ≤ Real.sqrt (duration * B) := by
    by_cases hd : duration = 0
    · simp [hd]
    · have hpos : 0 < duration := lt_of_le_of_ne hduration (Ne.symm hd)
      have hcs := sq_integral_le_interval_length_mul_integral_sq hpos hW (fun t _ => hW0 t)
      apply Real.le_sqrt_of_sq_le
      exact hcs.trans (by simpa only [sub_zero] using mul_le_mul_of_nonneg_left hfour hduration)
  refine ⟨hV.intervalIntegrable_of_Icc hduration, ?_⟩
  rw [← intervalIntegral.integral_of_le hduration]
  calc
    _ ≤ ∫ t in (0 : ℝ)..duration, C * W t :=
      intervalIntegral.integral_mono_on hduration (hV.intervalIntegrable_of_Icc hduration)
        ((hW.intervalIntegrable_of_Icc hduration).const_mul C) hpoint
    _ = C * (∫ t in (0 : ℝ)..duration, W t) := intervalIntegral.integral_const_mul _ _
    _ ≤ C * Real.sqrt (duration * B) := mul_le_mul_of_nonneg_left htotal hC

end NavierStokes
