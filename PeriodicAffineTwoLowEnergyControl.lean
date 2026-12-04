import PeriodicAffineTwoLowIntegratedDecay
import PeriodicDynamicAffineAutomaticSource
import PeriodicAffineTestEnergyControl

open MeasureTheory Set

namespace NavierStokes

/-- The sharper two-low source energy is controlled by twice the test
    energy already used for the full affine source. -/
theorem affineTwoLowTestEnergy_le_two (E R : ℝ) (Ψ : Space → Space) :
    affineTwoLowTestEnergy E R Ψ ≤ 2 * affineResidualTestEnergy E R Ψ := by
  let U := 2 * (∫ y, ‖Ψ y‖) ^ 2 + ∫ y, ‖Ψ y‖ ^ 2
  let D := 2 * (∫ y, ‖fderiv ℝ Ψ y‖) ^ 2 + ∫ y, ‖fderiv ℝ Ψ y‖ ^ 2
  let C := (((2 * Real.pi) ^ 2)⁻¹) ^ 2 + 160 / (2 * Real.pi)
  have hU : 0 ≤ U := add_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
  have hD : 0 ≤ D := add_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hA : 0 ≤ 729 * C * E ^ 4 * D := by positivity
  have hB : 0 ≤ 36 * (162 * E ^ 4 * D + 1640250 * (E ^ 6 * U + E ^ 4 * R ^ 2 * D)) := by positivity
  change 2 * ((729 * C + 58320) * E ^ 4 * D +
      36 * (162 * E ^ 4 * D + 1640250 * (E ^ 6 * U + E ^ 4 * R ^ 2 * D))) ≤
    2 * (2 * ((729 * C + 29160) * E ^ 4 * D +
      36 * (162 * E ^ 4 * D + 1640250 * (E ^ 6 * U + E ^ 4 * R ^ 2 * D))))
  nlinarith

private theorem continuousOn_norm_integrals {F : Type*} [NormedAddCommGroup F]
    {I : Set ℝ} {f : ℝ → Space → F} {K : Set Space} (hK : IsCompact K)
    (hf : ContinuousOn (fun z : ℝ × Space => f z.1 z.2) (I ×ˢ (univ : Set Space)))
    (hzero : ∀ t ∈ I, ∀ y ∉ K, f t y = 0) :
    ContinuousOn (fun t => ∫ y, ‖f t y‖) I ∧
      ContinuousOn (fun t => ∫ y, ‖f t y‖ ^ 2) I := by
  constructor
  · exact continuousOn_integral_of_compact_support hK hf.norm (by intro t y ht hy; simp [hzero t ht y hy])
  · exact continuousOn_integral_of_compact_support hK (hf.norm.pow 2) (by intro t y ht hy; simp [hzero t ht y hy])

theorem MovingAffineTestGeometry.continuousOn_twoLowEnergy
    {duration E R L : ℝ} {e : ℝ → Space ≃L[ℝ] Space} {Ψ : ℝ → Space → Space}
    (geom : MovingAffineTestGeometry duration R L e Ψ) :
    ContinuousOn (fun t => affineTwoLowTestEnergy E R (Ψ t)) (Icc 0 duration) := by
  obtain ⟨K, hK, _, hsupp, hΨ, hDΨ⟩ := geom.support
  have hz (t : ℝ) (ht : t ∈ Icc 0 duration) (y : Space) (hy : y ∉ K) : Ψ t y = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hy (hsupp t ht h))
  have hDz (t : ℝ) (ht : t ∈ Icc 0 duration) (y : Space) (hy : y ∉ K) :
      fderiv ℝ (Ψ t) y = 0 := fderiv_of_notMem_tsupport ℝ (fun h => hy (hsupp t ht h))
  obtain ⟨hu, hu₂⟩ := continuousOn_norm_integrals hK hΨ hz
  obtain ⟨hd, hd₂⟩ := continuousOn_norm_integrals hK hDΨ hDz
  have hU := ((hu.pow 2).const_mul 2).add hu₂
  have hD := ((hd.pow 2).const_mul 2).add hd₂
  have hA := hD.const_mul ((729 * ((((2 * Real.pi) ^ 2)⁻¹) ^ 2 + 160 / (2 * Real.pi)) + 58320) * E ^ 4)
  have hB := ((hU.const_mul (E ^ 6)).add (hD.const_mul (E ^ 4 * R ^ 2))).const_mul 1640250
  have hC := ((hD.const_mul (162 * E ^ 4)).add hB).const_mul 36
  simpa only [affineTwoLowTestEnergy] using (hA.add hC).const_mul 2

/-- The previously fixed moving-test budget also controls the sharper
    two-low test energy on every normalized prefix. -/
theorem MovingAffineIntegratedEnergy.twoLow_prefix
    {duration E R L budget t : ℝ} {e : ℝ → Space ≃L[ℝ] Space} {Ψ : ℝ → Space → Space}
    (geom : MovingAffineTestGeometry duration R L e Ψ)
    (energy : MovingAffineIntegratedEnergy duration E R budget Ψ)
    (hduration : 0 ≤ duration) (ht : t ∈ Icc 0 duration) :
    IntervalIntegrable (fun q => affineTwoLowTestEnergy E R (Ψ q)) volume 0 t ∧
      (∫ q in Ioc 0 t, affineTwoLowTestEnergy E R (Ψ q)) ≤ 2 * budget := by
  have hcont := (geom.continuousOn_twoLowEnergy (E := E)).mono (Icc_subset_Icc_right ht.2)
  have htwo : IntervalIntegrable (fun q => affineTwoLowTestEnergy E R (Ψ q)) volume 0 t :=
    hcont.intervalIntegrable_of_Icc ht.1
  have hbase := energy.prefix_integrable hduration ht
  refine ⟨htwo, ?_⟩
  rw [← intervalIntegral.integral_of_le ht.1]
  calc
    _ ≤ ∫ q in (0 : ℝ)..t, 2 * affineResidualTestEnergy E R (Ψ q) :=
      intervalIntegral.integral_mono_on ht.1 htwo (hbase.const_mul 2) (fun q _ => affineTwoLowTestEnergy_le_two E R (Ψ q))
    _ = 2 * (∫ q in Ioc 0 t, affineResidualTestEnergy E R (Ψ q)) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht.1]
    _ ≤ 2 * budget := mul_le_mul_of_nonneg_left (energy.prefix_le hduration ht) (by norm_num)

end NavierStokes
