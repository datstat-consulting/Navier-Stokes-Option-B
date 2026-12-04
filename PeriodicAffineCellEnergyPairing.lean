import PeriodicAffineReceiverCellVolume
import AffineTransportWork

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace NavierStokes

private theorem norm_sq_le_squaredSpeed (v : Space) : ‖v‖ ^ 2 ≤ squaredSpeed v := by
  have h : ‖v‖ ≤ Real.sqrt (squaredSpeed v) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg (squaredSpeed v))).mpr
    intro i
    rw [Real.norm_eq_abs]
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [sq_abs, Real.sq_sqrt (squaredSpeed_nonneg v)]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (Real.sq_sqrt (squaredSpeed_nonneg v))

set_option maxHeartbeats 850000 in
/-- A compact chart receiver in one physical cell pairs with the physical velocity
    at a cost given by the cell energy and the square root of the chart Jacobian. -/
theorem abs_integral_affinePosition_dotVelocity_le_cellEnergy
    {a : ℝ} (ha : 0 < a) (e : Space ≃L[ℝ] Space)
    (he : LinearMap.det e.toLinearEquiv.toLinearMap = 1) (center corner : Space)
    {Φ w : Space → Space} (hΦ : Continuous Φ) (hw : Continuous w)
    (hcore : tsupport Φ ⊆ affinePosition a center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)}) :
    |∫ y, dotVelocity (Φ y) (w (affinePosition a center e y))| ≤
      3 * (Real.sqrt (a ^ 3) * Real.sqrt (cellEnergy corner w) *
        Real.sqrt (∫ y, ‖Φ y‖ ^ 2)) := by
  let cell : Set Space := {x | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)}
  let pos := affinePosition a center e
  let g (x : Space) := Φ (a • e.symm (x - center))
  let μ : Measure Space := volume.restrict cell
  have hcell : MeasurableSet cell := MeasurableSet.univ_pi' fun _ => measurableSet_Ioc
  have hsub : cell ⊆ periodicCell corner := fun x hx =>
    ⟨fun i => (hx i).1.le, fun i => (hx i).2⟩
  have hg : Continuous g := hΦ.comp (continuous_const.smul
    (e.symm.continuous.comp (continuous_id.sub continuous_const)))
  have hback (y : Space) : g (pos y) = Φ y := by simp [g, pos, affinePosition, smul_smul, ha.ne']
  have hgInt : Integrable (fun x => ‖g x‖ ^ 2) μ := (cell_integrable (hg.norm.pow 2) corner).mono_set hsub
  have hwInt : Integrable (fun x => ‖w x‖ ^ 2) μ := (cell_integrable (hw.norm.pow 2) corner).mono_set hsub
  have hglp : MemLp g 2 μ := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).2 hgInt
  have hwlp : MemLp w 2 μ := (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).2 hwInt
  have hc : Continuous (fun x => dotVelocity (g x) (w x)) := continuous_dotVelocity hg hw
  have hcInt : Integrable (fun x => dotVelocity (g x) (w x)) μ := (cell_integrable hc corner).mono_set hsub
  have hpre : (∫ y, dotVelocity (Φ y) (w (pos y))) =
      a ^ 3 * ∫ x in cell, dotVelocity (g x) (w x) := by
    calc
      _ = ∫ y in pos ⁻¹' cell, dotVelocity (Φ y) (w (pos y)) := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro y hy
        have hz : Φ y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (hcore h))
        simp [dotVelocity, hz]
      _ = ∫ y in pos ⁻¹' cell, dotVelocity (g (pos y)) (w (pos y)) :=
        integral_congr_ae (Eventually.of_forall fun y => by
          change dotVelocity (Φ y) (w (pos y)) = dotVelocity (g (pos y)) (w (pos y))
          rw [hback])
      _ = _ := setIntegral_affinePosition_smul ha center e he hc hcell
  have hΦsupp : tsupport (fun y => ‖Φ y‖ ^ 2) ⊆ tsupport Φ := by
    apply closure_mono
    intro y hy hz
    exact hy (by simp [hz])
  have hgSq : (∫ x, ‖g x‖ ^ 2 ∂μ) = a⁻¹ ^ 3 * ∫ y, ‖Φ y‖ ^ 2 :=
    integral_unitCell_affinePullback_eq_invCube ha e he center corner (hΦ.norm.pow 2) (hΦsupp.trans hcore)
  have hwSq : (∫ x, ‖w x‖ ^ 2 ∂μ) ≤ cellEnergy corner w := by
    have hsq : Continuous (fun x => squaredSpeed (w x)) := smooth_squaredSpeed.continuous.comp hw
    have hsqInt := cell_integrable hsq corner
    calc
      _ ≤ ∫ x, squaredSpeed (w x) ∂μ :=
        integral_mono hwInt (hsqInt.mono_set hsub) fun x => norm_sq_le_squaredSpeed (w x)
      _ ≤ _ := setIntegral_mono_set hsqInt (Eventually.of_forall fun x => squaredSpeed_nonneg (w x))
        (Eventually.of_forall hsub)
  have hgn : MemLp (fun x => ‖g x‖) (ENNReal.ofReal 2) μ := by simpa using hglp.norm
  have hwn : MemLp (fun x => ‖w x‖) (ENNReal.ofReal 2) μ := by simpa using hwlp.norm
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun x => norm_nonneg (g x)) (Eventually.of_forall fun x => norm_nonneg (w x)) hgn hwn
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hcs
  have hprod := (hglp.norm.integrable_mul hwlp.norm).const_mul (3 : ℝ)
  have hbound : |∫ x, dotVelocity (g x) (w x) ∂μ| ≤
      3 * (Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖w x‖ ^ 2 ∂μ)) := by
    calc
      _ ≤ ∫ x, |dotVelocity (g x) (w x)| ∂μ := by
        simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ := μ) (fun x => dotVelocity (g x) (w x)))
      _ ≤ ∫ x, 3 * (‖g x‖ * ‖w x‖) ∂μ := integral_mono hcInt.abs hprod (fun x => abs_dotVelocity_le _ _)
      _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hcs (by norm_num)
  have hjac : a ^ 3 * Real.sqrt (a⁻¹ ^ 3) = Real.sqrt (a ^ 3) := by
    have hmul : Real.sqrt (a ^ 3) * Real.sqrt (a⁻¹ ^ 3) = 1 := by
      rw [← Real.sqrt_mul (show 0 ≤ a ^ 3 from by positivity), inv_pow,
        mul_inv_cancel₀ (pow_ne_zero _ ha.ne'), Real.sqrt_one]
    calc
      _ = Real.sqrt (a ^ 3) * (Real.sqrt (a ^ 3) * Real.sqrt (a⁻¹ ^ 3)) := by
        rw [← mul_assoc, ← pow_two, Real.sq_sqrt (by positivity)]
      _ = _ := by rw [hmul, mul_one]
  rw [hpre, abs_mul, abs_of_pos (pow_pos ha _)]
  change a ^ 3 * |∫ x, dotVelocity (g x) (w x) ∂μ| ≤ _
  refine (mul_le_mul_of_nonneg_left hbound (by positivity)).trans ?_
  rw [hgSq, Real.sqrt_mul (show 0 ≤ a⁻¹ ^ 3 from by positivity)]
  calc
    _ ≤ a ^ 3 * (3 * ((Real.sqrt (a⁻¹ ^ 3) * Real.sqrt (∫ y, ‖Φ y‖ ^ 2)) *
        Real.sqrt (cellEnergy corner w))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hwSq) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
        (by norm_num)) (pow_nonneg ha.le _)
    _ = 3 * ((a ^ 3 * Real.sqrt (a⁻¹ ^ 3)) * Real.sqrt (cellEnergy corner w) *
        Real.sqrt (∫ y, ‖Φ y‖ ^ 2)) := by ring
    _ = _ := by rw [hjac]

end NavierStokes
