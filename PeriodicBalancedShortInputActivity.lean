import PeriodicDynamicAffineHighLowCoverage
import OwnershipResidualInputPower

open Filter MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace Topology

namespace NavierStokes

set_option maxHeartbeats 5400000 in
/-- A charged bundle on a parabolically short prefix reaches the balanced
    power frontier on one of its two original input clusters. -/
theorem SolvesOn.exists_balanced_activity_of_short_bundle
    {T ν d duration scale start finish : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hd : 0 < d) (hduration : 0 < duration) (hscale : 0 < scale)
    (hstart : 0 ≤ start) (hfinish : start < finish) (hT : finish < T)
    (hwindow : scale ^ 2 * (finish - start) ≤ duration)
    (P : Finset OwnershipInteractionPacketIndex) (hmass : d ^ 2 ≤ affineBundleChargeSq hu start finish P) :
    ∃ second : Bool, ∃ t ∈ Ioo start finish,
      scale * (d / (2 * Real.sqrt duration)) ≤
        hu.ownershipInputClusterPower (P.image fun j => if second then j.2.2 else j.2.1) t := by
  classical
  let first (j : OwnershipInteractionPacketIndex) := j.2.1
  let second (j : OwnershipInteractionPacketIndex) := j.2.2
  let power₀ := hu.ownershipInputClusterPower (P.image first)
  let power₁ := hu.ownershipInputClusterPower (P.image second)
  let level := scale * (d / (2 * Real.sqrt duration))
  have hlevel : 0 ≤ level := by dsimp only [level]; positivity
  by_contra! hsmall
  have hsmall₀ (t : ℝ) (ht : t ∈ Ioo start finish) : power₀ t < level := by
    simpa only [power₀, first, level, Bool.false_eq_true, if_false] using hsmall false t ht
  have hsmall₁ (t : ℝ) (ht : t ∈ Ioo start finish) : power₁ t < level := by
    simpa only [power₁, second, level, if_true] using hsmall true t ht
  have hcont : ContinuousOn (fun t => power₀ t * power₁ t) (Icc start finish) :=
    ((hu.continuousOn_ownershipInputClusterPower hT (P.image first)).mul
      (hu.continuousOn_ownershipInputClusterPower hT (P.image second))).mono (Icc_subset_Icc_left hstart)
  have hInt : IntegrableOn (fun t => power₀ t * power₁ t) (Ioo start finish) :=
    (hcont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hwidth : finish - start ≤ duration / scale ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos hscale)).mpr (by simpa only [mul_comm] using hwindow)
  have hbound : (∫ t in Ioc start finish, power₀ t * power₁ t) ≤ d ^ 2 / 4 := by
    rw [integral_Ioc_eq_integral_Ioo]
    calc
      _ ≤ ∫ _ : ℝ in Ioo start finish, level ^ 2 := by
        apply setIntegral_mono_on hInt (integrable_const _) measurableSet_Ioo
        intro t ht
        rw [sq]
        exact mul_le_mul (hsmall₀ t ht).le (hsmall₁ t ht).le
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) hlevel
      _ = level ^ 2 * (finish - start) := by
        rw [← integral_Ioc_eq_integral_Ioo, setIntegral_const, measureReal_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hfinish.le), smul_eq_mul, mul_comm]
      _ ≤ level ^ 2 * (duration / scale ^ 2) := mul_le_mul_of_nonneg_left hwidth (sq_nonneg _)
      _ = _ := by
        dsimp only [level]
        rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hduration.le]
        field_simp [hscale.ne', hduration.ne']
        norm_num
  have hproduct : affineBundleChargeSq hu start finish P ≤
      ∫ t in Ioc start finish, power₀ t * power₁ t :=
    hu.sum_ownership_packet_charge_sq_on_le_input_powers hstart hfinish hT P (P.image first) (P.image second)
      (fun j hj => ⟨Finset.mem_image_of_mem first hj, Finset.mem_image_of_mem second hj⟩)
      (Ioc start finish) measurableSet_Ioc (Subset.rfl)
  exact (not_le_of_gt (by nlinarith [sq_pos_of_pos hd] : d ^ 2 / 4 < d ^ 2)) (hmass.trans (hproduct.trans hbound))

#print axioms SolvesOn.exists_balanced_activity_of_short_bundle

end NavierStokes
