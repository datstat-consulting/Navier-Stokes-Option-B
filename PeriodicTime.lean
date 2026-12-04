import PeriodicIntegration
import MaximalSolutions
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Differentiation on regular spacetime prefixes

The time identity uses the fundamental theorem of calculus on each fixed
spatial line and Fubini on the compact spacetime box.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NavierStokes

theorem uniqueDiffOn_before (T : ℝ) : UniqueDiffOn ℝ (before T) :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Ico 0 T)

theorem smooth_fderiv_before {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ℝ} {f : Spacetime → F} (hf : ContDiffOn ℝ ∞ f (before T)) :
    ContDiffOn ℝ ∞ (fderivWithin ℝ f (before T)) (before T) :=
  hf.fderivWithin (uniqueDiffOn_before T) (by simp)

theorem smooth_spacePartial_before {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ℝ} {f : Spacetime → F} (hf : ContDiffOn ℝ ∞ f (before T)) (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun z => spacePartial i f z (before T)) (before T) :=
  (smooth_fderiv_before hf).clm_apply contDiffOn_const

private noncomputable def spaceAxis : Space →L[ℝ] Spacetime :=
  (ContinuousLinearMap.id ℝ Space).prod 0

theorem smooth_space_slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {T t : ℝ}
    {f : Spacetime → F} (hf : ContDiffOn ℝ ∞ f (before T)) (ht : t ∈ Ico 0 T) :
    ContDiff ℝ ∞ (fun x => f (x, t)) := by
  have haxis : ContDiff ℝ ∞ (fun x : Space => (x, t)) :=
    contDiff_id.prodMk contDiff_const
  exact hf.comp_contDiff haxis (fun x => (mem_before (x, t) T).mpr ht)

theorem space_slice_hasFDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T t : ℝ} {f : Spacetime → F} (hf : DifferentiableOn ℝ f (before T))
    (ht : t ∈ Ico 0 T) (x : Space) :
    HasFDerivAt (fun y => f (y, t)) ((fderivWithin ℝ f (before T) (x, t)).comp spaceAxis) x := by
  have hL : HasFDerivAt (fun y : Space => (y, t)) spaceAxis x := by
    simpa [spaceAxis] using (spaceAxis.hasFDerivAt (x := x)).add_const ((0 : Space), t)
  exact (hf (x, t) ((mem_before (x, t) T).mpr ht)).hasFDerivWithinAt.comp_hasFDerivAt
    x hL (Eventually.of_forall fun y => (mem_before (y, t) T).mpr ht)

theorem coordinateDerivative_scalar_slice {T t : ℝ} {f : Pressure}
    (hf : DifferentiableOn ℝ f (before T)) (ht : t ∈ Ico 0 T) (i : Fin 3) (x : Space) :
    coordinateDerivative i (fun y => f (y, t)) x = spacePartial i f (x, t) (before T) := by
  unfold coordinateDerivative spacePartial
  rw [(space_slice_hasFDerivAt hf ht x).fderiv]
  rfl

theorem coordinateDerivative_vector_slice {T t : ℝ} {f : Velocity}
    (hf : DifferentiableOn ℝ f (before T)) (ht : t ∈ Ico 0 T) (i j : Fin 3) (x : Space) :
    coordinateDerivative j (fun y => f (y, t) i) x = spacePartial j f (x, t) (before T) i := by
  let proj : Space →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hd := proj.hasFDerivAt.comp x (space_slice_hasFDerivAt hf ht x)
  have heq : fderiv ℝ (fun y => f (y, t) i) x =
      proj.comp ((fderivWithin ℝ f (before T) (x, t)).comp spaceAxis) := hd.fderiv
  unfold coordinateDerivative spacePartial
  rw [heq]
  rfl

noncomputable def scalarTimeDerivative (T : ℝ) (f : Pressure) (z : Spacetime) : ℝ :=
  fderivWithin ℝ f (before T) z (0, 1)

theorem time_slice_hasDerivWithinAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T t : ℝ} {f : Spacetime → F} (hf : DifferentiableOn ℝ f (before T))
    (ht : t ∈ Ico 0 T) (x : Space) :
    HasDerivWithinAt (fun r => f (x, r)) (fderivWithin ℝ f (before T) (x, t) (0, 1)) (Ico 0 T) t := by
  have hline : HasDerivAt (fun r : ℝ => (x, r)) ((0 : Space), 1) t := by
    simpa using HasDerivAt.prodMk (hasDerivAt_const t x) (hasDerivAt_id t)
  exact (hf (x, t) ((mem_before (x, t) T).mpr ht)).hasFDerivWithinAt.comp_hasDerivWithinAt
    t hline.hasDerivWithinAt (fun r hr => (mem_before (x, r) T).mpr hr)

theorem cell_time_change {T r b : ℝ} (hr : 0 ≤ r) (hrb : r ≤ b) (hbT : b < T)
    {f : Pressure} (hf : ContDiffOn ℝ ∞ f (before T)) (a : Space) :
    cellIntegral a (fun x => f (x, b)) - cellIntegral a (fun x => f (x, r)) =
      ∫ t in r..b, cellIntegral a (fun x => scalarTimeDerivative T f (x, t)) := by
  let D := scalarTimeDerivative T f
  have hD : ContinuousOn D (before T) :=
    ((smooth_fderiv_before hf).clm_apply contDiffOn_const).continuousOn
  have hsub : Icc r b ⊆ Ico 0 T := fun _ ht => ⟨hr.trans ht.1, ht.2.trans_lt hbT⟩
  have hfTC (x : Space) : (∫ t in r..b, D (x, t)) = f (x, b) - f (x, r) := by
    have hline : Continuous (fun t : ℝ => (x, t)) := continuous_const.prodMk continuous_id
    have hmap : MapsTo (fun t : ℝ => (x, t)) (Icc r b) (before T) :=
      fun t ht => (mem_before (x, t) T).mpr (hsub ht)
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hrb
      (hf.continuousOn.comp hline.continuousOn hmap) ?_
      ((hD.comp hline.continuousOn hmap).intervalIntegrable_of_Icc hrb)
    intro t ht
    have ht' : t ∈ Ico 0 T := hsub ⟨ht.1.le, ht.2.le⟩
    have hn : Ico 0 T ∈ 𝓝 t := mem_of_superset (Ioo_mem_nhds (hr.trans_lt ht.1) ht'.2) Ioo_subset_Ico_self
    exact (time_slice_hasDerivWithinAt (hf.differentiableOn (by simp)) ht' x).hasDerivAt hn
  have hbox : periodicCell a ×ˢ Icc r b ⊆ before T :=
    fun z hz => (mem_before z T).mpr (hsub hz.2)
  have hInt : IntegrableOn D (periodicCell a ×ˢ Icc r b)
      ((volume : Measure Space).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod]
    exact (hD.mono hbox).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hr' : r ∈ Ico 0 T := ⟨hr, hrb.trans_lt hbT⟩
  have hb' : b ∈ Ico 0 T := ⟨hr.trans hrb, hbT⟩
  calc
    _ = cellIntegral a (fun x => f (x, b) - f (x, r)) :=
      (cellIntegral_sub (smooth_space_slice hf hb').continuous (smooth_space_slice hf hr').continuous _).symm
    _ = ∫ x in periodicCell a, ∫ t in r..b, D (x, t) := by
      unfold cellIntegral
      simp_rw [hfTC]
    _ = ∫ x in periodicCell a, ∫ t in Icc r b, D (x, t) := by
      simp_rw [intervalIntegral.integral_of_le hrb, integral_Icc_eq_integral_Ioc]
    _ = ∫ z in periodicCell a ×ˢ Icc r b, D z ∂(volume : Measure Space).prod (volume : Measure ℝ) :=
      (setIntegral_prod _ hInt).symm
    _ = ∫ z in Icc r b ×ˢ periodicCell a, D z.swap ∂(volume : Measure ℝ).prod (volume : Measure Space) :=
      (setIntegral_prod_swap _ _ _).symm
    _ = ∫ t in r..b, cellIntegral a (fun x => D (x, t)) := by
      rw [setIntegral_prod (fun z : ℝ × Space => D z.swap) hInt.swap,
        intervalIntegral.integral_of_le hrb]
      simp [cellIntegral, integral_Icc_eq_integral_Ioc]

theorem prefix_cell_time_change {T b : ℝ} (hb : 0 ≤ b) (hbT : b < T)
    {f : Pressure} (hf : ContDiffOn ℝ ∞ f (before T)) (a : Space) :
    cellIntegral a (fun x => f (x, b)) - cellIntegral a (fun x => f (x, 0)) =
      ∫ t in 0..b, cellIntegral a (fun x => scalarTimeDerivative T f (x, t)) :=
  cell_time_change le_rfl hb hbT hf a

end NavierStokes
