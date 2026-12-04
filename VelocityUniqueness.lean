import RelativeMomentum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Smooth periodic velocity uniqueness

The difference is tested against itself on a translated unit cell. The
spatial work estimate and an exponential integrating factor imply that
its energy vanishes throughout every common regular prefix.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NavierStokes

private noncomputable def weightedEnergy (K : ℝ) (w : Velocity) (z : Spacetime) : ℝ :=
  Real.exp (-K * z.2) * squaredSpeed (w z)

private theorem smooth_weightedEnergy {T K : ℝ} {w : Velocity}
    (hw : ContDiffOn ℝ ∞ w (before T)) : ContDiffOn ℝ ∞ (weightedEnergy K w) (before T) :=
  (Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd)).contDiffOn.mul
    (smooth_squaredSpeed.comp_contDiffOn hw)

private theorem weightedEnergy_timeDerivative {T t K : ℝ} {w : Velocity}
    (hw : ContDiffOn ℝ ∞ w (before T)) (ht : t ∈ Ico 0 T) (x : Space) :
    scalarTimeDerivative T (weightedEnergy K w) (x, t) = Real.exp (-K * t) *
      (2 * dotVelocity (w (x, t)) (timePartial w (x, t) (before T)) - K * squaredSpeed (w (x, t))) := by
  have hpow := hasDerivWithinAt_squaredSpeed (hw.differentiableOn (by simp)) ht x
  have hweight : HasDerivAt (fun r : ℝ => Real.exp (-K * r)) (-K * Real.exp (-K * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-K)).exp
  have hprod := hweight.hasDerivWithinAt.mul hpow
  have hD := time_slice_hasDerivWithinAt ((smooth_weightedEnergy (K := K) hw).differentiableOn (by simp)) ht x
  have hunique := uniqueDiffOn_Ico 0 T t ht
  have heq := hD.derivWithin hunique |>.symm.trans (hprod.derivWithin hunique)
  change scalarTimeDerivative T (weightedEnergy K w) (x, t) = _ at heq
  rw [heq]
  ring

private theorem cell_mem_nhds_center (x : Space) :
    periodicCell (x - fun _ => (1 / 2 : ℝ)) ∈ 𝓝 x := by
  let a : Space := x - fun _ => (1 / 2 : ℝ)
  let G := (univ : Set (Fin 3)).pi fun i => Ioo (a i) (a i + 1)
  have ho : IsOpen G := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hx : x ∈ G := by
    intro i _
    change x i - 1 / 2 < x i ∧ x i < x i - 1 / 2 + 1
    constructor <;> linarith
  refine mem_of_superset (ho.mem_nhds hx) ?_
  intro y hy
  exact ⟨fun i => (hy i (mem_univ i)).1.le, fun i => (hy i (mem_univ i)).2.le⟩

private theorem velocity_zero_of_cell_energy_zero {a x : Space} {w : Space → Space}
    (hw : Continuous w) (hcell : periodicCell a ∈ 𝓝 x)
    (hzero : cellIntegral a (fun y => squaredSpeed (w y)) = 0) : w x = 0 := by
  let F y := squaredSpeed (w y)
  have hF : Continuous F := smooth_squaredSpeed.continuous.comp hw
  have ha := (integral_eq_zero_iff_of_nonneg (fun y => squaredSpeed_nonneg (w y))
    (cell_integrable hF a)).mp hzero
  apply eq_zero_of_squaredSpeed_zero
  by_contra hx
  have hx' : 0 < F x := lt_of_le_of_ne (squaredSpeed_nonneg (w x)) (Ne.symm hx)
  have ho : IsOpen {y | 0 < F y} := isOpen_lt continuous_const hF
  have hn : {y | 0 < F y} ∩ periodicCell a ∈ 𝓝 x := inter_mem (ho.mem_nhds hx') hcell
  have hnot : ∀ᵐ y ∂volume.restrict (periodicCell a), ¬ 0 < F y := by
    filter_upwards [ha] with y hy
    exact fun h => h.ne' hy
  have hnull : (volume.restrict (periodicCell a)) {y | 0 < F y} = 0 := by
    simpa only [not_not] using ae_iff.mp hnot
  rw [Measure.restrict_apply ho.measurableSet] at hnull
  exact ((volume : Measure Space).measure_pos_of_mem_nhds hn).ne' hnull

/-- Smooth solutions with the same initial velocity agree throughout a common regular prefix. -/
theorem velocity_eq_on_before {T ν : ℝ} {u₀ : Space → Space} {u v : Velocity} {p q : Pressure}
    (hν : 0 ≤ ν) (hu : SolvesOn (before T) ν u₀ u p) (hv : SolvesOn (before T) ν u₀ v q) :
    EqOn u v (before T) := by
  intro z hz
  let b := z.2
  let a : Space := z.1 - fun _ => 1 / 2
  let w : Velocity := fun y => u y - v y
  let D := before T
  have hb : 0 ≤ b := ((mem_before z T).mp hz).1
  have hbT : b < T := ((mem_before z T).mp hz).2
  have hw : ContDiffOn ℝ ∞ w D := hu.velocitySmooth.sub hv.velocitySmooth
  have hbox : periodicCell a ×ˢ Icc 0 b ⊆ D :=
    fun y hy => (mem_before y T).mpr ⟨hy.2.1, hy.2.2.trans_lt hbT⟩
  let gradientBound (y : Spacetime) :=
    ∑ i : Fin 3, ∑ j : Fin 3, |spacePartial j v y D i|
  have hcontinuous : ContinuousOn gradientBound D := by
    apply continuousOn_finset_sum
    intro i _
    apply continuousOn_finset_sum
    intro j _
    exact ((continuous_apply i).comp_continuousOn
      (smooth_spacePartial_before hv.velocitySmooth j).continuousOn).abs
  obtain ⟨C, hUpper⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (periodicCell a ×ˢ Icc 0 b))
    |>.bddAbove_image (hcontinuous.mono hbox)
  have hgradient (t : ℝ) (ht : t ∈ Icc 0 b) (x : Space) (hx : x ∈ periodicCell a) (i j : Fin 3) :
      |coordinateDerivative j (fun y => v (y, t) i) x| ≤ C := by
    have ht' : t ∈ Ico 0 T := ⟨ht.1, ht.2.trans_lt hbT⟩
    rw [coordinateDerivative_vector_slice (hv.velocitySmooth.differentiableOn (by simp)) ht' i j]
    exact (Finset.single_le_sum (fun k _ => abs_nonneg (spacePartial k v (x, t) D i)) (Finset.mem_univ j)).trans
      ((Finset.single_le_sum (fun l _ => Finset.sum_nonneg fun k _ => abs_nonneg (spacePartial k v (x, t) D l))
        (Finset.mem_univ i)).trans (hUpper ⟨(x, t), ⟨hx, ht⟩, rfl⟩))
  let K := 6 * C
  have hnonpos (t : ℝ) (ht : t ∈ Icc 0 b) :
      cellIntegral a (fun x => scalarTimeDerivative T (weightedEnergy K w) (x, t)) ≤ 0 := by
    have ht' : t ∈ Ico 0 T := ⟨ht.1, ht.2.trans_lt hbT⟩
    let U := fun x => u (x, t)
    let V := fun x => v (x, t)
    let W := fun x => w (x, t)
    let R := fun x => p (x, t) - q (x, t)
    let G x := dotVelocity (w (x, t)) (timePartial w (x, t) D)
    let E x := squaredSpeed (w (x, t))
    have hU := smooth_space_slice hu.velocitySmooth ht'
    have hV := smooth_space_slice hv.velocitySmooth ht'
    have hW := smooth_space_slice hw ht'
    have hR := smooth_space_slice (hu.pressureSmooth.sub hv.pressureSmooth) ht'
    have hUp : PeriodicField U := fun x i => hu.velocityPeriodic (x, t) ((mem_before (x, t) T).mpr ht') i
    have hWp : PeriodicField W := by
      intro x i
      have hh := (mem_before (x, t) T).mpr ht'
      exact congrArg₂ (· - ·) (hu.velocityPeriodic (x, t) hh i) (hv.velocityPeriodic (x, t) hh i)
    have hRp : PeriodicScalar R := by
      intro x i
      have hh := (mem_before (x, t) T).mpr ht'
      exact congrArg₂ (· - ·) (hu.pressurePeriodic (x, t) hh i) (hv.pressurePeriodic (x, t) hh i)
    have hUd (x : Space) : spatialDivergence U x = 0 :=
      (spatialDivergence_slice (hu.velocitySmooth.differentiableOn (by simp)) ht' x).trans
        (hu.solenoidal (x, t) ((mem_before (x, t) T).mpr ht'))
    have hwork : cellIntegral a G ≤ (3 * C) * cellIntegral a E :=
      relative_cell_work_le hν hU hV hW hR hUp hWp hRp hUd
        (relative_spatial_divergence_zero hu hv ht') a (hgradient t ht) (relative_momentum hu hv ht')
    have hGC : Continuous G := by
      have hpartial : ContDiffOn ℝ ∞ (fun y => timePartial w y D) D :=
        (smooth_fderiv_before hw).clm_apply contDiffOn_const
      have htC := (smooth_space_slice hpartial ht').continuous
      exact continuous_finset_sum _ fun i _ =>
        ((continuous_apply i).comp hW.continuous).mul ((continuous_apply i).comp htC)
    have hEC : Continuous E := (smooth_squaredSpeed.comp hW).continuous
    rw [show (fun x => scalarTimeDerivative T (weightedEnergy K w) (x, t)) =
      (fun x => Real.exp (-K * t) * (2 * G x - K * E x)) from funext (weightedEnergy_timeDerivative hw ht'),
      cellIntegral_mul_const, cellIntegral_sub (f := fun x => 2 * G x) (g := fun x => K * E x)
        (continuous_const.mul hGC) (continuous_const.mul hEC), cellIntegral_mul_const, cellIntegral_mul_const]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by dsimp [K]; linarith)
  have htime := prefix_cell_time_change hb hbT (smooth_weightedEnergy (K := K) hw) a
  have hstart : cellIntegral a (fun x => weightedEnergy K w (x, 0)) = 0 := by
    have hzero (x : Space) : w (x, 0) = 0 := by simp [w, hu.initial, hv.initial]
    simp [cellIntegral, weightedEnergy, squaredSpeed, hzero]
  have hfinal : cellIntegral a (fun x => squaredSpeed (w (x, b))) = 0 := by
    rw [hstart, sub_zero] at htime
    have hI : (∫ t in 0..b, cellIntegral a (fun x => scalarTimeDerivative T (weightedEnergy K w) (x, t))) ≤ 0 := by
      apply neg_nonneg.mp
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_nonneg hb (fun t ht => neg_nonneg.mpr (hnonpos t ht))
    have h' := htime.le.trans hI
    change cellIntegral a (fun x => Real.exp (-K * b) * squaredSpeed (w (x, b))) ≤ 0 at h'
    rw [cellIntegral_mul_const] at h'
    exact le_antisymm (nonpos_of_mul_nonpos_right h' (Real.exp_pos _))
      (integral_nonneg fun x => squaredSpeed_nonneg _)
  have hwz := velocity_zero_of_cell_energy_zero
    (smooth_space_slice hw (show b ∈ Ico 0 T from ⟨hb, hbT⟩)).continuous (cell_mem_nhds_center z.1) hfinal
  exact sub_eq_zero.mp hwz

theorem periodic_velocity_uniqueness : PeriodicVelocityUniqueness := by
  intro T S ν hν u₀ u v p q hu hv z hz
  have hmin : z ∈ before (min T S) :=
    (mem_before z _).mpr ⟨((mem_before z T).mp hz.1).1,
      lt_min ((mem_before z T).mp hz.1).2 ((mem_before z S).mp hz.2).2⟩
  exact velocity_eq_on_before hν.le (hu.restrict_before (min_le_left ..))
    (hv.restrict_before (min_le_right ..)) hmin

end NavierStokes
