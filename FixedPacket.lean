import EnergyBudget
import StoppingTree
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Testing the periodic equation against a fixed packet

For a smooth periodic solenoidal test, integration by parts transfers diffusion
and transport to the test. The coefficient variation is then controlled by the
initial energy and fixed test norms throughout the regular lifespan.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology NNReal

namespace NavierStokes

private theorem cellIntegral_second_derivative_pair {f g : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hfp : PeriodicScalar f)
    (hgp : PeriodicScalar g) (j : Fin 3) (a : Space) :
    cellIntegral a (fun x => coordinateDerivative j (coordinateDerivative j f) x * g x) =
      cellIntegral a (fun x => f x * coordinateDerivative j (coordinateDerivative j g) x) := by
  have hfirst := cellIntegral_coordinateDerivative_mul ((smooth_coordinateDerivative hf j).of_le (by simp))
    (hg.of_le (by simp)) (periodic_coordinateDerivative (hf.differentiable (by simp)) hfp j) hgp j a
  have hsecond := cellIntegral_coordinateDerivative_mul (hf.of_le (by simp))
    ((smooth_coordinateDerivative hg j).of_le (by simp)) hfp
    (periodic_coordinateDerivative (hg.differentiable (by simp)) hgp j) j a
  linarith

theorem cellIntegral_laplacian_pair {u φ : Space → Space} (hu : ContDiff ℝ ∞ u)
    (hφ : ContDiff ℝ ∞ φ) (hup : PeriodicField u) (hφp : PeriodicField φ) (a : Space) :
    cellIntegral a (fun x => dotVelocity (φ x) (spatialLaplacian u x)) =
      cellIntegral a (fun x => dotVelocity (u x) (spatialLaplacian φ x)) := by
  let du i j := coordinateDerivative j (coordinateDerivative j (fun x => u x i))
  let dv i j := coordinateDerivative j (coordinateDerivative j (fun x => φ x i))
  have huC i := smooth_velocity_component hu i
  have hvC i := smooth_velocity_component hφ i
  have hL (i j : Fin 3) : Continuous (fun x => du i j x * φ x i) :=
    (smooth_coordinateDerivative (smooth_coordinateDerivative (huC i) j) j).continuous.mul (hvC i).continuous
  have hR (i j : Fin 3) : Continuous (fun x => u x i * dv i j x) :=
    (huC i).continuous.mul (smooth_coordinateDerivative (smooth_coordinateDerivative (hvC i) j) j).continuous
  have hleft : (fun x => dotVelocity (φ x) (spatialLaplacian u x)) =
      fun x => ∑ i : Fin 3, ∑ j : Fin 3, du i j x * φ x i := by
    simp only [dotVelocity, spatialLaplacian, Finset.mul_sum, du, mul_comm]
  have hright : (fun x => dotVelocity (u x) (spatialLaplacian φ x)) =
      fun x => ∑ i : Fin 3, ∑ j : Fin 3, u x i * dv i j x := by
    simp only [dotVelocity, spatialLaplacian, Finset.mul_sum, dv]
  rw [hleft, hright, cellIntegral_sum a _ (fun i => continuous_finset_sum _ fun j _ => hL i j),
    cellIntegral_sum a _ (fun i => continuous_finset_sum _ fun j _ => hR i j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [cellIntegral_sum a _ (hL i), cellIntegral_sum a _ (hR i)]
  exact Finset.sum_congr rfl fun j _ => cellIntegral_second_derivative_pair (huC i) (hvC i)
    (fun x d => congrFun (hup x d) i) (fun x d => congrFun (hφp x d) i) j a

theorem cellIntegral_transport_pair {v u φ : Space → Space} (hv : ContDiff ℝ ∞ v)
    (hu : ContDiff ℝ ∞ u) (hφ : ContDiff ℝ ∞ φ) (hvp : PeriodicField v)
    (hup : PeriodicField u) (hφp : PeriodicField φ) (hdiv : ∀ x, spatialDivergence v x = 0)
    (a : Space) :
    cellIntegral a (fun x => dotVelocity (φ x) (transportVelocity v u x)) =
      -cellIntegral a (fun x => dotVelocity (u x) (transportVelocity v φ x)) := by
  have huC i := smooth_velocity_component hu i
  have hvC i := smooth_velocity_component hφ i
  have hdU i := (huC i).differentiable (by simp)
  have hdV i := (hvC i).differentiable (by simp)
  have hdot : ContDiff ℝ ∞ (fun x => dotVelocity (u x) (φ x)) :=
    ContDiff.sum fun i _ => (huC i).mul (hvC i)
  have hper : PeriodicScalar (fun x => dotVelocity (u x) (φ x)) := by
    intro x j
    change dotVelocity (u (x + basis j)) (φ (x + basis j)) = dotVelocity (u x) (φ x)
    rw [hup x j, hφp x j]
  have hproduct (j : Fin 3) (x : Space) :
      coordinateDerivative j (fun y => dotVelocity (u y) (φ y)) x =
        ∑ i, (coordinateDerivative j (fun y => u y i) x * φ x i +
          u x i * coordinateDerivative j (fun y => φ y i) x) := by
    unfold dotVelocity
    rw [coordinateDerivative_sum (fun i y => u y i * φ y i) (fun i => (hdU i).mul (hdV i))]
    exact Finset.sum_congr rfl fun i _ => coordinateDerivative_mul (hdU i) (hdV i) j x
  have hpoint (x : Space) : dotVelocity (φ x) (transportVelocity v u x) +
      dotVelocity (u x) (transportVelocity v φ x) =
        dotVelocity (v x) (spatialGradient (fun y => dotVelocity (u y) (φ y)) x) := by
    rw [show spatialGradient (fun y => dotVelocity (u y) (φ y)) x = fun j =>
      ∑ i, (coordinateDerivative j (fun y => u y i) x * φ x i +
        u x i * coordinateDerivative j (fun y => φ y i) x) from funext (fun j => hproduct j x)]
    simp only [dotVelocity, transportVelocity, Fin.sum_univ_three]
    ring
  have hzero := cellIntegral_div_free_gradient_zero hv hvp hdiv hdot hper a
  rw [← funext hpoint, cellIntegral_add
    (continuous_dotVelocity hφ.continuous (continuous_transportVelocity hv hu))
    (continuous_dotVelocity hu.continuous (continuous_transportVelocity hv hφ))] at hzero
  linarith

private theorem cell_momentum_test {ν : ℝ} {u ut φ : Space → Space} {p : Space → ℝ}
    (hu : ContDiff ℝ ∞ u) (hφ : ContDiff ℝ ∞ φ) (hp : ContDiff ℝ ∞ p)
    (hup : PeriodicField u) (hφp : PeriodicField φ) (hpp : PeriodicScalar p)
    (huDiv : ∀ x, spatialDivergence u x = 0) (hφDiv : ∀ x, spatialDivergence φ x = 0)
    (a : Space)
    (hmom : ∀ x, ut x = ν • spatialLaplacian u x - transportVelocity u u x - spatialGradient p x) :
    cellIntegral a (fun x => dotVelocity (φ x) (ut x)) =
      ν * cellIntegral a (fun x => dotVelocity (u x) (spatialLaplacian φ x)) +
        cellIntegral a (fun x => dotVelocity (u x) (transportVelocity u φ x)) := by
  let visc x := dotVelocity (φ x) (spatialLaplacian u x)
  let adv x := dotVelocity (φ x) (transportVelocity u u x)
  let press x := dotVelocity (φ x) (spatialGradient p x)
  have hv : Continuous (fun x => ν * visc x) := continuous_const.mul
    (continuous_dotVelocity hφ.continuous (continuous_spatialLaplacian hu))
  have ha : Continuous adv := continuous_dotVelocity hφ.continuous (continuous_transportVelocity hu hu)
  have hp' : Continuous press := continuous_dotVelocity hφ.continuous (continuous_spatialGradient hp)
  have hpoint : (fun x => dotVelocity (φ x) (ut x)) = fun x => ν * visc x - adv x - press x := by
    funext x
    rw [hmom]
    simp only [visc, adv, press, dotVelocity, Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hpoint, cellIntegral_sub (f := fun x => ν * visc x - adv x) (hv.sub ha) hp',
    cellIntegral_sub hv ha, cellIntegral_mul_const,
    show cellIntegral a visc = _ from cellIntegral_laplacian_pair hu hφ hup hφp a,
    show cellIntegral a adv = _ from cellIntegral_transport_pair hu hu hφ hup hup hφp huDiv a,
    show cellIntegral a press = 0 from cellIntegral_div_free_gradient_zero hφ hφp hφDiv hp hpp a]
  ring

noncomputable def packetCoefficient (a : Space) (φ : Space → Space) (u : Velocity) (t : ℝ) : ℝ :=
  cellIntegral a (fun x => dotVelocity (φ x) (u (x, t)))

theorem SolvesOn.packetCoefficient_change {T r b ν : ℝ} {u₀ φ : Space → Space}
    {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hφ : ContDiff ℝ ∞ φ) (hφp : PeriodicField φ) (hφDiv : ∀ x, spatialDivergence φ x = 0)
    (hr : 0 ≤ r) (hrb : r ≤ b) (hbT : b < T) (a : Space) :
    packetCoefficient a φ u b - packetCoefficient a φ u r =
      ∫ t in r..b, ν * cellIntegral a (fun x => dotVelocity (u (x, t)) (spatialLaplacian φ x)) +
        cellIntegral a (fun x => dotVelocity (u (x, t)) (transportVelocity (fun y => u (y, t)) φ x)) := by
  let f : Pressure := fun z => dotVelocity (φ z.1) (u z)
  have hφ' : ContDiff ℝ ∞ (fun z : Spacetime => φ z.1) := hφ.comp contDiff_fst
  have hf : ContDiffOn ℝ ∞ f (before T) := ContDiffOn.sum fun i _ =>
    (smooth_velocity_component hφ' i).contDiffOn.mul
      ((contDiff_apply ℝ ℝ i).comp_contDiffOn hu.velocitySmooth)
  rw [show packetCoefficient a φ u b - packetCoefficient a φ u r =
    cellIntegral a (fun x => f (x, b)) - cellIntegral a (fun x => f (x, r)) from rfl,
    cell_time_change hr hrb hbT hf a]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hrb] at ht
  have ht' : t ∈ Ico 0 T := ⟨hr.trans ht.1, ht.2.trans_lt hbT⟩
  have hD (x : Space) : scalarTimeDerivative T f (x, t) =
      dotVelocity (φ x) (timePartial u (x, t) (before T)) := by
    have hu' := time_slice_hasDerivWithinAt (hu.velocitySmooth.differentiableOn (by simp)) ht' x
    have hi (i : Fin 3) : HasDerivWithinAt (fun s => u (x, s) i)
        (timePartial u (x, t) (before T) i) (Ico 0 T) t :=
      (ContinuousLinearMap.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t hu'
    have hs : HasDerivWithinAt (fun q => f (x, q))
        (dotVelocity (φ x) (timePartial u (x, t) (before T))) (Ico 0 T) t :=
      HasDerivWithinAt.fun_sum (u := (Finset.univ : Finset (Fin 3)))
        (fun i _ => (hi i).const_mul (φ x i))
    have hactual := time_slice_hasDerivWithinAt (hf.differentiableOn (by simp)) ht' x
    have huniq := uniqueDiffOn_Ico 0 T t ht'
    exact (hactual.derivWithin huniq).symm.trans (hs.derivWithin huniq)
  simp_rw [hD]
  exact cell_momentum_test (smooth_space_slice hu.velocitySmooth ht') hφ
    (smooth_space_slice hu.pressureSmooth ht')
    (fun x i => hu.velocityPeriodic (x, t) ((mem_before (x, t) T).mpr ht') i) hφp
    (fun x i => hu.pressurePeriodic (x, t) ((mem_before (x, t) T).mpr ht') i)
    (fun x => (spatialDivergence_slice (hu.velocitySmooth.differentiableOn (by simp)) ht' x).trans
      (hu.solenoidal (x, t) ((mem_before (x, t) T).mpr ht'))) hφDiv a (spatial_momentum hu ht')

private theorem abs_dotVelocity_le (v w : Space) :
    |dotVelocity v w| ≤ Real.sqrt (squaredSpeed v) * Real.sqrt (squaredSpeed w) := by
  calc
    |dotVelocity v w| ≤ ∑ i, |v i * w i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |v i| * |w i| := by simp only [abs_mul]
    _ ≤ _ := by
      simpa only [squaredSpeed, sq_abs] using
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => |v i|) (fun i => |w i|)

private theorem memLp_sqrt_squaredSpeed {u : Space → Space} (hu : Continuous u) (a : Space) :
    MemLp (fun x => Real.sqrt (squaredSpeed (u x))) (ENNReal.ofReal 2) (volume.restrict (periodicCell a)) := by
  letI : IsFiniteMeasure ((volume : Measure Space).restrict (periodicCell a)) :=
    isFiniteMeasure_restrict.mpr (isCompact_Icc.measure_lt_top.ne)
  have hc := (smooth_squaredSpeed.continuous.comp hu).sqrt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
  refine MemLp.of_bound hc.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem (show MeasurableSet (periodicCell a) from measurableSet_Icc)] with x hx
  exact hC x hx

theorem abs_cellIntegral_dotVelocity_le {u v : Space → Space} (hu : Continuous u)
    (hv : Continuous v) (a : Space) :
    |cellIntegral a (fun x => dotVelocity (u x) (v x))| ≤
      Real.sqrt (cellEnergy a u) * Real.sqrt (cellEnergy a v) := by
  have hcu := (smooth_squaredSpeed.continuous.comp hu).sqrt
  have hcv := (smooth_squaredSpeed.continuous.comp hv).sqrt
  have integ := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall (fun x => Real.sqrt_nonneg (squaredSpeed (u x))))
    (Filter.Eventually.of_forall (fun x => Real.sqrt_nonneg (squaredSpeed (v x))))
    (memLp_sqrt_squaredSpeed hu a) (memLp_sqrt_squaredSpeed hv a)
  simp only [← Real.sqrt_eq_rpow, Real.rpow_two, Real.sq_sqrt (squaredSpeed_nonneg _)] at integ
  unfold cellEnergy cellIntegral
  exact (abs_integral_le_integral_abs).trans ((setIntegral_mono_on
    (cell_integrable (continuous_dotVelocity hu hv).abs a) (cell_integrable (hcu.mul hcv) a)
    measurableSet_Icc (fun x _ => abs_dotVelocity_le (u x) (v x))).trans integ)

private theorem abs_transport_test_le {u φ : Space → Space} {x : Space} {C : ℝ}
    (hC : ∀ i j, |coordinateDerivative j (fun y => φ y i) x| ≤ C) :
    |dotVelocity (u x) (transportVelocity u φ x)| ≤ (3 * C) * squaredSpeed (u x) := by
  have hneg := negative_strain_le (w := u x) hC
  have hpos := negative_strain_le (w := u x)
    (d := fun i j => -coordinateDerivative j (fun y => φ y i) x) (fun i j => by simpa only [abs_neg] using hC i j)
  apply abs_le.mpr
  change -dotVelocity (u x) (transportVelocity u φ x) ≤ _ at hneg
  exact ⟨by linarith only [hneg], by
    simpa only [dotVelocity, transportVelocity, mul_neg, Finset.sum_neg_distrib, neg_neg] using hpos⟩

theorem SolvesOn.packetCoefficient_sub_le {T r b ν : ℝ} {u₀ φ : Space → Space}
    {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν)
    (hφ : ContDiff ℝ ∞ φ) (hφp : PeriodicField φ) (hφDiv : ∀ x, spatialDivergence φ x = 0)
    (hr : 0 ≤ r) (hrb : r ≤ b) (hbT : b < T) (a : Space) {C : ℝ} (hC : 0 ≤ C)
    (hgrad : ∀ x ∈ periodicCell a, ∀ i j, |coordinateDerivative j (fun y => φ y i) x| ≤ C) :
    |packetCoefficient a φ u b - packetCoefficient a φ u r| ≤
      (ν * (Real.sqrt (cellEnergy a u₀) * Real.sqrt (cellEnergy a (spatialLaplacian φ))) +
        (3 * C) * cellEnergy a u₀) * (b - r) := by
  rw [hu.packetCoefficient_change hφ hφp hφDiv hr hrb hbT a, ← Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.mpr hrb)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  rw [uIoc_of_le hrb] at ht
  have ht' : t ∈ Ico 0 T := ⟨hr.trans ht.1.le, ht.2.trans_lt hbT⟩
  let w : Space → Space := fun x => u (x, t)
  have hw : ContDiff ℝ ∞ w := smooth_space_slice hu.velocitySmooth ht'
  have henergy : cellEnergy a w ≤ cellEnergy a u₀ := cellEnergy_le_initial hu hν ht' a
  let visc x := dotVelocity (w x) (spatialLaplacian φ x)
  let adv x := dotVelocity (w x) (transportVelocity w φ x)
  have hdiff : |cellIntegral a visc| ≤ Real.sqrt (cellEnergy a u₀) * Real.sqrt (cellEnergy a (spatialLaplacian φ)) :=
    (abs_cellIntegral_dotVelocity_le hw.continuous (continuous_spatialLaplacian hφ) a).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt henergy) (Real.sqrt_nonneg _))
  have hadv : |cellIntegral a adv| ≤ (3 * C) * cellEnergy a u₀ := by
    have ha : Continuous adv := continuous_dotVelocity hw.continuous (continuous_transportVelocity hw hφ)
    have hE : Continuous (fun x => (3 * C) * squaredSpeed (w x)) :=
      continuous_const.mul (smooth_squaredSpeed.continuous.comp hw.continuous)
    calc
      |cellIntegral a adv| ≤ cellIntegral a (fun x => |adv x|) := abs_integral_le_integral_abs
      _ ≤ cellIntegral a (fun x => (3 * C) * squaredSpeed (w x)) :=
        setIntegral_mono_on (cell_integrable ha.abs a) (cell_integrable hE a) measurableSet_Icc
          (fun x hx => abs_transport_test_le (u := w) (hgrad x hx))
      _ = (3 * C) * cellEnergy a w := cellIntegral_mul_const _ _ _
      _ ≤ (3 * C) * cellEnergy a u₀ := mul_le_mul_of_nonneg_left henergy (by positivity)
  change ‖ν * cellIntegral a visc + cellIntegral a adv‖ ≤ _
  rw [Real.norm_eq_abs]
  refine (abs_add_le _ _).trans (add_le_add ?_ hadv)
  rw [abs_mul, abs_of_nonneg hν]
  exact mul_le_mul_of_nonneg_left hdiff hν

theorem SolvesOn.exists_lipschitzOnWith_packetAmplitude {T ν : ℝ} {u₀ φ : Space → Space}
    {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν)
    (hφ : ContDiff ℝ ∞ φ) (hφp : PeriodicField φ) (hφDiv : ∀ x, spatialDivergence φ x = 0)
    (a : Space) : ∃ L : ℝ≥0, LipschitzOnWith L (fun t => |packetCoefficient a φ u t|) (Ico 0 T) := by
  let D (x : Space) (i j : Fin 3) := coordinateDerivative j (fun y => φ y i) x
  have hD : Continuous D := continuous_pi fun i => continuous_pi fun j =>
    (smooth_coordinateDerivative (smooth_velocity_component hφ i) j).continuous
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := periodicCell a) hD.continuousOn
  let C' := max C 0
  have hC' : 0 ≤ C' := le_max_right _ _
  have hgrad (x : Space) (hx : x ∈ periodicCell a) (i j : Fin 3) : |D x i j| ≤ C' :=
    (norm_le_pi_norm (D x i) j).trans ((norm_le_pi_norm (D x) i).trans ((hC x hx).trans (le_max_left _ _)))
  let L : ℝ≥0 := ⟨ν * (Real.sqrt (cellEnergy a u₀) * Real.sqrt (cellEnergy a (spatialLaplacian φ))) +
    (3 * C') * cellEnergy a u₀, by have := cellEnergy_nonneg a u₀; positivity⟩
  refine ⟨L, lipschitzOnWith_iff_dist_le_mul.2 ?_⟩
  intro r hr b hb
  wlog hrb : r ≤ b generalizing r b with hs
  · rw [dist_comm r b, dist_comm |packetCoefficient a φ u r| |packetCoefficient a φ u b|]
    exact hs b hb r hr (le_of_not_ge hrb)
  calc
    dist |packetCoefficient a φ u r| |packetCoefficient a φ u b| ≤
        |packetCoefficient a φ u b - packetCoefficient a φ u r| := by
      rw [Real.dist_eq, abs_sub_comm]
      exact abs_abs_sub_abs_le_abs_sub _ _
    _ ≤ (L : ℝ) * (b - r) := hu.packetCoefficient_sub_le hν hφ hφp hφDiv hr.1 hrb hb.2 a hC' hgrad
    _ = (L : ℝ) * dist r b := by rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hrb)]

theorem SolvesOn.finite_packetAmplitude_hits {V Label : Type*} [Finite Label]
    {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (a : Space)
    (φ : Label → Space → Space) (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hper : ∀ i, PeriodicField (φ i)) (hdiv : ∀ i x, spatialDivergence (φ i) x = 0)
    {time : V → ℝ} {label : V → Label} {lower upper : Label → ℝ}
    (htime : ∀ v, time v ∈ Ico 0 T) (hgap : ∀ i, lower i < upper i)
    (hhit : ∀ v, upper (label v) ≤ |packetCoefficient a (φ (label v)) u (time v)|)
    (hreset : ∀ v w, v ≠ w → label v = label w →
      ∃ r ∈ Icc (min (time v) (time w)) (max (time v) (time w)),
        |packetCoefficient a (φ (label v)) u r| ≤ lower (label v)) :
    (univ : Set V).Finite := by
  choose L hL using fun i => hu.exists_lipschitzOnWith_packetAmplitude hν (hφ i) (hper i) (hdiv i) a
  exact finite_of_hysteresis_hits L hL htime hgap hhit hreset

theorem SolvesOn.finite_packet_hits_below_frequency {V Label : Type*}
    {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (a : Space)
    (φ : Label → Space → Space) (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hper : ∀ i, PeriodicField (φ i)) (hdiv : ∀ i x, spatialDivergence (φ i) x = 0)
    {time : V → ℝ} {label : V → Label} {lower upper : Label → ℝ}
    (htime : ∀ v, time v ∈ Ico 0 T) (hgap : ∀ i, lower i < upper i)
    (hhit : ∀ v, upper (label v) ≤ |packetCoefficient a (φ (label v)) u (time v)|)
    (hreset : ∀ v w, v ≠ w → label v = label w →
      ∃ r ∈ Icc (min (time v) (time w)) (max (time v) (time w)),
        |packetCoefficient a (φ (label v)) u r| ≤ lower (label v))
    (frequency : Label → ℕ) (Q : ℕ) (hfinite : {i | frequency i ≤ Q}.Finite) :
    {v | frequency (label v) ≤ Q}.Finite := by
  let S : Set V := {v | frequency (label v) ≤ Q}
  let L : Set Label := {i | frequency i ≤ Q}
  let label' (v : S) : L := ⟨label v, v.property⟩
  letI : Fintype L := hfinite.fintype
  have hS : (univ : Set S).Finite := hu.finite_packetAmplitude_hits (Label := L) hν a
    (fun i => φ i) (fun i => hφ i) (fun i => hper i) (fun i => hdiv i)
    (time := fun v : S => time v) (label := label') (lower := fun i => lower i) (upper := fun i => upper i)
    (fun v => htime v) (fun i => hgap i) (fun v => hhit v)
    (fun v w hne heq => hreset v w (fun he => hne (Subtype.ext he)) (congrArg (fun i : L => i.1) heq))
  apply (hS.image (Subtype.val : S → V)).subset
  intro v hv
  exact ⟨⟨v, hv⟩, mem_univ _, rfl⟩

end NavierStokes
