import PeriodicIntegration

/-!
# Spatial cancellations for the difference energy estimate

All identities are for classical fields on a periodic cell. The pressure
and divergence-free transport cancel, while the viscosity gives a
nonpositive term.
-/

open MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

def dotVelocity (v w : Space) : ℝ := ∑ i, v i * w i

def squaredSpeed (w : Space) : ℝ := ∑ i, (w i) ^ 2

noncomputable def gradientSquared (w : Space → Space) (x : Space) : ℝ :=
  ∑ i, ∑ j, (coordinateDerivative j (fun y => w y i) x) ^ 2

theorem gradientSquared_nonneg (w : Space → Space) (x : Space) : 0 ≤ gradientSquared w x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

def PeriodicField (u : Space → Space) : Prop := ∀ x i, u (x + basis i) = u x

noncomputable def spatialDivergence (u : Space → Space) (x : Space) : ℝ :=
  ∑ j, coordinateDerivative j (fun y => u y j) x

noncomputable def transportVelocity (v w : Space → Space) (x : Space) : Space :=
  fun i => ∑ j, v x j * coordinateDerivative j (fun y => w y i) x

noncomputable def spatialLaplacian (w : Space → Space) (x : Space) : Space :=
  fun i => ∑ j, coordinateDerivative j (coordinateDerivative j (fun y => w y i)) x

noncomputable def spatialGradient (p : Space → ℝ) (x : Space) : Space :=
  fun j => coordinateDerivative j p x

theorem smooth_velocity_component {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {w : E → Space} (hw : ContDiff ℝ n w) (i : Fin 3) :
    ContDiff ℝ n (fun x => w x i) :=
  (contDiff_apply ℝ ℝ i).comp hw

theorem smooth_squaredSpeed : ContDiff ℝ ∞ squaredSpeed := by
  unfold squaredSpeed
  exact ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).pow 2

theorem squaredSpeed_nonneg (w : Space) : 0 ≤ squaredSpeed w :=
  Finset.sum_nonneg fun i _ => sq_nonneg (w i)

theorem eq_zero_of_squaredSpeed_zero {w : Space} (h : squaredSpeed w = 0) : w = 0 := by
  funext i
  have hi : (w i) ^ 2 ≤ squaredSpeed w :=
    Finset.single_le_sum (fun j _ => sq_nonneg (w j)) (Finset.mem_univ i)
  rw [h] at hi
  exact eq_zero_of_pow_eq_zero (le_antisymm hi (sq_nonneg (w i)))

theorem coordinateDerivative_squaredSpeed {w : Space → Space} (hw : ContDiff ℝ ∞ w)
    (j : Fin 3) (x : Space) :
    coordinateDerivative j (fun y => squaredSpeed (w y)) x =
      2 * ∑ i, w x i * coordinateDerivative j (fun y => w y i) x := by
  have hd (i : Fin 3) : Differentiable ℝ (fun y => w y i) :=
    (smooth_velocity_component hw i).differentiable (by simp)
  simp only [squaredSpeed, pow_two]
  rw [coordinateDerivative_sum (fun i y => w y i * w y i) (fun i => (hd i).mul (hd i)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [coordinateDerivative_mul (hd i) (hd i)]
  ring

theorem cellIntegral_div_free_gradient_zero {v : Space → Space} {f : Space → ℝ}
    (hv : ContDiff ℝ ∞ v) (hvp : PeriodicField v) (hdiv : ∀ x, spatialDivergence v x = 0)
    (hf : ContDiff ℝ ∞ f) (hfp : PeriodicScalar f) (a : Space) :
    cellIntegral a (fun x => dotVelocity (v x) (spatialGradient f x)) = 0 := by
  have hvc (j : Fin 3) := smooth_velocity_component hv j
  have hfp' (j : Fin 3) : PeriodicScalar (fun x => v x j) := fun x i => congrFun (hvp x i) j
  have hpart (j : Fin 3) :
      cellIntegral a (fun x => v x j * coordinateDerivative j f x) =
        -cellIntegral a (fun x => coordinateDerivative j (fun y => v y j) x * f x) := by
    have hip := cellIntegral_coordinateDerivative_mul ((hvc j).of_le (by simp))
      (hf.of_le (by simp)) (hfp' j) hfp j a
    linarith
  calc
    cellIntegral a (fun x => dotVelocity (v x) (spatialGradient f x)) =
        ∑ j, cellIntegral a (fun x => v x j * coordinateDerivative j f x) := by
      exact cellIntegral_sum a _ fun j => (hvc j).continuous.mul
        (continuous_coordinateDerivative (hf.of_le (by simp)) j)
    _ = ∑ j, -cellIntegral a (fun x => coordinateDerivative j (fun y => v y j) x * f x) :=
      Finset.sum_congr rfl fun j _ => hpart j
    _ = -cellIntegral a (fun x => ∑ j, coordinateDerivative j (fun y => v y j) x * f x) := by
      rw [Finset.sum_neg_distrib, cellIntegral_sum a (fun j x => coordinateDerivative j (fun y => v y j) x * f x) (fun j =>
        (continuous_coordinateDerivative ((hvc j).of_le (by simp)) j).mul hf.continuous)]
    _ = 0 := by
      have hz : (fun x => ∑ j, coordinateDerivative j (fun y => v y j) x * f x) = fun _ => 0 := by
        funext x
        rw [← Finset.sum_mul]
        exact (congrArg (fun z => z * f x) (hdiv x)).trans (zero_mul _)
      simp [hz, cellIntegral]

theorem cellIntegral_transport_work_zero {v w : Space → Space}
    (hv : ContDiff ℝ ∞ v) (hvp : PeriodicField v) (hdiv : ∀ x, spatialDivergence v x = 0)
    (hw : ContDiff ℝ ∞ w) (hwp : PeriodicField w) (a : Space) :
    cellIntegral a (fun x => dotVelocity (w x) (transportVelocity v w x)) = 0 := by
  have hfp : PeriodicScalar (fun x => squaredSpeed (w x)) :=
    fun x j => congrArg squaredSpeed (hwp x j)
  have hpoint (x : Space) : dotVelocity (w x) (transportVelocity v w x) =
      (1 / 2 : ℝ) * dotVelocity (v x) (spatialGradient (fun y => squaredSpeed (w y)) x) := by
    simp only [dotVelocity, transportVelocity, spatialGradient, coordinateDerivative_squaredSpeed hw,
      Fin.sum_univ_three]
    ring
  rw [show (fun x => dotVelocity (w x) (transportVelocity v w x)) = _ from funext hpoint,
    cellIntegral_mul_const, cellIntegral_div_free_gradient_zero (f := fun y => squaredSpeed (w y)) hv hvp hdiv
      (smooth_squaredSpeed.comp hw) hfp a, mul_zero]

theorem cellIntegral_viscous_work {w : Space → Space}
    (hw : ContDiff ℝ ∞ w) (hwp : PeriodicField w) (a : Space) :
    cellIntegral a (fun x => dotVelocity (w x) (spatialLaplacian w x)) =
      -cellIntegral a (gradientSquared w) := by
  have hwc (i : Fin 3) := smooth_velocity_component hw i
  have hwp' (i : Fin 3) : PeriodicScalar (fun x => w x i) := fun x j => congrFun (hwp x j) i
  have hpart (i j : Fin 3) :
      cellIntegral a (fun x => coordinateDerivative j (coordinateDerivative j (fun y => w y i)) x *
        w x i) = -cellIntegral a (fun x => (coordinateDerivative j (fun y => w y i) x) ^ 2) := by
    rw [cellIntegral_coordinateDerivative_mul ((smooth_coordinateDerivative (hwc i) j).of_le (by simp))
      ((hwc i).of_le (by simp))
      (periodic_coordinateDerivative ((hwc i).differentiable (by simp)) (hwp' i) j) (hwp' i) j a]
    simp only [pow_two]
  have hcont (i j : Fin 3) : Continuous (fun x =>
      coordinateDerivative j (coordinateDerivative j (fun y => w y i)) x * w x i) :=
    (smooth_coordinateDerivative (smooth_coordinateDerivative (hwc i) j) j).continuous.mul (hwc i).continuous
  have hpoint (x : Space) : dotVelocity (w x) (spatialLaplacian w x) =
      ∑ i, ∑ j, coordinateDerivative j (coordinateDerivative j (fun y => w y i)) x * w x i := by
    simp only [dotVelocity, spatialLaplacian, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
  have hcontSq (i j : Fin 3) : Continuous (fun x => (coordinateDerivative j (fun y => w y i) x) ^ 2) :=
    (smooth_coordinateDerivative (hwc i) j).continuous.pow 2
  change _ = -cellIntegral a (fun x => ∑ i : Fin 3, ∑ j : Fin 3,
    (coordinateDerivative j (fun y => w y i) x) ^ 2)
  rw [show (fun x => dotVelocity (w x) (spatialLaplacian w x)) = _ from funext hpoint,
    cellIntegral_sum a _ (fun i => continuous_finset_sum _ (fun j _ => hcont i j)),
    cellIntegral_sum a _ (fun i => continuous_finset_sum _ (fun j _ => hcontSq i j)),
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [cellIntegral_sum a _ (hcont i), cellIntegral_sum a _ (hcontSq i), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => hpart i j

theorem cellIntegral_viscous_work_nonpos {w : Space → Space}
    (hw : ContDiff ℝ ∞ w) (hwp : PeriodicField w) (a : Space) :
    cellIntegral a (fun x => dotVelocity (w x) (spatialLaplacian w x)) ≤ 0 := by
  rw [cellIntegral_viscous_work hw hwp]
  exact neg_nonpos.mpr (integral_nonneg (gradientSquared_nonneg w))

theorem negative_strain_le {w : Space} {d : Fin 3 → Fin 3 → ℝ} {C : ℝ}
    (hd : ∀ i j, |d i j| ≤ C) :
    -(∑ i, w i * ∑ j, w j * d i j) ≤ 3 * C * squaredSpeed w := by
  have hpair (i j : Fin 3) : -(w i * (w j * d i j)) ≤ C * ((w i ^ 2 + w j ^ 2) / 2) := by
    have hw : |w i| * |w j| ≤ (w i ^ 2 + w j ^ 2) / 2 := by
      nlinarith [sq_nonneg (|w i| - |w j|), sq_abs (w i), sq_abs (w j)]
    calc
      -(w i * (w j * d i j)) ≤ |-(w i * (w j * d i j))| := le_abs_self _
      _ = (|w i| * |w j|) * |d i j| := by simp [abs_mul, mul_assoc]
      _ ≤ ((w i ^ 2 + w j ^ 2) / 2) * C :=
        mul_le_mul hw (hd i j) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  calc
    -(∑ i, w i * ∑ j, w j * d i j) = ∑ i, ∑ j, -(w i * (w j * d i j)) := by
      simp only [Finset.mul_sum, Finset.sum_neg_distrib]
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, C * ((w i ^ 2 + w j ^ 2) / 2) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
    _ = _ := by simp only [squaredSpeed, Fin.sum_univ_three]; ring

theorem continuous_dotVelocity {E : Type*} [TopologicalSpace E] {f g : E → Space}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => dotVelocity (f x) (g x)) :=
  continuous_finset_sum _ fun i _ => (continuous_apply i |>.comp hf).mul (continuous_apply i |>.comp hg)

theorem continuous_transportVelocity {v w : Space → Space} (hv : ContDiff ℝ ∞ v)
    (hw : ContDiff ℝ ∞ w) : Continuous (transportVelocity v w) := by
  apply continuous_pi
  intro i
  exact continuous_finset_sum _ fun j _ => (smooth_velocity_component hv j).continuous.mul
    (smooth_coordinateDerivative (smooth_velocity_component hw i) j).continuous

theorem continuous_spatialLaplacian {w : Space → Space} (hw : ContDiff ℝ ∞ w) :
    Continuous (spatialLaplacian w) := by
  apply continuous_pi
  intro i
  exact continuous_finset_sum _ fun j _ =>
    (smooth_coordinateDerivative (smooth_coordinateDerivative (smooth_velocity_component hw i) j) j).continuous

theorem continuous_spatialGradient {r : Space → ℝ} (hr : ContDiff ℝ ∞ r) :
    Continuous (spatialGradient r) :=
  continuous_pi fun j => (smooth_coordinateDerivative hr j).continuous

theorem cell_kinetic_work {ν : ℝ} {u ut : Space → Space} {p : Space → ℝ}
    (hu : ContDiff ℝ ∞ u) (hp : ContDiff ℝ ∞ p) (hup : PeriodicField u)
    (hpp : PeriodicScalar p) (hdiv : ∀ x, spatialDivergence u x = 0) (a : Space)
    (heq : ∀ x, ut x = ν • spatialLaplacian u x - transportVelocity u u x - spatialGradient p x) :
    cellIntegral a (fun x => dotVelocity (u x) (ut x)) =
      -ν * cellIntegral a (gradientSquared u) := by
  let visc x := dotVelocity (u x) (spatialLaplacian u x)
  let adv x := dotVelocity (u x) (transportVelocity u u x)
  let press x := dotVelocity (u x) (spatialGradient p x)
  have hv : Continuous visc := continuous_dotVelocity hu.continuous (continuous_spatialLaplacian hu)
  have ha : Continuous adv := continuous_dotVelocity hu.continuous (continuous_transportVelocity hu hu)
  have hp' : Continuous press := continuous_dotVelocity hu.continuous (continuous_spatialGradient hp)
  have hpoint : (fun x => dotVelocity (u x) (ut x)) = fun x => ν * visc x - adv x - press x := by
    funext x
    rw [heq]
    simp only [visc, adv, press, dotVelocity, Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hv' : Continuous (fun x => ν * visc x) := continuous_const.mul hv
  rw [hpoint, cellIntegral_sub (f := fun x => ν * visc x - adv x) (hv'.sub ha) hp',
    cellIntegral_sub hv' ha, cellIntegral_mul_const,
    show cellIntegral a visc = _ from cellIntegral_viscous_work hu hup a,
    show cellIntegral a adv = 0 from cellIntegral_transport_work_zero hu hup hdiv hu hup a,
    show cellIntegral a press = 0 from cellIntegral_div_free_gradient_zero hu hup hdiv hp hpp a]
  ring

/-- The strain of the reference solution bounds the rate of difference energy. -/
theorem relative_cell_work_le {ν C : ℝ} {u v w wt : Space → Space} {r : Space → ℝ}
    (hν : 0 ≤ ν) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w)
    (hr : ContDiff ℝ ∞ r) (hup : PeriodicField u) (hwp : PeriodicField w) (hrp : PeriodicScalar r)
    (hUd : ∀ x, spatialDivergence u x = 0) (hWd : ∀ x, spatialDivergence w x = 0)
    (a : Space) (hC : ∀ x ∈ periodicCell a, ∀ i j, |coordinateDerivative j (fun y => v y i) x| ≤ C)
    (hwt : ∀ x, wt x = ν • spatialLaplacian w x - transportVelocity u w x -
      transportVelocity w v x - spatialGradient r x) :
    cellIntegral a (fun x => dotVelocity (w x) (wt x)) ≤
      (3 * C) * cellIntegral a (fun x => squaredSpeed (w x)) := by
  let visc x := dotVelocity (w x) (spatialLaplacian w x)
  let adv x := dotVelocity (w x) (transportVelocity u w x)
  let str x := dotVelocity (w x) (transportVelocity w v x)
  let press x := dotVelocity (w x) (spatialGradient r x)
  let power x := squaredSpeed (w x)
  have hvC : Continuous visc := continuous_dotVelocity hw.continuous (continuous_spatialLaplacian hw)
  have haC : Continuous adv := continuous_dotVelocity hw.continuous (continuous_transportVelocity hu hw)
  have hsC : Continuous str := continuous_dotVelocity hw.continuous (continuous_transportVelocity hw hv)
  have hpC : Continuous press := continuous_dotVelocity hw.continuous (continuous_spatialGradient hr)
  have heC : Continuous power := (smooth_squaredSpeed.comp hw).continuous
  have hstr : -cellIntegral a str ≤ (3 * C) * cellIntegral a power := by
    calc
      _ = cellIntegral a (fun x => -str x) := (integral_neg str).symm
      _ ≤ cellIntegral a (fun x => (3 * C) * power x) :=
        setIntegral_mono_on (cell_integrable hsC.neg a) (cell_integrable (continuous_const.mul heC) a)
          measurableSet_Icc (fun x hx => negative_strain_le (hC x hx))
      _ = _ := cellIntegral_mul_const _ _ _
  have hvis : cellIntegral a visc ≤ 0 := cellIntegral_viscous_work_nonpos hw hwp a
  have hadv : cellIntegral a adv = 0 := cellIntegral_transport_work_zero hu hup hUd hw hwp a
  have hpres : cellIntegral a press = 0 := cellIntegral_div_free_gradient_zero hw hwp hWd hr hrp a
  have hpoint (x : Space) : dotVelocity (w x) (wt x) = ν * visc x - adv x - str x - press x := by
    rw [hwt]
    simp only [visc, adv, str, press, dotVelocity, Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hEq : cellIntegral a (fun x => dotVelocity (w x) (wt x)) =
      ν * cellIntegral a visc - cellIntegral a adv - cellIntegral a str - cellIntegral a press := by
    rw [show (fun x => dotVelocity (w x) (wt x)) = _ from funext hpoint]
    rw [cellIntegral_sub (f := fun x => ν * visc x - adv x - str x) (g := press)
        (((continuous_const.mul hvC).sub haC).sub hsC) hpC,
      cellIntegral_sub (f := fun x => ν * visc x - adv x) (g := str) ((continuous_const.mul hvC).sub haC) hsC,
      cellIntegral_sub (f := fun x => ν * visc x) (g := adv) (continuous_const.mul hvC) haC,
      cellIntegral_mul_const]
  rw [hEq, hadv, hpres]
  linarith [mul_nonpos_of_nonneg_of_nonpos hν hvis]

end NavierStokes
