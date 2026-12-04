import OptionB
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integration by parts on a periodic cell

The cell may have any lower corner. Integration in the differentiated
coordinate is the ordinary interval integral of a one-period derivative.
-/

open MeasureTheory Set
open scoped ContDiff Topology

namespace NavierStokes

def PeriodicScalar (f : Space → ℝ) : Prop :=
  ∀ x i, f (x + basis i) = f x

def periodicCell (a : Space) : Set Space := Icc a (a + 1)

noncomputable def cellIntegral (a : Space) (f : Space → ℝ) : ℝ :=
  ∫ x in periodicCell a, f x

noncomputable def coordinateDerivative (i : Fin 3) (f : Space → ℝ) (x : Space) : ℝ :=
  fderiv ℝ f x (basis i)

theorem cell_integrable {f : Space → ℝ} (hf : Continuous f) (a : Space) :
    IntegrableOn f (periodicCell a) :=
  hf.continuousOn.integrableOn_compact isCompact_Icc

theorem cellIntegral_sum {ι : Type*} [Fintype ι] (a : Space) (f : ι → Space → ℝ)
    (hf : ∀ i, Continuous (f i)) :
    cellIntegral a (fun x => ∑ i, f i x) = ∑ i, cellIntegral a (f i) :=
  integral_finset_sum _ fun i _ => cell_integrable (hf i) a

theorem cellIntegral_add {f g : Space → ℝ} (hf : Continuous f) (hg : Continuous g) (a : Space) :
    cellIntegral a (fun x => f x + g x) = cellIntegral a f + cellIntegral a g :=
  integral_add (cell_integrable hf a) (cell_integrable hg a)

theorem cellIntegral_sub {f g : Space → ℝ} (hf : Continuous f) (hg : Continuous g) (a : Space) :
    cellIntegral a (fun x => f x - g x) = cellIntegral a f - cellIntegral a g :=
  integral_sub (cell_integrable hf a) (cell_integrable hg a)

theorem cellIntegral_mul_const (a : Space) (c : ℝ) (f : Space → ℝ) :
    cellIntegral a (fun x => c * f x) = c * cellIntegral a f :=
  integral_const_mul c f

theorem continuous_coordinateDerivative {f : Space → ℝ} (hf : ContDiff ℝ 1 f) (i : Fin 3) :
    Continuous (coordinateDerivative i f) :=
  (hf.continuous_fderiv (by decide)).clm_apply continuous_const

theorem smooth_coordinateDerivative {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    ContDiff ℝ ∞ (coordinateDerivative i f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem periodic_fderiv_basis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space → E} (hf : Differentiable ℝ f) (hp : ∀ x j, f (x + basis j) = f x)
    (i : Fin 3) : ∀ x j, fderiv ℝ f (x + basis j) (basis i) = fderiv ℝ f x (basis i) := by
  intro x j
  have hShift : (fun y => f (y + basis j)) = f := funext fun y => hp y j
  have hd := ((hf (x + basis j)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const (basis j))).fderiv
  change fderiv ℝ (fun y => f (y + basis j)) x = _ at hd
  rw [hShift] at hd
  exact (congrArg (fun L : Space →L[ℝ] E => L (basis i)) hd).symm

theorem periodic_coordinateDerivative {f : Space → ℝ} (hf : Differentiable ℝ f)
    (hp : PeriodicScalar f) (i : Fin 3) : PeriodicScalar (coordinateDerivative i f) :=
  periodic_fderiv_basis hf hp i

theorem coordinateDerivative_mul {f g : Space → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (i : Fin 3) (x : Space) :
    coordinateDerivative i (fun y => f y * g y) x =
      coordinateDerivative i f x * g x + f x * coordinateDerivative i g x := by
  have hd := ((hf x).hasFDerivAt.mul (hg x).hasFDerivAt).fderiv
  have hv := congrArg (fun L : Space →L[ℝ] ℝ => L (basis i)) hd
  simpa [coordinateDerivative, mul_comm, add_comm] using hv

theorem coordinateDerivative_sum {ι : Type*} [Fintype ι] (f : ι → Space → ℝ)
    (hf : ∀ j, Differentiable ℝ (f j)) (i : Fin 3) (x : Space) :
    coordinateDerivative i (fun y => ∑ j, f j y) x = ∑ j, coordinateDerivative i (f j) x := by
  unfold coordinateDerivative
  rw [fderiv_fun_sum (fun j _ => hf j x)]
  exact ContinuousLinearMap.sum_apply _ _ _

private theorem insertNth_eq_add (i : Fin 3) (y : Fin 2 → ℝ) (t : ℝ) :
    i.insertNth t y = i.insertNth 0 y + t • basis i := by
  rw [funext_iff, i.forall_iff_succAbove]
  constructor
  · simp [basis]
  · intro j
    simp [basis, Fin.succAbove_ne]

/-- A derivative of a periodic Banach-valued function has zero integral over one cell. -/
theorem cellIntegral_fderiv_basis_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : Space → E} (hf : ContDiff ℝ 1 f)
    (hp : ∀ x j, f (x + basis j) = f x) (i : Fin 3) (a : Space) :
    (∫ x in periodicCell a, fderiv ℝ f x (basis i)) = 0 := by
  let g x := fderiv ℝ f x (basis i)
  change (∫ x in periodicCell a, g x) = 0
  let e : ℝ × (Fin 2 → ℝ) ≃ᵐ Space := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
  have hem : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm _
  let J := Icc (a i) (a i + 1)
  let K := Icc (a ∘ i.succAbove) ((a + 1) ∘ i.succAbove)
  have heπ : e ⁻¹' periodicCell a = J ×ˢ K := by
    exact ((Fin.insertNthOrderIso (fun _ => ℝ) i).preimage_Icc _ _).trans (Icc_prod_eq _ _)
  have hcont : Continuous g := (hf.continuous_fderiv (by decide)).clm_apply continuous_const
  have hInt : IntegrableOn (fun z => g (e z)) (J ×ˢ K) (volume : Measure (ℝ × (Fin 2 → ℝ))) := by
    have hh : IntegrableOn g (periodicCell a) := hcont.continuousOn.integrableOn_compact isCompact_Icc
    rwa [← hem.integrableOn_comp_preimage e.measurableEmbedding, heπ] at hh
  rw [← hem.map_eq, setIntegral_map_equiv, heπ, Measure.volume_eq_prod]
  rw [← setIntegral_prod_swap, setIntegral_prod]
  · have hinner (y : Fin 2 → ℝ) : (∫ t in J, g (e (t, y))) = 0 := by
      have heq : (fun t : ℝ => i.insertNth t y) = (fun t => i.insertNth 0 y + t • basis i) :=
        funext (insertNth_eq_add i y)
      have hcurve (t : ℝ) : HasDerivAt (fun r => i.insertNth r y) (basis i) t := by
        rw [heq]
        simpa using (((hasDerivAt_id t).smul_const (basis i)).const_add (i.insertNth 0 y))
      have hderiv (t : ℝ) : HasDerivAt (fun r => f (e (r, y))) (g (e (t, y))) t :=
        ((hf.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt t (hcurve t))
      have hc' : Continuous (fun r : ℝ => e (r, y)) := by
        change Continuous (fun r : ℝ => (i.insertNth r y : Space))
        rw [heq]
        fun_prop
      have hc : Continuous (fun r => g (e (r, y))) := hcont.comp hc'
      have hperiod : e (a i + 1, y) = e (a i, y) + basis i := by
        change i.insertNth (a i + 1) y = i.insertNth (a i) y + basis i
        rw [insertNth_eq_add i y (a i + 1), insertNth_eq_add i y (a i), add_smul, one_smul, add_assoc]
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hderiv t) (hc.intervalIntegrable (a i) (a i + 1))
      rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc] at hFTC
      simpa only [J, hperiod, hp (e (a i, y)) i, sub_self] using hFTC
    change (∫ y in K, ∫ t in J, g (e (t, y))) = 0
    simp_rw [hinner, integral_zero]
  · exact hInt.swap

/-- A scalar derivative in a coordinate direction has zero integral over one cell. -/
theorem cellIntegral_coordinateDerivative_zero {f : Space → ℝ}
    (hf : ContDiff ℝ 1 f) (hp : PeriodicScalar f) (i : Fin 3) (a : Space) :
    cellIntegral a (coordinateDerivative i f) = 0 :=
  cellIntegral_fderiv_basis_zero hf hp i a

/-- The boundary terms of two periodic factors cancel on every unit cell. -/
theorem cellIntegral_coordinateDerivative_mul {f g : Space → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hfp : PeriodicScalar f) (hgp : PeriodicScalar g)
    (i : Fin 3) (a : Space) :
    cellIntegral a (fun x => coordinateDerivative i f x * g x) =
      -cellIntegral a (fun x => f x * coordinateDerivative i g x) := by
  have hp : PeriodicScalar (fun x => f x * g x) := by
    intro x j
    change f (x + basis j) * g (x + basis j) = f x * g x
    rw [hfp x j, hgp x j]
  have hz := cellIntegral_coordinateDerivative_zero (hf.mul hg) hp i a
  have hprod : coordinateDerivative i (fun x => f x * g x) =
      (fun x => coordinateDerivative i f x * g x + f x * coordinateDerivative i g x) :=
    funext (coordinateDerivative_mul (hf.differentiable (by decide)) (hg.differentiable (by decide)) i)
  rw [hprod] at hz
  rw [cellIntegral_add (f := fun x => coordinateDerivative i f x * g x)
    (g := fun x => f x * coordinateDerivative i g x)
    ((continuous_coordinateDerivative hf i).mul hg.continuous)
    (hf.continuous.mul (continuous_coordinateDerivative hg i))] at hz
  linarith

end NavierStokes
