import RootRelativeParabolicTestAdmissibility
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

open Filter MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

/-- A classical pressure gradient pairs to zero with a compactly
    supported solenoidal test on a spatial slice. -/
theorem integral_dotVelocity_pressureGradient_eq_zero
    {p : Space → ℝ} {φ : Space → Space} (hp : ContDiff ℝ 1 p) (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (hdiv : ∀ x, spatialDivergence φ x = 0) :
    (∫ x : Space, dotVelocity (spatialGradient p x) (φ x)) = 0 := by
  let f (i : Fin 3) (x : Space) := φ x i
  have hf (i : Fin 3) : ContDiff ℝ 1 (f i) := (contDiff_apply ℝ ℝ i).comp hφ
  have hfc (i : Fin 3) : HasCompactSupport (f i) :=
    hc.comp_left (map_zero (ContinuousLinearMap.proj (R := ℝ) i : Space →L[ℝ] ℝ))
  have hcont (i : Fin 3) {g : Space → ℝ} (hg : ContDiff ℝ 1 g) :
      Continuous (coordinateDerivative i g) := (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hright (i : Fin 3) : Integrable (fun x => f i x * coordinateDerivative i p x) :=
    ((hf i).continuous.mul (hcont i hp)).integrable_of_hasCompactSupport (hfc i).mul_right
  have hleft (i : Fin 3) : Integrable (fun x => coordinateDerivative i (f i) x * p x) :=
    ((hcont i (hf i)).mul hp.continuous).integrable_of_hasCompactSupport
      ((hfc i).fderiv_apply ℝ (basis i)).mul_right
  have hbase (i : Fin 3) : Integrable (fun x => f i x * p x) :=
    ((hf i).continuous.mul hp.continuous).integrable_of_hasCompactSupport (hfc i).mul_right
  have hparts (i : Fin 3) : (∫ x, f i x * coordinateDerivative i p x) =
      -∫ x, coordinateDerivative i (f i) x * p x :=
    integral_bilinear_fderiv_right_eq_neg_left_of_integrable (μ := volume)
      (B := ContinuousLinearMap.lsmul ℝ ℝ) (hleft i) (hright i) (hbase i)
      (fun x _ => (hf i).differentiable one_ne_zero x) (fun x _ => hp.differentiable one_ne_zero x)
  calc
    _ = ∫ x : Space, ∑ i, f i x * coordinateDerivative i p x := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => Finset.sum_congr rfl fun i _ => mul_comm _ _
    _ = ∑ i, ∫ x, f i x * coordinateDerivative i p x := integral_finset_sum _ fun i _ => hright i
    _ = -(∑ i, ∫ x, coordinateDerivative i (f i) x * p x) := by
      simp_rw [hparts, Finset.sum_neg_distrib]
    _ = -∫ x, (∑ i, coordinateDerivative i (f i) x) * p x := by
      simp only [Finset.sum_mul, integral_finset_sum _ (fun i _ => hleft i)]
    _ = 0 := by
      change -(∫ x, spatialDivergence φ x * p x) = _
      simp only [hdiv, zero_mul, integral_zero, neg_zero]

private theorem hasCompactSupport_velocitySlice {φ : Velocity} (hc : HasCompactSupport φ) (t : ℝ) :
    HasCompactSupport (fun x => φ (x, t)) :=
  (hc.image continuous_fst).of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun x hx => ⟨(x, t), subset_closure hx, rfl⟩) (hc.image continuous_fst).isClosed)

/-- The weak pressure contribution vanishes on a time strip. Only the
    spatial pressure slices need differentiability. -/
theorem integral_spatialPressureGradient_pairing_eq_zero
    {a b : ℝ} {p : Pressure} {φ : Velocity} (hp : ∀ t ∈ uIcc a b, ContDiff ℝ 1 (fun x => p (x, t)))
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hdiv : ∀ t x, spatialDivergence (fun y => φ (y, t)) x = 0) :
    (∫ t in a..b, ∫ x : Space, dotVelocity (spatialPressureGradient p (x, t)) (φ (x, t))) = 0 := by
  calc
    _ = ∫ _ : ℝ in a..b, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      have hslice : ContDiff ℝ 1 (fun x => φ (x, t)) :=
        (hφ.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
      exact integral_dotVelocity_pressureGradient_eq_zero (hp t ht) hslice
        (hasCompactSupport_velocitySlice hc t) (hdiv t)
    _ = _ := by simp

/-- A child pressure gives zero work against the exact transport of an
    admissible root test. This also applies to the difference of two child
    pressures. -/
theorem integral_relativeParabolicDualTest_pressure_pairing_eq_zero
    {q origin a b : ℝ} (hq : q ≠ 0)
    {E : ℝ → Space ≃L[ℝ] Space} {d : ℝ → Space} {p : Pressure} {φ : Velocity}
    (hE : ContDiff ℝ ∞ (fun t => (E t).toContinuousLinearMap))
    (hEinv : ContDiff ℝ ∞ (fun t => (E t).symm.toContinuousLinearMap))
    (hd : ContDiff ℝ ∞ d) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hdiv : ∀ t x, spatialDivergence (fun y => φ (y, t)) x = 0) :
    let σ (t : ℝ) := q ^ 2 * (t - origin)
    (∀ t ∈ uIcc (σ a) (σ b), ContDiff ℝ 1 (fun x => p (x, t))) →
    (∫ t in σ a..σ b, ∫ x : Space, dotVelocity (spatialPressureGradient p (x, t))
      (relativeParabolicDualTest q origin E d φ (x, t))) = 0 := by
  intro σ hp
  obtain ⟨hs, hcs, hds⟩ := relativeParabolicDualTest_admissible hq origin hE hEinv hd hφ hc hdiv
  exact integral_spatialPressureGradient_pairing_eq_zero hp hs hcs hds

end NavierStokes
