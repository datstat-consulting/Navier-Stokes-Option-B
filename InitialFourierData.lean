import FourierSynthesis
import PeriodicFourierDecay

/-!
# Fourier data of a smooth periodic velocity

The physical initial velocity gives rapidly decaying Fourier amplitudes.
Solenoidality, reality and the mean pass to these amplitudes, and the
absolutely convergent inverse series recovers the prescribed velocity.
-/

open Set MeasureTheory
open scoped ContDiff ComplexConjugate

namespace NavierStokes

noncomputable def complexifyVelocity : Space →L[ℝ] ComplexVelocity :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

@[simp] theorem complexifyVelocity_apply (x : Space) (i : Fin 3) : complexifyVelocity x i = (x i : ℂ) := rfl

noncomputable def velocityFourierCoeff (u : Space → Space) : WaveVector → ComplexVelocity :=
  periodicFourierCoeff (fun x => complexifyVelocity (u x))

theorem periodicFourierCoeff_component {f : Space → ComplexVelocity} (hc : Continuous f)
    (hp : ∀ x j, f (x + basis j) = f x) (k : WaveVector) (i : Fin 3) :
    periodicFourierCoeff (fun x => f x i) k = periodicFourierCoeff f k i := by
  have hper (x : Space) (j : Fin 3) : f (x + basis j) i = f x i := congrFun (hp x j) i
  rw [periodicFourierCoeff_eq_unitCell (f := fun x => f x i) hper, periodicFourierCoeff_eq_unitCell hp]
  have hInt : IntegrableOn (fun x => modeCharacter (-k) x • f x) unitCell :=
    ((smooth_modeCharacter (-k)).continuous.smul hc).continuousOn.integrableOn_compact isCompact_Icc
  exact (ContinuousLinearMap.proj i : ComplexVelocity →L[ℂ] ℂ).integral_comp_comm hInt

theorem periodicFourierCoeff_neg_of_real {f : Space → ℂ} (hc : Continuous f)
    (hp : ∀ x j, f (x + basis j) = f x) (hr : ∀ x, conj (f x) = f x) (k : WaveVector) :
    periodicFourierCoeff f (-k) = conj (periodicFourierCoeff f k) := by
  rw [periodicFourierCoeff_eq_unitCell hp (-k), periodicFourierCoeff_eq_unitCell hp k, neg_neg]
  have hInt : IntegrableOn (fun x => modeCharacter (-k) x • f x) unitCell :=
    ((smooth_modeCharacter (-k)).continuous.smul hc).continuousOn.integrableOn_compact isCompact_Icc
  change (∫ x in unitCell, modeCharacter k x • f x) =
    Complex.conjCLE.toContinuousLinearMap (∫ x in unitCell, modeCharacter (-k) x • f x)
  rw [← Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hInt]
  apply integral_congr_ae
  filter_upwards with x
  have hχ : modeCharacter k x = conj (modeCharacter (-k) x) := by
    have h : modeCharacter (-(-k)) x = conj (modeCharacter (-k) x) := by
      simp only [modeCharacter_eq_mFourier, UnitAddTorus.mFourier_neg]
    simpa only [neg_neg] using h
  change modeCharacter k x * f x = conj (modeCharacter (-k) x * f x)
  rw [map_mul, hr x, ← hχ]

theorem summable_weighted_velocityFourierCoeff {u : Space → Space} (hu : SmoothPeriodicSolenoidal u)
    (p : ℕ) : Summable (fun k => waveWeight p k * ‖velocityFourierCoeff u k‖) := by
  let f x := complexifyVelocity (u x)
  let c := velocityFourierCoeff u
  have hf : ContDiff ℝ ∞ f := complexifyVelocity.contDiff.comp hu.1
  have hp (x : Space) (j : Fin 3) : f (x + basis j) = f x := congrArg complexifyVelocity (hu.2.1 x j)
  have hs (i : Fin 3) : Summable (fun k => waveWeight p k * ‖c k i‖) := by
    have he (k : WaveVector) : periodicFourierCoeff (fun x => f x i) k = c k i :=
      periodicFourierCoeff_component hf.continuous hp k i
    simpa only [he] using summable_weighted_periodicFourierCoeff (f := fun x => f x i)
      ((contDiff_apply ℝ ℂ i).comp hf) (fun x j => congrFun (hp x j) i) p
  have hn (k : WaveVector) : ‖c k‖ ≤ ∑ i : Fin 3, ‖c k i‖ := by
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg (c k i))).mpr fun i => ?_
    exact Finset.single_le_sum (fun j _ => norm_nonneg (c k j)) (Finset.mem_univ i)
  refine summable_of_sum_le (fun k => mul_nonneg (waveWeight_nonneg p k) (norm_nonneg _))
    (c := ∑ i : Fin 3, ∑' k, waveWeight p k * ‖c k i‖) fun Q => ?_
  calc
    _ ≤ ∑ k ∈ Q, waveWeight p k * ∑ i : Fin 3, ‖c k i‖ :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hn k) (waveWeight_nonneg p k)
    _ = ∑ i : Fin 3, ∑ k ∈ Q, waveWeight p k * ‖c k i‖ := by
      simp only [Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun i _ => (hs i).sum_le_tsum _ fun k _ =>
      mul_nonneg (waveWeight_nonneg p k) (norm_nonneg _)

theorem velocityFourierCoeff_hermitian {u : Space → Space} (hu : SmoothPeriodicSolenoidal u)
    (k : WaveVector) : velocityFourierCoeff u (-k) = conjugateVelocity (velocityFourierCoeff u k) := by
  let f x := complexifyVelocity (u x)
  have hc : Continuous f := complexifyVelocity.continuous.comp hu.1.continuous
  have hp (x : Space) (j : Fin 3) : f (x + basis j) = f x := congrArg complexifyVelocity (hu.2.1 x j)
  funext i
  change periodicFourierCoeff f (-k) i = conj (periodicFourierCoeff f k i)
  rw [← periodicFourierCoeff_component hc hp (-k) i, ← periodicFourierCoeff_component hc hp k i]
  apply periodicFourierCoeff_neg_of_real (f := fun x => f x i)
  · exact (continuous_apply i).comp hc
  · exact fun x j => congrFun (hp x j) i
  · intro x
    change conj (complexifyVelocity (u x) i) = _
    simp only [f, complexifyVelocity_apply, Complex.conj_ofReal]

theorem velocityFourierCoeff_solenoidal {u : Space → Space} (hu : SmoothPeriodicSolenoidal u)
    (k : WaveVector) : waveDot k (velocityFourierCoeff u k) = 0 := by
  let f x := complexifyVelocity (u x)
  let d (i : Fin 3) x := fderiv ℝ (fun y => f y i) x (basis i)
  have hf : ContDiff ℝ ∞ f := complexifyVelocity.contDiff.comp hu.1
  have hp (x : Space) (j : Fin 3) : f (x + basis j) = f x := congrArg complexifyVelocity (hu.2.1 x j)
  have hfi (i : Fin 3) : ContDiff ℝ ∞ (fun y => f y i) := (contDiff_apply ℝ ℂ i).comp hf
  have hpi (i : Fin 3) (x : Space) (j : Fin 3) : f (x + basis j) i = f x i := congrFun (hp x j) i
  have hcd (i : Fin 3) : Continuous (d i) :=
    ((hfi i).continuous_fderiv (by simp)).clm_apply continuous_const
  have hpd (i : Fin 3) (x : Space) (j : Fin 3) : d i (x + basis j) = d i x :=
    periodic_fderiv_basis ((hfi i).differentiable (by simp)) (hpi i) i x j
  have hdi (i : Fin 3) (x : Space) : d i x = (fderiv ℝ u x (basis i) i : ℂ) := by
    let L : Space →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)
    have hD := (L.hasFDerivAt.comp x (hu.1.differentiable (by simp) x).hasFDerivAt).fderiv
    change fderiv ℝ (fun y => f y i) x = _ at hD
    change fderiv ℝ (fun y => f y i) x (basis i) = _
    rw [hD]
    rfl
  have hdiv (x : Space) : ∑ i : Fin 3, d i x = 0 := by
    simp only [hdi]
    rw [← Complex.ofReal_sum, hu.2.2 x, Complex.ofReal_zero]
  have hcoeff (i : Fin 3) : periodicFourierCoeff (d i) k =
      (frequencyUnit * (k i : ℂ)) * velocityFourierCoeff u k i := by
    change periodicFourierCoeff (fun x => fderiv ℝ (fun y => f y i) x (basis i)) k = _
    rw [periodicFourierCoeff_fderiv_basis ((hfi i).of_le (by simp)) (hpi i),
      periodicFourierCoeff_component hf.continuous hp]
    rfl
  have hsum : (∑ i : Fin 3, periodicFourierCoeff (d i) k) = 0 := by
    have hi (i : Fin 3) : IntegrableOn (fun x => modeCharacter (-k) x • d i x) unitCell :=
      ((smooth_modeCharacter (-k)).continuous.smul (hcd i)).continuousOn.integrableOn_compact isCompact_Icc
    calc
      _ = ∑ i : Fin 3, ∫ x in unitCell, modeCharacter (-k) x • d i x :=
        Finset.sum_congr rfl fun i _ => periodicFourierCoeff_eq_unitCell (f := d i) (hpd i) k
      _ = ∫ x in unitCell, ∑ i : Fin 3, modeCharacter (-k) x • d i x :=
        (integral_finset_sum _ fun i _ => hi i).symm
      _ = 0 := by simp only [← Finset.smul_sum, hdiv, smul_zero, integral_zero]
  have he : (∑ i : Fin 3, periodicFourierCoeff (d i) k) =
      frequencyUnit * waveDot k (velocityFourierCoeff u k) := by
    simp only [hcoeff, waveDot, Finset.mul_sum, mul_assoc]
  rw [he] at hsum
  have hfreq : frequencyUnit ≠ 0 := norm_pos_iff.mp (by rw [norm_frequencyUnit]; positivity)
  exact (mul_eq_zero.mp hsum).resolve_left hfreq

theorem velocityFourierCoeff_zero {u : Space → Space} (hu : SmoothPeriodicSolenoidal u) :
    velocityFourierCoeff u 0 = complexifyVelocity (spatialMean u) := by
  rw [velocityFourierCoeff, periodicFourierCoeff_zero (f := fun x => complexifyVelocity (u x))
    (fun x j => congrArg complexifyVelocity (hu.2.1 x j)),
    spatialMean]
  exact complexifyVelocity.integral_comp_comm (hu.1.continuous.continuousOn.integrableOn_compact isCompact_Icc)

theorem velocityFourierSeries_initial {u : Space → Space} (hu : SmoothPeriodicSolenoidal u) (x : Space) :
    velocityFourierSeries (velocityFourierCoeff u) x = complexifyVelocity (u x) := by
  let f y := complexifyVelocity (u y)
  have hc : Continuous f := complexifyVelocity.continuous.comp hu.1.continuous
  have hp (y : Space) (j : Fin 3) : f (y + basis j) = f y := congrArg complexifyVelocity (hu.2.1 y j)
  funext i
  have hs : Summable (fun k => ‖velocityFourierCoeff u k‖) := by
    simpa only [waveWeight, pow_zero, one_mul] using summable_weighted_velocityFourierCoeff hu 0
  have hn : Summable (fun k => ‖velocityFourierCoeff u k i‖) :=
    hs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => norm_le_pi_norm (velocityFourierCoeff u k) i)
  have he (k : WaveVector) : periodicFourierCoeff (fun y => f y i) k = velocityFourierCoeff u k i :=
    periodicFourierCoeff_component hc hp k i
  have hsum : Summable (periodicFourierCoeff (fun y => f y i)) := by
    change Summable (fun k => periodicFourierCoeff (fun y => f y i) k)
    simp only [he]
    exact hn.of_norm
  have hi := tsum_periodicFourierCoeff_eq (f := fun y => f y i) (fun y j => congrFun (hp y j) i)
    ((continuous_apply i).comp hc) hsum x
  simpa only [velocityFourierSeries, scalarFourierSeries, he] using hi

end NavierStokes
