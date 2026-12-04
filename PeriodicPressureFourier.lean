import PhysicalFourierEvolution

/-!
# Recovery of the pressure of a regular periodic solution

On a regular prefix, velocity uniqueness identifies the classical solution
with its local Fourier reconstruction. The momentum equation then identifies
their pressure gradients. The Fourier pressure amplitude is the longitudinal
contraction of the velocity-stress coefficients.
-/

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff Topology

namespace NavierStokes

private theorem spatialGradient_eq_of_equal_velocity {T t ν : ℝ} {u₀ : Space → Space}
    {u v : Velocity} {p q : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hv : SolvesOn (before T) ν u₀ v q) (heq : EqOn u v (before T)) (ht : t ∈ Ico 0 T) (x : Space) :
    spatialGradient (fun y => p (y, t)) x = spatialGradient (fun y => q (y, t)) x := by
  have hspace : (fun y => u (y, t)) = (fun y => v (y, t)) :=
    funext fun y => heq ((mem_before (y, t) T).mpr ht)
  have htime : timePartial u (x, t) (before T) = timePartial v (x, t) (before T) := by
    have hU := time_slice_hasDerivWithinAt (hu.velocitySmooth.differentiableOn (by simp)) ht x
    have hV := time_slice_hasDerivWithinAt (hv.velocitySmooth.differentiableOn (by simp)) ht x
    have hV' := hV.congr (fun r hr => heq ((mem_before (x, r) T).mpr hr))
      (heq ((mem_before (x, t) T).mpr ht))
    exact (hU.derivWithin (uniqueDiffOn_Ico 0 T t ht)).symm.trans
      (hV'.derivWithin (uniqueDiffOn_Ico 0 T t ht))
  have hp := spatial_momentum hu ht x
  have hq := spatial_momentum hv ht x
  dsimp only at hp hq
  rw [hspace, htime] at hp
  exact sub_right_inj.mp (hp.symm.trans hq)

/-- Equal velocities on a common prefix give pressure slices that differ by a spatial constant. -/
theorem pressure_slice_eq_add_const_of_equal_velocity {T t ν : ℝ} {u₀ : Space → Space}
    {u v : Velocity} {p q : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hv : SolvesOn (before T) ν u₀ v q) (heq : EqOn u v (before T)) (ht : t ∈ Ico 0 T) :
    ∃ d : ℝ, ∀ x : Space, p (x, t) = q (x, t) + d := by
  let P (x : Space) := p (x, t)
  let Q (x : Space) := q (x, t)
  let f := P - Q
  have hP : Differentiable ℝ P := (smooth_space_slice hu.pressureSmooth ht).differentiable (by simp)
  have hQ : Differentiable ℝ Q := (smooth_space_slice hv.pressureSmooth ht).differentiable (by simp)
  have hD (x : Space) : fderiv ℝ f x = 0 := by
    apply ContinuousLinearMap.ext
    intro d
    have hd : (∑ i : Fin 3, d i • basis i) = d := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply]
      rw [Finset.sum_eq_single j]
      · simp [basis]
      · intro i _ hi
        simp [basis, Pi.single_eq_of_ne hi.symm]
      · simp
    have hcoord (i : Fin 3) : fderiv ℝ f x (basis i) = 0 := by
      change fderiv ℝ (P - Q) x (basis i) = 0
      rw [fderiv_sub (hP x) (hQ x), ContinuousLinearMap.sub_apply]
      exact sub_eq_zero.mpr (congrFun (spatialGradient_eq_of_equal_velocity hu hv heq ht x) i)
    rw [← hd, map_sum]
    simp only [map_smul, hcoord, smul_zero, Finset.sum_const_zero, ContinuousLinearMap.zero_apply]
  refine ⟨f 0, fun x => ?_⟩
  have hnorm := (convex_univ : Convex ℝ (univ : Set Space)).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => (hP.sub hQ) y) (fun y _ => show ‖fderiv ℝ f y‖ ≤ 0 by simp [hD y])
    (mem_univ (0 : Space)) (mem_univ x)
  have hz : f x = f 0 := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by simpa only [zero_mul] using hnorm)
    (norm_nonneg _)))
  exact sub_eq_iff_eq_add'.mp hz

/-- Each regular pressure slice is the real Fourier pressure determined by its velocity
    plus a spatial constant. -/
theorem SolvesOn.pressure_slice_eq_fourierPressure_add_const {T t ν : ℝ} {u₀ : Space → Space}
    {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (ht : t ∈ Ico 0 T) :
    ∃ d : ℝ, ∀ x : Space, p (x, t) =
      (pressureFourierSeries (velocityFourierCoeff (fun y => u (y, t))) x).re + d := by
  have hstart := hu.smoothPeriodicSolenoidal_slice ht
  obtain ⟨b, hb, v, hv⟩ := exists_periodicFourierSolutionOn hν hstart
  let P : ℝ := min (T - t) b
  have hP : 0 < P := lt_min (sub_pos.mpr ht.2) hb
  have h₁ := (hu.restart ht.1).restrict_before (min_le_left (T - t) b)
  have h₂ := (hv.solvesOn_synthesis hb hν.le hstart).restrict_before (min_le_right (T - t) b)
  have heq := velocity_eq_on_before hν.le h₁ h₂
  obtain ⟨d, hd⟩ := pressure_slice_eq_add_const_of_equal_velocity h₁ h₂ heq (show 0 ∈ Ico 0 P from ⟨le_rfl, hP⟩)
  have hinit : v 0 = velocityFourierCoeff (fun y => u (y, t)) := funext hv.initial
  exact ⟨d, fun x => by simpa only [zero_add, hinit] using hd x⟩

/-- The periodic pressure multiplier applied to a tensor of Fourier stress entries.
    Its zero mode is zero. -/
noncomputable def periodicStressPressureMode (S : Fin 3 → Fin 3 → WaveVector → ℂ) (k : WaveVector) : ℂ :=
  -(∑ i : Fin 3, ∑ j : Fin 3, (k i : ℂ) * (k j : ℂ) * S i j k) / (waveLengthSq k : ℂ)

@[simp] theorem periodicStressPressureMode_zero (S : Fin 3 → Fin 3 → WaveVector → ℂ) :
    periodicStressPressureMode S 0 = 0 := by
  simp [periodicStressPressureMode]

theorem fourierPressure_eq_periodicStressPressureMode {a : WaveVector → ComplexVelocity}
    (ha : Summable (fun k => ‖a k‖)) (k : WaveVector) :
    fourierPressure a k = periodicStressPressureMode
      (fun i j => scalarConvolution (fun l => a l j) (fun l => a l i)) k := by
  by_cases hk : k = 0
  · subst k
    simp [fourierPressure, pressureMode]
  let S (i j : Fin 3) := scalarConvolution (fun l => a l j) (fun l => a l i) k
  let d := ∑ i : Fin 3, ∑ j : Fin 3, (k i : ℂ) * (k j : ℂ) * S i j
  have hdot : waveDot k (fullConvection a a k) = frequencyUnit * d := by
    unfold waveDot d
    simp only [fullConvection_component_eq_sum ha ha, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [S]; ring
  have hfreq : frequencyUnit ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero
  have hq : (waveLengthSq k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (waveLengthSq_pos hk).ne'
  change -waveDot k (fullConvection a a k) / (frequencyUnit * (waveLengthSq k : ℂ)) = -d / (waveLengthSq k : ℂ)
  rw [hdot]
  field_simp [hfreq, hq]

/-- The synthesized real velocity generates the stress convolution in the pressure formula. -/
theorem periodicFourierCoeff_stress_of_real_synthesis {a : WaveVector → ComplexVelocity}
    (ha : Summable (fun k => ‖a k‖)) (hreal : ∀ k, a (-k) = conjugateVelocity (a k))
    (i j : Fin 3) (k : WaveVector) :
    let U (x : Space) (l : Fin 3) := (velocityFourierSeries a x l).re
    periodicFourierCoeff (fun x => (U x j * U x i : ℝ) : Space → ℂ) k =
      scalarConvolution (fun l => a l j) (fun l => a l i) k := by
  intro U
  have hcomponent (l : Fin 3) : Summable (fun k => ‖a k l‖) :=
    ha.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => norm_le_pi_norm (a k) l)
  have hrealU (x : Space) (l : Fin 3) : (U x l : ℂ) = scalarFourierSeries (fun k => a k l) x := by
    apply Complex.ext
    · simp [U, velocityFourierSeries]
    · exact (velocityFourierSeries_im_zero ha hreal x l).symm
  have hproduct : (fun x => (U x j * U x i : ℝ) : Space → ℂ) =
      scalarFourierSeries (scalarConvolution (fun l => a l j) (fun l => a l i)) := by
    funext x
    rw [Complex.ofReal_mul, hrealU, hrealU, scalarFourierSeries_mul (hcomponent j) (hcomponent i)]
  rw [hproduct]
  exact periodicFourierCoeff_scalarFourierSeries
    (summable_norm_scalarConvolution (hcomponent j) (hcomponent i)) k

/-- Fourier modes of the physical velocity stress. -/
noncomputable def periodicVelocityStressCoeff (u : Space → Space) (i j : Fin 3) : WaveVector → ℂ :=
  periodicFourierCoeff (fun x => (u x j * u x i : ℝ) : Space → ℂ)

theorem fourierPressure_velocityFourierCoeff_eq_stress {u : Space → Space} (hu : SmoothPeriodicSolenoidal u)
    (k : WaveVector) :
    fourierPressure (velocityFourierCoeff u) k = periodicStressPressureMode (periodicVelocityStressCoeff u) k := by
  let a := velocityFourierCoeff u
  have ha : Summable (fun l => ‖a l‖) := by
    simpa only [a, waveWeight, pow_zero, one_mul] using summable_weighted_velocityFourierCoeff hu 0
  rw [fourierPressure_eq_periodicStressPressureMode ha]
  have hcoeff (i j : Fin 3) (l : WaveVector) :
      scalarConvolution (fun m => a m j) (fun m => a m i) l = periodicVelocityStressCoeff u i j l := by
    have h := periodicFourierCoeff_stress_of_real_synthesis ha (velocityFourierCoeff_hermitian hu) i j l
    simpa only [a, velocityFourierSeries_initial hu, complexifyVelocity_apply, Complex.ofReal_re,
      periodicVelocityStressCoeff] using h.symm
  simp only [periodicStressPressureMode, hcoeff]

private theorem periodicVelocityStressCoeff_hermitian {u : Space → Space} (hu : SmoothPeriodicSolenoidal u)
    (i j : Fin 3) (k : WaveVector) : periodicVelocityStressCoeff u i j (-k) = conj (periodicVelocityStressCoeff u i j k) := by
  apply periodicFourierCoeff_neg_of_real
  · exact Complex.ofRealCLM.continuous.comp (((continuous_apply j).comp hu.1.continuous).mul
      ((continuous_apply i).comp hu.1.continuous))
  · intro x l
    simp only [hu.2.1 x l]
  · exact fun x => Complex.conj_ofReal _

private theorem fourierPressure_velocityFourierCoeff_hermitian {u : Space → Space} (hu : SmoothPeriodicSolenoidal u)
    (k : WaveVector) : fourierPressure (velocityFourierCoeff u) (-k) = conj (fourierPressure (velocityFourierCoeff u) k) := by
  rw [fourierPressure_velocityFourierCoeff_eq_stress hu, fourierPressure_velocityFourierCoeff_eq_stress hu]
  simp only [periodicStressPressureMode, waveLengthSq_neg, map_div₀, map_neg, map_sum, map_mul, map_intCast,
    Complex.conj_ofReal, Pi.neg_apply, Int.cast_neg, neg_mul_neg, periodicVelocityStressCoeff_hermitian hu]

private theorem scalarFourierSeries_im_zero_of_hermitian {a : WaveVector → ℂ}
    (ha : Summable (fun k => ‖a k‖)) (hreal : ∀ k, a (-k) = conj (a k)) (x : Space) :
    (scalarFourierSeries a x).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  have hs : Summable (fun k => a k * modeCharacter k x) := Summable.of_norm (by
    simpa only [norm_mul, norm_modeCharacter, mul_one] using ha)
  change Complex.conjCLE.toContinuousLinearMap (∑' k, a k * modeCharacter k x) = _
  rw [Complex.conjCLE.toContinuousLinearMap.map_tsum hs]
  change (∑' k, conj (a k * modeCharacter k x)) = ∑' k, a k * modeCharacter k x
  rw [← (Equiv.neg WaveVector).tsum_eq (fun k => a k * modeCharacter k x)]
  apply tsum_congr
  intro k
  have hm : modeCharacter (-k) x = conj (modeCharacter k x) := by
    simp only [modeCharacter_eq_mFourier, UnitAddTorus.mFourier_neg]
  change conj (a k * modeCharacter k x) = a (-k) * modeCharacter (-k) x
  rw [hreal k, hm, map_mul]

/-- A regular periodic pressure slice has the stress multiplier as its Fourier coefficients
    after subtraction of a spatial constant, which is its mean. -/
theorem SolvesOn.exists_pressureGauge_fourierCoeff_of_stress {T t ν : ℝ} {u₀ : Space → Space}
    {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (ht : t ∈ Ico 0 T) :
    ∃ d : ℝ, ∀ k : WaveVector,
      periodicFourierCoeff (fun x => (p (x, t) - d : ℝ) : Space → ℂ) k =
        periodicStressPressureMode (periodicVelocityStressCoeff (fun x => u (x, t))) k := by
  obtain ⟨d, hd⟩ := hu.pressure_slice_eq_fourierPressure_add_const hν ht
  let H := fourierPressure (velocityFourierCoeff (fun x => u (x, t)))
  have hu' := hu.smoothPeriodicSolenoidal_slice ht
  have hs : Summable (fun k => ‖H k‖) := by
    have hU : UniformFourierDecayOn ({0} : Set ℝ) (fun _ => velocityFourierCoeff (fun x => u (x, t))) := by
      apply uniformFourierDecayOn_of_moments
      intro m
      have hm := summable_weighted_velocityFourierCoeff hu' m
      exact ⟨_, tsum_nonneg (fun k => mul_nonneg (waveWeight_nonneg m k) (norm_nonneg _)),
        fun _ _ => ⟨hm, le_rfl⟩⟩
    obtain ⟨_, _, hB⟩ := hU.fourierPressure.uniform_moment 0
    simpa only [H, waveWeight, pow_zero, one_mul] using (hB 0 (mem_singleton 0)).1
  have hreal : ∀ x : Space, (scalarFourierSeries H x).im = 0 :=
    scalarFourierSeries_im_zero_of_hermitian hs (fourierPressure_velocityFourierCoeff_hermitian hu')
  have hpressure : (fun x => (p (x, t) - d : ℝ) : Space → ℂ) = scalarFourierSeries H := by
    funext x
    apply Complex.ext
    · simp only [Complex.ofReal_re, hd, add_sub_cancel_right]
      rfl
    · rw [Complex.ofReal_im, hreal]
  refine ⟨d, fun k => ?_⟩
  rw [hpressure, periodicFourierCoeff_scalarFourierSeries hs]
  exact fourierPressure_velocityFourierCoeff_eq_stress hu' k

/-- The mean-free physical pressure has the stress multiplier on every periodic Fourier mode. -/
theorem SolvesOn.periodicFourierCoeff_meanFreePressure_eq_stress {T t ν : ℝ} {u₀ : Space → Space}
    {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (ht : t ∈ Ico 0 T)
    (k : WaveVector) :
    periodicFourierCoeff (fun x => (p (x, t) - ∫ z in unitCell, p (z, t) : ℝ) : Space → ℂ) k =
      periodicStressPressureMode (periodicVelocityStressCoeff (fun x => u (x, t))) k := by
  obtain ⟨d, hd⟩ := hu.exists_pressureGauge_fourierCoeff_of_stress hν ht
  have hper (x : Space) (i : Fin 3) :
      (↑(p (x + basis i, t) - d) : ℂ) = ↑(p (x, t) - d) := by
    rw [hu.pressurePeriodic (x, t) ((mem_before (x, t) T).mpr ht) i]
  have h0 := hd 0
  rw [periodicFourierCoeff_zero hper, periodicStressPressureMode_zero] at h0
  have hc : Continuous (fun x => p (x, t)) := (smooth_space_slice hu.pressureSmooth ht).continuous
  have hI : IntegrableOn (fun x => p (x, t)) unitCell := hc.continuousOn.integrableOn_compact isCompact_Icc
  have hconst : IntegrableOn (fun _ : Space => d) unitCell :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  have hconv := Complex.ofRealCLM.integral_comp_comm (hI.sub hconst)
  change (∫ x in unitCell, (↑(p (x, t) - d) : ℂ)) = (↑(∫ x in unitCell, p (x, t) - d) : ℂ) at hconv
  have hz := Complex.ofReal_eq_zero.mp (hconv.symm.trans h0)
  have hvol : (volume : Measure Space).real unitCell = 1 := by simp [unitCell, Measure.real, Real.volume_Icc_pi]
  rw [integral_sub hI hconst, setIntegral_const, hvol, one_smul] at hz
  rw [sub_eq_zero.mp hz]
  exact hd k

/-- The coefficient of the physical pressure gradient is the derivative of the stress multiplier. -/
theorem SolvesOn.periodicFourierCoeff_pressureGradient_eq_stress {T t ν : ℝ} {u₀ : Space → Space}
    {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (ht : t ∈ Ico 0 T)
    (i : Fin 3) (k : WaveVector) :
    periodicFourierCoeff (fun x => (spatialGradient (fun y => p (y, t)) x i : ℂ)) k =
      (frequencyUnit * (k i : ℂ)) * periodicStressPressureMode (periodicVelocityStressCoeff (fun x => u (x, t))) k := by
  let d := ∫ y in unitCell, p (y, t)
  let q (x : Space) : ℂ := (p (x, t) - d : ℝ)
  have hp := smooth_space_slice hu.pressureSmooth ht
  have hq : ContDiff ℝ 1 q := Complex.ofRealCLM.contDiff.comp
    ((hp.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).sub contDiff_const)
  have hper (x : Space) (j : Fin 3) : q (x + basis j) = q x := by
    simp only [q, hu.pressurePeriodic (x, t) ((mem_before (x, t) T).mpr ht) j]
  have hder (x : Space) : fderiv ℝ q x (basis i) = ↑(spatialGradient (fun y => p (y, t)) x i) := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp x
      (((hp.differentiable (by simp)) x).hasFDerivAt.sub_const d)
    rw [show fderiv ℝ q x = _ from h.fderiv]
    rfl
  simp_rw [← hder]
  rw [periodicFourierCoeff_fderiv_basis hq hper]
  exact congrArg ((frequencyUnit * (k i : ℂ)) * ·)
    (hu.periodicFourierCoeff_meanFreePressure_eq_stress hν ht k)

end NavierStokes
