import InitialFourierData
import LocalFourier
import FourierTime
import FourierProducts

/-!
# The local Fourier evolution of physical initial data

The mode equations can be initialized directly by a smooth, real, periodic,
solenoidal velocity. The same time interval carries uniform decay at every
order and the first time derivative of the reconstructed velocity.
-/

open Set
open scoped ContDiff

namespace NavierStokes

structure PeriodicFourierSolutionOn (ν T : ℝ) (u₀ : Space → Space)
    (v : ℝ → WaveVector → ComplexVelocity) : Prop where
  initial : ∀ k, v 0 k = velocityFourierCoeff u₀ k
  decay : UniformFourierDecayOn (Icc 0 T) v
  evolves : ∀ k t, t ∈ Icc 0 T →
    HasDerivWithinAt (fun s => v s k) (fourierRhs ν (v t) k) (Icc 0 T) t
  solenoidal : ∀ t ∈ Icc 0 T, ∀ k, waveDot k (v t k) = 0
  hermitian : ∀ t ∈ Icc 0 T, ∀ k, v t (-k) = conjugateVelocity (v t k)
  mean : ∀ t ∈ Icc 0 T, v t 0 = complexifyVelocity (spatialMean u₀)

theorem exists_periodicFourierSolutionOn_of_mass {ν T B : ℝ} (hν : 0 < ν) (hT : 0 ≤ T)
    {u₀ : Space → Space} (hu : SmoothPeriodicSolenoidal u₀)
    (hsmall : fourierMass (velocityFourierCoeff u₀) +
      (24 * B ^ 2 / Real.sqrt ν) * Real.sqrt T < B) :
    ∃ v, PeriodicFourierSolutionOn ν T u₀ v := by
  have hmass : Summable (fun k => ‖velocityFourierCoeff u₀ k‖) := by
    simpa only [waveWeight, pow_zero, one_mul] using summable_weighted_velocityFourierCoeff hu 0
  obtain ⟨v, hi, _, hder, hconstraints, hmom⟩ := exists_fourier_solution_with_moments_of_mass
    hν hT (velocityFourierCoeff u₀) hmass hsmall (velocityFourierCoeff_solenoidal hu)
    (velocityFourierCoeff_hermitian hu)
  refine ⟨v, hi, ?_, hder, fun t ht => (hconstraints t ht).1,
    fun t ht => (hconstraints t ht).2.1, fun t ht => ?_⟩
  · exact uniformFourierDecayOn_of_moments (fun p => hmom p (summable_weighted_velocityFourierCoeff hu p))
  · exact (hconstraints t ht).2.2.trans (velocityFourierCoeff_zero hu)

theorem exists_periodicFourierSolutionOn {ν : ℝ} (hν : 0 < ν) {u₀ : Space → Space}
    (hu : SmoothPeriodicSolenoidal u₀) :
    ∃ T > (0 : ℝ), ∃ v, PeriodicFourierSolutionOn ν T u₀ v := by
  let M := fourierMass (velocityFourierCoeff u₀)
  have hM : 0 ≤ M := fourierMass_nonneg _
  have hMB : M < M + 1 := by linarith
  have hT := fourierMassTime_pos hν hM hMB
  exact ⟨_, hT, exists_periodicFourierSolutionOn_of_mass hν hT.le hu (fourierMassTime_small hν hM hMB)⟩

namespace PeriodicFourierSolutionOn

variable {ν T : ℝ} {u₀ : Space → Space} {v : ℝ → WaveVector → ComplexVelocity}

theorem continuousOn_mode (h : PeriodicFourierSolutionOn ν T u₀ v) (k : WaveVector) :
    ContinuousOn (fun t => v t k) (Icc 0 T) := fun t ht => (h.evolves k t ht).continuousWithinAt

theorem initial_velocity (h : PeriodicFourierSolutionOn ν T u₀ v) (hu : SmoothPeriodicSolenoidal u₀)
    (x : Space) : velocityFourierSeries (v 0) x = complexifyVelocity (u₀ x) := by
  rw [funext h.initial, velocityFourierSeries_initial hu]

theorem velocity_spatially_smooth (h : PeriodicFourierSolutionOn ν T u₀ v) {t : ℝ}
    (ht : t ∈ Icc 0 T) : ContDiff ℝ ∞ (velocityFourierSeries (v t)) := by
  apply smooth_velocityFourierSeries
  intro p
  obtain ⟨_, _, hm⟩ := h.decay.uniform_moment p
  exact (hm t ht).1

theorem velocity_time_derivative (h : PeriodicFourierSolutionOn ν T u₀ v) (hν : 0 ≤ ν) (hT : 0 ≤ T)
    (x : Space) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => velocityFourierSeries (v s) x)
      (velocityFourierSeries (fourierRhs ν (v t)) x) (Icc 0 T) t :=
  velocityFourierSeries_hasDerivWithinAt hν hT h.decay h.evolves x ht

/-- The synthesized coefficient equations give the unprojected momentum equation
in each component, with the recovered pressure and the physical advective term. -/
theorem momentum (h : PeriodicFourierSolutionOn ν T u₀ v) (hν : 0 ≤ ν) (hT : 0 ≤ T)
    (x : Space) {t : ℝ} (ht : t ∈ Icc 0 T) (i : Fin 3) :
    HasDerivWithinAt (fun s => velocityFourierSeries (v s) x i)
      ((ν : ℂ) * complexSpatialLaplacian (fun y => velocityFourierSeries (v t) y i) x -
        complexSpatialDerivative i (pressureFourierSeries (v t)) x -
        ∑ j : Fin 3, velocityFourierSeries (v t) x j *
          complexSpatialDerivative j (fun y => velocityFourierSeries (v t) y i) x)
      (Icc 0 T) t := by
  let a := v t
  let r k := fourierRhs ν a k i
  let N k := fullConvection a a k i
  let p := fourierPressure a
  let L k := (-((2 * Real.pi) ^ 2 * waveLengthSq k) : ℝ) * a k i
  have ha (m : ℕ) : Summable (fun k => waveWeight m k * ‖a k‖) := by
    obtain ⟨_, _, hm⟩ := h.decay.uniform_moment m
    exact (hm t ht).1
  have hai (m : ℕ) : Summable (fun k => waveWeight m k * ‖a k i‖) :=
    (ha m).of_nonneg_of_le (fun k => mul_nonneg (waveWeight_nonneg m k) (norm_nonneg _))
      (fun k => mul_le_mul_of_nonneg_left (norm_le_pi_norm (a k) i) (waveWeight_nonneg m k))
  have hp (m : ℕ) : Summable (fun k => waveWeight m k * ‖p k‖) := by
    obtain ⟨_, _, hm⟩ := h.decay.fourierPressure.uniform_moment m
    exact (hm t ht).1
  have hp₀ : Summable (fun k => ‖p k‖) := by simpa only [waveWeight, pow_zero, one_mul] using hp 0
  have hrs : Summable (fun k => r k * modeCharacter k x) := by
    obtain ⟨_, _, hm⟩ := (h.decay.fourierRhs hν).uniform_mass
    apply Summable.of_norm
    refine (hm t ht).1.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_)
    simpa only [r, a, norm_mul, norm_modeCharacter, mul_one] using norm_le_pi_norm (fourierRhs ν (v t) k) i
  have hNs : Summable (fun k => N k * modeCharacter k x) := by
    obtain ⟨_, _, hm⟩ := (h.decay.fullConvection h.decay).uniform_mass
    apply Summable.of_norm
    refine (hm t ht).1.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_)
    simpa only [N, a, norm_mul, norm_modeCharacter, mul_one] using norm_le_pi_norm (fullConvection (v t) (v t) k) i
  have hLs : Summable (fun k => L k * modeCharacter k x) := by
    apply Summable.of_norm
    refine ((hai 2).mul_left (3 * (2 * Real.pi) ^ 2)).of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    have hq := waveLengthSq_nonneg k
    have hw : waveLengthSq k ≤ 3 * waveWeight 2 k :=
      (waveLengthSq_le_waveSize_sq k).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (waveSize_nonneg k) (le_add_of_nonneg_left zero_le_one) 2) (by norm_num))
    simp only [L, norm_mul, norm_modeCharacter, mul_one]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ (2 * Real.pi) ^ 2 * waveLengthSq k)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by positivity)) (norm_nonneg _)).trans_eq (by ring)
  have hps : Summable (fun k => partialFourierCoeff i p k * modeCharacter k x) := by
    apply Summable.of_norm
    simpa only [norm_mul, norm_modeCharacter, mul_one, waveWeight, pow_zero, one_mul] using
      summable_weight_partialFourierCoeff 0 i (hp 1)
  have hmode (k : WaveVector) : r k + N k = (ν : ℂ) * L k - partialFourierCoeff i p k := by
    simp only [r, N, L, p, fourierRhs, fullProjectedConvection_eq_leray, Pi.sub_apply, Pi.neg_apply,
      Pi.smul_apply, smul_eq_mul, partialFourierCoeff, fourierPressure, pressureMode_gradient, viscousRate]
    push_cast
    ring
  have hseries : scalarFourierSeries r x + scalarFourierSeries N x =
      (ν : ℂ) * scalarFourierSeries L x - scalarFourierSeries (partialFourierCoeff i p) x := by
    unfold scalarFourierSeries
    rw [← hrs.tsum_add hNs, ← hLs.tsum_mul_left, ← (hLs.mul_left (ν : ℂ)).tsum_sub hps]
    apply tsum_congr
    intro k
    calc
      _ = (r k + N k) * modeCharacter k x := (add_mul _ _ _).symm
      _ = _ := by rw [hmode]; ring
  have he : scalarFourierSeries r x =
      (ν : ℂ) * complexSpatialLaplacian (fun y => velocityFourierSeries (v t) y i) x -
        complexSpatialDerivative i (pressureFourierSeries (v t)) x -
        ∑ j : Fin 3, velocityFourierSeries (v t) x j *
          complexSpatialDerivative j (fun y => velocityFourierSeries (v t) y i) x := by
    change scalarFourierSeries r x =
      (ν : ℂ) * complexSpatialLaplacian (scalarFourierSeries (fun k => a k i)) x -
        complexSpatialDerivative i (scalarFourierSeries p) x - _
    rw [scalarFourierSeries_laplacian hai x]
    rw [scalarFourierSeries_partial hp₀ (hp 1) x i, ← fullConvection_synthesis_advection ha ha (h.solenoidal t ht) x i]
    change scalarFourierSeries r x = (ν : ℂ) * scalarFourierSeries L x -
      scalarFourierSeries (partialFourierCoeff i p) x - scalarFourierSeries N x
    exact eq_sub_of_add_eq hseries
  have hd := (hasDerivWithinAt_pi.mp (h.velocity_time_derivative hν hT x ht)) i
  change HasDerivWithinAt (fun s => velocityFourierSeries (v s) x i) (scalarFourierSeries r x) (Icc 0 T) t at hd
  exact he ▸ hd

end PeriodicFourierSolutionOn

end NavierStokes
