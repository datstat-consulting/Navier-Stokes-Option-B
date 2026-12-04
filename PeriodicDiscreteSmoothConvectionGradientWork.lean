import PeriodicDiscreteSmoothConvectionUniform
import PeriodicDiscreteSmoothConvectionBound

open Set

namespace NavierStokes

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize

/-- The smooth input gate inverts the gradient on the actual velocity
    coefficients, including the zero mode, where the gate vanishes. -/
theorem periodicDyadicInverseInputMultiplier_smul_gradient (J : Finset ℤ)
    (n : WaveVector) (v : ComplexVelocity) :
    periodicDyadicInverseInputMultiplier J n • ((frequencyMagnitude n : ℂ) • v) =
      periodicDyadicOutputMultiplier J n • v := by
  rw [periodicDyadicInverseInputMultiplier, smul_smul]
  by_cases hn : n = 0
  · subst n
    have h : periodicDyadicOutputMultiplier J 0 = 0 := by
      unfold periodicDyadicOutputMultiplier
      simp only [periodicDyadicBand_eq_zero_of_notMem (periodicDyadicBandModes_zero_notMem _),
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, Complex.ofReal_zero]
    simp [h]
  · have h : 0 < frequencyMagnitude n :=
      mul_pos (mul_pos (by norm_num) Real.pi_pos) (Real.sqrt_pos.mpr (waveLengthSq_pos hn))
    rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr h.ne')]

/-- The preassigned finite realization of the smooth gated high work uses
    the input gradient signals and the unweighted projected receiver.
    Their coefficients are retained in the signed sampled sum. -/
theorem exists_uniform_periodicDiscreteSmoothConvection_gradientWork
    (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (J : Fin 3 → Finset ℤ)
    (hpad : ∀ i n, n ∉ E → periodicDyadicOutputMultiplier (J i) n = 0)
    {H ε : ℝ} (hH : 0 ≤ H) (hε : 0 < ε) :
    ∃ S₀ : Finset GridPhase, ∀ S : Finset GridPhase, S₀ ⊆ S →
      ∀ (u : Fin 3 → WaveVector → ComplexVelocity),
      (∀ i < (2 : Fin 3), ∀ n, waveDot n (u i n) = 0) →
      let c (i : Fin 3) (n : WaveVector) := if i = 2 then u i n else (frequencyMagnitude n : ℂ) • u i n
      let f (i : Fin 3) := periodicSolenoidalSectionSignal E hE₀ (c i)
      (∀ i j : Fin 3, ‖f i j‖ ≤ H) →
      let a (i : Fin 3) (n : WaveVector) := periodicDyadicOutputMultiplier (J i) n • u i n
      let v (n : WaveVector) := periodicDyadicOutputMultiplier (J 2) n • lerayMode n (u 2 n)
      ‖periodicDiscreteWeightedConvectionSelected E (periodicSmoothConvectionMultipliers J) S S S f
          (fun _ _ _ => 1) - periodicConvectionWork E (a 0) (a 1) v‖ < ε := by
  let p := periodicSmoothConvectionMultipliers J
  have hp (i : Fin 3) (n : WaveVector) (hn : n ∉ E) : p i n = 0 := by
    by_cases hi : i = 2
    · subst i
      simpa only [p, periodicSmoothConvectionMultipliers, if_pos rfl] using hpad 2 n hn
    · simp [p, periodicSmoothConvectionMultipliers, hi, periodicDyadicInverseInputMultiplier, hpad i n hn]
  obtain ⟨S₀, h⟩ := exists_uniform_periodicDiscreteWeightedConvectionSelected E hE₀ p hp hH hε
  refine ⟨S₀, ?_⟩
  intro S hS u hSol c f hF a v
  have hInput (i : Fin 3) (hi : i < 2) : (fun n => p i n • lerayMode n (c i n)) = a i := by
    funext n
    have hne := ne_of_lt hi
    have hn : waveDot n (c i n) = 0 := by
      simp only [c, if_neg hne, waveDot_smul, hSol i hi n, mul_zero]
    rw [lerayMode_of_solenoidal hn]
    simpa only [p, periodicSmoothConvectionMultipliers, if_neg hne, c, a] using
      periodicDyadicInverseInputMultiplier_smul_gradient (J i) n (u i n)
  have hOut : (fun n => p 2 n • lerayMode n (c 2 n)) = v := by
    funext n
    simp only [p, periodicSmoothConvectionMultipliers, c, if_pos rfl, if_true, v]
  have hApprox := h S hS c hF
  change ‖periodicDiscreteWeightedConvectionSelected E p S S S f (fun _ _ _ => 1) -
    periodicConvectionWork E (fun n => p 0 n • lerayMode n (c 0 n))
      (fun n => p 1 n • lerayMode n (c 1 n)) (fun n => p 2 n • lerayMode n (c 2 n))‖ < ε at hApprox
  rwa [hInput 0 (by decide), hInput 1 (by decide), hOut] at hApprox

/-- A compact time prefix gives one preassigned grid list for its smooth
    signed work. The original input Fourier modes enter via the gradient
    amplitudes and the receiver enters without an output multiplier. -/
theorem exists_uniform_periodicDiscreteSmoothConvection_signedPrefix {I : Set ℝ}
    (hI : IsCompact I) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (J : Fin 3 → Finset ℤ)
    (hpad : ∀ i n, n ∉ E → periodicDyadicOutputMultiplier (J i) n = 0)
    (u : ℝ → Fin 3 → WaveVector → ComplexVelocity)
    (hsol : ∀ t ∈ I, ∀ i < (2 : Fin 3), ∀ n, waveDot n (u t i n) = 0)
    (hcont : ∀ i n, n ∈ E → ContinuousOn (fun t => u t i n) I) {ε : ℝ} (hε : 0 < ε) :
    ∃ S₀ : Finset GridPhase, ∀ S : Finset GridPhase, S₀ ⊆ S →
      let c (t : ℝ) (i : Fin 3) (n : WaveVector) := if i = 2 then u t i n else
        (frequencyMagnitude n : ℂ) • u t i n
      let f (t : ℝ) (i : Fin 3) := periodicSolenoidalSectionSignal E hE₀ (c t i)
      let a (t : ℝ) (i : Fin 3) (n : WaveVector) := periodicDyadicOutputMultiplier (J i) n • u t i n
      let v (t : ℝ) (n : WaveVector) := periodicDyadicOutputMultiplier (J 2) n • lerayMode n (u t 2 n)
      ∀ t ∈ I, ‖periodicDiscreteWeightedConvectionSelected E (periodicSmoothConvectionMultipliers J)
          S S S (f t) (fun _ _ _ => 1) - periodicConvectionWork E (a t 0) (a t 1) (v t)‖ < ε := by
  let c (t : ℝ) (i : Fin 3) (n : WaveVector) := if i = 2 then u t i n else (frequencyMagnitude n : ℂ) • u t i n
  let f (t : ℝ) (i : Fin 3) := periodicSolenoidalSectionSignal E hE₀ (c t i)
  have hNorm (i j : Fin 3) : ContinuousOn (fun t => ‖f t i j‖) I := by
    change ContinuousOn (fun t => ‖periodicModeSynthesis E (fun n => lerayMode n (c t i n) j)‖) I
    unfold periodicModeSynthesis
    apply ContinuousOn.norm
    refine continuousOn_finset_sum E fun n hn => ?_
    have hc : ContinuousOn (fun t => c t i n) I := by
      by_cases hi : i = 2
      · simpa only [c, if_pos hi] using hcont i n hn
      · simpa only [c, if_neg hi] using continuousOn_const.smul (hcont i n hn)
    exact (((continuous_apply j).comp (smooth_lerayMode n).continuous).comp_continuousOn hc).smul
      continuousOn_const
  let N (t : ℝ) := ∑ i : Fin 3, ∑ j : Fin 3, ‖f t i j‖
  have hN : ContinuousOn N I := continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j _ => hNorm i j
  obtain ⟨H, hH⟩ := (hI.image_of_continuousOn hN).bddAbove
  obtain ⟨S₀, hS₀⟩ := exists_uniform_periodicDiscreteSmoothConvection_gradientWork E hE₀ J hpad
    (le_max_left 0 H) hε
  refine ⟨S₀, ?_⟩
  intro S hS c' f' a v t ht
  apply hS₀ S hS (u t) (hsol t ht)
  intro i j
  have hNH : N t ≤ H := hH (mem_image_of_mem N ht)
  have hLe : ‖f t i j‖ ≤ N t := by
    exact (Finset.single_le_sum (fun j _ => norm_nonneg (f t i j)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg (f t i j)) (Finset.mem_univ i))
  exact hLe.trans (hNH.trans (le_max_right _ _))

end NavierStokes
