import PeriodicDiscreteSmoothConvectionGradientWork
import PeriodicAffineHighReceiverEnergy
import DissipationScaling

open MeasureTheory Set

namespace NavierStokes

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3800000 in
/-- One finite sampled list reconstructs the signed high work on the fixed
    regular prefix for every affine receiver with the common chart-energy cap. -/
theorem SolvesOn.exists_uniform_owned_smoothHigh_reconstruction_samples
    {T ν a b scale origin B ε : ℝ} {u₀ : Space → Space} {u : Velocity} {π : Pressure}
    (hu : SolvesOn (before T) ν u₀ u π) (hScale : 0 < scale) (hab : a ≤ b)
    (hTime : ∀ τ ∈ Icc a b, physicalTime scale origin τ ∈ Ico 0 T)
    (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (J : Fin 3 → Finset ℤ)
    (hPad : ∀ i n, n ∉ E → periodicDyadicOutputMultiplier (J i) n = 0) (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ S₀ : Finset GridPhase, ∀ S : Finset GridPhase, S₀ ⊆ S →
      ∀ τ ∈ Icc a b, ∀ (e : Space ≃L[ℝ] Space), LinearMap.det e.toLinearEquiv.toLinearMap = 1 →
      ∀ (center corner : Space) (ψ : Space → Space), Continuous ψ →
      tsupport ψ ⊆ affinePosition scale center e ⁻¹'
        {x : Space | ∀ j, x j ∈ Ioc (corner j) (corner j + 1)} →
      (∑ i : Fin 3, ∫ y, |e (ψ y) i| ^ 2) ≤ B →
      let p := periodicSmoothConvectionMultipliers J
      let U (n : WaveVector) := velocityFourierCoeff (fun x => u (x, physicalTime scale origin τ)) n
      let g := periodicSolenoidalSectionSignal E hE₀ (fun n => (frequencyMagnitude n : ℂ) • U n)
      let out := affineHighOutputReceiver scale e center ψ
      let f : Fin 3 → Fin 3 → PeriodicMeanZeroL2 := ![g, g, periodicSolenoidalSectionSignal E hE₀ out]
      let v (i : Fin 3) (n : WaveVector) := periodicDyadicOutputMultiplier (J i) n • U n
      ‖periodicDiscreteWeightedConvectionSelected E p S S S f (fun _ _ _ => 1) -
        periodicConvectionWork E (v 0) (v 1) (fun n => periodicDyadicOutputMultiplier (J 2) n •
          lerayMode n (out n))‖ < ε := by
  let I := Icc a b
  let clock := physicalTime scale origin
  let U (τ : ℝ) (n : WaveVector) := velocityFourierCoeff (fun x => u (x, clock τ)) n
  let G (τ : ℝ) := periodicSolenoidalSectionSignal E hE₀ (fun n => (frequencyMagnitude n : ℂ) • U τ n)
  have hClock : Continuous clock := (continuous_const.mul continuous_id).add continuous_const
  have hEnd : clock b < T := (hTime b ⟨hab, le_rfl⟩).2
  have hU (n : WaveVector) : ContinuousOn (fun τ => U τ n) I :=
    (hu.continuousOn_velocityFourierCoeff hEnd n).comp hClock.continuousOn
      (fun τ hτ => ⟨(hTime τ hτ).1, physicalTime_monotone scale origin hτ.2⟩)
  have hG (i : Fin 3) : ContinuousOn (fun τ => ‖G τ i‖) I := by
    change ContinuousOn (fun τ => ‖periodicModeSynthesis E
      (fun n => lerayMode n ((frequencyMagnitude n : ℂ) • U τ n) i)‖) I
    unfold periodicModeSynthesis
    apply ContinuousOn.norm
    refine continuousOn_finset_sum E fun n _ => ?_
    exact (((continuous_apply i).comp (smooth_lerayMode n).continuous).comp_continuousOn
      (continuousOn_const.smul (hU n))).smul continuousOn_const
  let N (τ : ℝ) := ∑ i : Fin 3, ‖G τ i‖
  have hN : ContinuousOn N I := continuousOn_finset_sum _ fun i _ => hG i
  obtain ⟨Hgrad, hGrad⟩ := ((isCompact_Icc : IsCompact I).image_of_continuousOn hN).bddAbove
  let Hrecv := Real.sqrt (scale⁻¹ ^ 3 * B)
  let H := max Hgrad Hrecv
  have hH : 0 ≤ H := (Real.sqrt_nonneg _).trans (le_max_right _ _)
  obtain ⟨S₀, hApprox⟩ := exists_uniform_periodicDiscreteSmoothConvection_gradientWork E hE₀ J hPad hH hε
  refine ⟨S₀, ?_⟩
  intro S hS τ hτ e hdet center corner ψ hψ hCell hCap p vel g out f v
  have hGNorm (i : Fin 3) : ‖g i‖ ≤ H := by
    change ‖G τ i‖ ≤ H
    have hSlice : ‖G τ i‖ ≤ N τ := Finset.single_le_sum (fun j _ => norm_nonneg (G τ j)) (Finset.mem_univ i)
    exact hSlice.trans ((hGrad (mem_image_of_mem N hτ)).trans (le_max_left _ _))
  have hRNorm (i : Fin 3) : ‖periodicSolenoidalSectionSignal E hE₀ out i‖ ≤ H := by
    refine le_trans ?_ (le_max_right _ _)
    change ‖periodicSolenoidalSectionSignal E hE₀ out i‖ ≤ Real.sqrt (scale⁻¹ ^ 3 * B)
    have hsum := sum_sq_norm_periodicSolenoidalSectionSignal_affineHighOutputReceiver_le
      E hE₀ hScale e hdet center corner hψ hCell
    have hFactor : 0 ≤ scale⁻¹ ^ 3 := pow_nonneg (inv_nonneg.mpr hScale.le) _
    have hEach : ‖periodicSolenoidalSectionSignal E hE₀ out i‖ ^ 2 ≤
        ∑ j : Fin 3, ‖periodicSolenoidalSectionSignal E hE₀ out j‖ ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg ‖periodicSolenoidalSectionSignal E hE₀ out j‖) (Finset.mem_univ i)
    exact (Real.le_sqrt (norm_nonneg _) (mul_nonneg hFactor hB)).mpr
      (hEach.trans (hsum.trans (mul_le_mul_of_nonneg_left hCap hFactor)))
  let modes : Fin 3 → WaveVector → ComplexVelocity := ![vel, vel, out]
  have hSol (n : WaveVector) : waveDot n (vel n) = 0 :=
    velocityFourierCoeff_solenoidal (hu.smoothPeriodicSolenoidal_slice (hTime τ hτ)) n
  have hModes : ∀ i < (2 : Fin 3), ∀ n, waveDot n (modes i n) = 0 := by
    intro i hi n
    fin_cases i
    · exact hSol n
    · exact hSol n
    · exact (lt_irrefl _ hi).elim
  have hSignal (i j : Fin 3) :
      ‖periodicSolenoidalSectionSignal E hE₀
        (fun n => if i = 2 then modes i n else (frequencyMagnitude n : ℂ) • modes i n) j‖ ≤ H := by
    fin_cases i
    · exact hGNorm j
    · exact hGNorm j
    · exact hRNorm j
  exact hApprox S hS modes hModes hSignal

end NavierStokes
