import PeriodicTaylorReceiverLowBandEnergy
import PeriodicFourierPacketDerivativeBound
import PeriodicModePhaseBound

open MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

private theorem realFourierPacket_fderiv_apply_eq_sum
    (S : Finset WaveVector) (c : WaveVector → ComplexVelocity) (x v : Space) (j : Fin 3) :
    (fderiv ℝ (realFourierPacket S c) x v) j =
      (∑ n ∈ S, c n j * fderiv ℝ (modeCharacter (-n)) x v).re := by
  let f (y : Space) := ∑ n ∈ S, c n j * modeCharacter (-n) y
  have hf : ContDiff ℝ ∞ f := ContDiff.sum fun n _ => contDiff_const.mul (smooth_modeCharacter (-n))
  have hproj := ((ContinuousLinearMap.proj j : Space →L[ℝ] ℝ).hasFDerivAt.comp x
    (((smooth_realFourierPacket S c).differentiable (by simp) x).hasFDerivAt)).fderiv
  have hreal := (Complex.reCLM.hasFDerivAt.comp x ((hf.differentiable (by simp) x).hasFDerivAt)).fderiv
  calc
    _ = fderiv ℝ (fun y => realFourierPacket S c y j) x v := by
      change _ = fderiv ℝ ((ContinuousLinearMap.proj j : Space →L[ℝ] ℝ) ∘ realFourierPacket S c) x v
      rw [hproj]
      rfl
    _ = (fderiv ℝ f x v).re := by
      change fderiv ℝ (Complex.reCLM ∘ f) x v = _
      rw [hreal]
      rfl
    _ = _ := by
      change (fderiv ℝ (fun y => ∑ n ∈ S, c n j * modeCharacter (-n) y) x v).re = _
      rw [fderiv_fun_sum (fun n _ => (contDiff_const.mul (smooth_modeCharacter (-n))).differentiable (by simp) x)]
      simp only [ContinuousLinearMap.sum_apply]
      apply congrArg Complex.re (Finset.sum_congr rfl fun n _ => ?_)
      exact congrArg (fun L : Space →L[ℝ] ℂ => L v)
        (fderiv_const_mul ((smooth_modeCharacter (-n)).differentiable (by simp) x) (c n j))

set_option maxHeartbeats 2800000 in
/-- The exact receiver and its spatial derivative have uniform low-band
    bounds. Taking a derivative costs one frequency factor. -/
theorem SolvesOn.exists_periodicFloorLowLowReceiver_lowBand_C1
    {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) :
    ∃ C ≥ (0 : ℝ), ∀ {M t V : ℝ} {N : ℕ} {K : Finset ℤ} {E : Finset WaveVector} {L : ℝ},
      1 ≤ M → t ∈ Ico 0 T → 0 ≤ V → ∀ (test : PeriodicRetainedTransitionTest K N E L),
      let c := velocityFourierCoeff (fun x => u (x, t))
      let D := retainedRegistryInputModes N E
      let v := periodicLerayLocalizedSectionSignal E test.zeroNotMem test.mask
        test.maskMeasurable test.maskBound (fun k => if k ∈ D then c k else 0)
      (∀ j, ‖v j‖ ≤ V) → ∀ x : Space,
      let Ψ := periodicFloorLowLowReceiver M test.shells N E test.zeroNotMem test.mask test.maskMeasurable
        test.maskBound test.selector c
      ‖Ψ x‖ ≤ C * M ^ 6 * Real.sqrt (cellEnergy 0 u₀) * V ∧
        ‖fderiv ℝ Ψ x‖ ≤ 3 * M * (C * M ^ 6 * Real.sqrt (cellEnergy 0 u₀) * V) := by
  obtain ⟨C, hC, hprobe⟩ := hu.exists_abs_floorLowLowReceiverCoeff_sum_le_lowBandEnergy hν
  refine ⟨C, hC, ?_⟩
  intro M t V N K E L hM ht hV test c D v hv x Ψ
  let low := D.filter (fun n => frequencyMagnitude n ≤ M)
  let coeff := periodicFloorLowLowReceiverCoeff M test.shells N E test.zeroNotMem test.mask
    test.maskMeasurable test.maskBound test.selector c
  let A := C * M ^ 6 * Real.sqrt (cellEnergy 0 u₀) * V
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hΨ : Ψ = realFourierPacket low coeff :=
    periodicFloorLowLowReceiver_eq_coeff_packet M test.shells N E test.zeroNotMem test.mask test.maskMeasurable
      test.maskBound test.selector c
  refine ⟨?_, ?_⟩
  · apply (pi_norm_le_iff_of_nonneg hA).mpr
    intro j
    simpa only [hΨ, realFourierPacket, Real.norm_eq_abs, mul_one] using
      hprobe hM ht hV zero_le_one test hv (fun n => modeCharacter (-n) x)
        (fun n _ => (norm_modeCharacter (-n) x).le) j
  · change ‖fderiv ℝ Ψ x‖ ≤ 3 * M * A
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    let probe (n : WaveVector) := fderiv ℝ (modeCharacter (-n)) x w
    have hb (n : WaveVector) (hn : n ∈ low) : ‖probe n‖ ≤ 3 * M * ‖w‖ := by
      have hnM := (Finset.mem_filter.mp hn).2
      calc
        _ ≤ ‖fderiv ℝ (modeCharacter (-n)) x‖ * ‖w‖ := (fderiv ℝ (modeCharacter (-n)) x).le_opNorm w
        _ ≤ ‖modePhase (-n)‖ * ‖w‖ := mul_le_mul_of_nonneg_right (norm_fderiv_modeCharacter_le _ _) (norm_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_right ((norm_modePhase_le_three_frequency (-n)).trans
          (by rw [frequencyMagnitude_neg]; gcongr)) (norm_nonneg _)
    rw [hΨ, realFourierPacket_fderiv_apply_eq_sum, Real.norm_eq_abs]
    refine (hprobe hM ht hV (show 0 ≤ 3 * M * ‖w‖ by positivity) test hv probe hb j).trans_eq ?_
    dsimp only [A]
    ring

end NavierStokes
