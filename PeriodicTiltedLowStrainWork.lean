import PeriodicTiltedConvectionSplit
import PeriodicRecordedAffineAnnularConvection
import PeriodicRecordedAffineAnnularSolenoidalProjection
import PeriodicRecordedAffineAnnularEnergyCapAlternative
import AffineTransportWork

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff InnerProductSpace

namespace NavierStokes

/-- The only first-input frequencies that can pair with the winning
    section when the second input has frequency at most `L`. -/
noncomputable def periodicTiltedLowStrainModes (a L : ℝ) : Finset WaveVector :=
  (annularCutoffModes (4 * a + L)).filter
    (fun n => a - L < frequencyMagnitude n ∧ frequencyMagnitude n < 4 * a + L)

private theorem periodicTerminalAnnularVelocity_eq_detector
    (O : Finset WaveVector) (w : Space → Space) :
    periodicTerminalAnnularVelocity O w =
      realFourierPacket O (fun n => conjugateVelocity (velocityFourierCoeff w n)) := by
  funext x i
  have h : (∑ n ∈ O, conjugateVelocity (velocityFourierCoeff w n) i * modeCharacter (-n) x) =
      conj (∑ n ∈ O, velocityFourierCoeff w n i * modeCharacter n x) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [map_mul, modeCharacter_eq_mFourier, modeCharacter_eq_mFourier, UnitAddTorus.mFourier_neg]
    rfl
  change (∑ n ∈ O, velocityFourierCoeff w n i * modeCharacter n x).re = _
  rw [realFourierPacket, h, Complex.conj_re]

set_option maxHeartbeats 1800000 in
private theorem re_periodicConvectionWork_eq_cellTransport
    {a b w : Space → Space} (ha : SmoothPeriodicSolenoidal a) (hb : SmoothPeriodicSolenoidal b)
    (hw : SmoothPeriodicSolenoidal w) {O D : Finset WaveVector} (hOD : O ⊆ D) (corner : Space) :
    (periodicConvectionWork D (velocityFourierCoeff a) (velocityFourierCoeff b)
      (fun n => if n ∈ O then velocityFourierCoeff w n else 0)).re =
      cellIntegral corner (fun x => dotVelocity (periodicTerminalAnnularVelocity O w x)
        (fderiv ℝ b x (a x))) := by
  let c := velocityFourierCoeff w
  let v (n : WaveVector) := if n ∈ O then c n else 0
  let F := fullConvection (velocityFourierCoeff a) (velocityFourierCoeff b)
  let W := transportVelocity a b
  have hper : PeriodicField W := by
    intro x k
    funext i
    exact Finset.sum_congr rfl fun j _ => by
      rw [ha.2.1 x k, periodic_coordinateDerivative ((smooth_velocity_component hb.1 i).differentiable (by simp))
        (fun y l => congrFun (hb.2.1 y l) i) j x k]
  have hcoeff : velocityFourierCoeff W = F :=
    funext (velocityFourierCoeff_transportVelocity_eq_fullConvection ha hb)
  have hPair := cellIntegral_realFourierDetector_eq_bandPairing
    (continuous_transportVelocity ha.1 hb.1) hper corner O c
  have hWork : periodicConvectionWork D (velocityFourierCoeff a) (velocityFourierCoeff b) v =
      periodicBandPairing O c F := by
    simp only [periodicConvectionWork, inner_periodicModeSynthesis_eq_modePairing,
      periodicBandPairing, fullProjectedConvection_eq_leray]
    rw [Finset.sum_comm]
    change (∑ n ∈ D, ∑ i : Fin 3, conj (v n i) * lerayMode n (F n) i) = _
    rw [← Finset.sum_subset (f := fun n => ∑ i : Fin 3, conj (v n i) * lerayMode n (F n) i) hOD]
    · apply Finset.sum_congr rfl
      intro n hn
      simp only [v, if_pos hn]
      exact sum_conj_mul_lerayMode_eq_of_solenoidal n (F n) (c n)
        (velocityFourierCoeff_solenoidal hw n)
    · intro n _ hn
      simp [v, hn]
  change (periodicConvectionWork D (velocityFourierCoeff a) (velocityFourierCoeff b) v).re = _
  rw [hWork, ← hcoeff, ← hPair, ← periodicTerminalAnnularVelocity_eq_detector]
  simp_rw [transportVelocity_eq_fderiv_terminal hb.1]

private theorem pointwise_norm_sq_le_squaredSpeed (v : Space) : ‖v‖ ^ 2 ≤ squaredSpeed v := by
  have h : ‖v‖ ≤ Real.sqrt (squaredSpeed v) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg (squaredSpeed v))).mpr
    intro i
    rw [Real.norm_eq_abs]
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [sq_abs, Real.sq_sqrt (squaredSpeed_nonneg v)]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (Real.sq_sqrt (squaredSpeed_nonneg v))

private theorem abs_cellIntegral_lowStrain_le
    {a b c : Space → Space} (ha : Continuous a) (hb : ContDiff ℝ ∞ b) (hc : Continuous c)
    (corner : Space) {A : ℝ} (hA : 0 ≤ A)
    (hcap : ∀ x ∈ periodicCell corner, ‖fderiv ℝ b x‖ ≤ A) :
    |cellIntegral corner (fun x => dotVelocity (c x) (fderiv ℝ b x (a x)))| ≤
      3 * A * (Real.sqrt (cellEnergy corner a) * Real.sqrt (cellEnergy corner c)) := by
  let μ := volume.restrict (periodicCell corner)
  let work (x : Space) := dotVelocity (c x) (fderiv ℝ b x (a x))
  have hwork : Continuous work :=
    continuous_dotVelocity hc ((hb.continuous_fderiv (by simp)).clm_apply ha)
  have hIntWork : Integrable work μ := cell_integrable hwork corner
  have ha₂ : Integrable (fun x => ‖a x‖ ^ 2) μ := cell_integrable (ha.norm.pow 2) corner
  have hc₂ : Integrable (fun x => ‖c x‖ ^ 2) μ := cell_integrable (hc.norm.pow 2) corner
  have haLp : MemLp a 2 μ := (memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).2 ha₂
  have hcLp : MemLp c 2 μ := (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2 hc₂
  have haNorm : MemLp (fun x => ‖a x‖) (ENNReal.ofReal 2) μ := by simpa using haLp.norm
  have hcNorm : MemLp (fun x => ‖c x‖) (ENNReal.ofReal 2) μ := by simpa using hcLp.norm
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun x => norm_nonneg (a x)) (Eventually.of_forall fun x => norm_nonneg (c x)) haNorm hcNorm
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hcs
  have hSq {v : Space → Space} (hv : Continuous v) :
      (∫ x, ‖v x‖ ^ 2 ∂μ) ≤ cellEnergy corner v := by
    apply integral_mono (cell_integrable (hv.norm.pow 2) corner)
      (cell_integrable (smooth_squaredSpeed.continuous.comp hv) corner)
    intro x
    exact pointwise_norm_sq_le_squaredSpeed (v x)
  have hPoint : ∀ᵐ x ∂μ, |work x| ≤ (3 * A) * (‖a x‖ * ‖c x‖) := by
    filter_upwards [ae_restrict_mem (measurableSet_Icc : MeasurableSet (periodicCell corner))] with x hx
    calc
      _ ≤ 3 * (‖c x‖ * ‖fderiv ℝ b x (a x)‖) := abs_dotVelocity_le _ _
      _ ≤ 3 * (‖c x‖ * (A * ‖a x‖)) := by
        gcongr
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hcap x hx) (norm_nonneg _))
      _ = _ := by ring
  change |∫ x, work x ∂μ| ≤ _
  calc
    _ ≤ ∫ x, |work x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, (3 * A) * (‖a x‖ * ‖c x‖) ∂μ :=
      integral_mono_ae hIntWork.abs ((haLp.norm.integrable_mul hcLp.norm).const_mul _) hPoint
    _ = (3 * A) * ∫ x, ‖a x‖ * ‖c x‖ ∂μ := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul
      (Real.sqrt_le_sqrt (hSq ha)) (Real.sqrt_le_sqrt (hSq hc))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (by positivity)

set_option maxHeartbeats 2700000 in
/-- Bound the original low-strain work by the actual low-frequency
    spatial derivative and the energies of the two physical factors.
    The high input is restricted by the exact output-frequency relation. -/
theorem abs_periodicTiltedLowStrainWork_le
    {u : Velocity} {t L A : ℝ} {j : ℤ} (hL : 0 ≤ L) (hLow : 2 * L ≤ periodicDyadicScale j)
    (hw : SmoothPeriodicSolenoidal (fun x => u (x, t))) (corner : Space) (hA : 0 ≤ A)
    (hcap : ∀ x ∈ periodicCell corner,
      ‖fderiv ℝ (periodicLowFrequencyVelocity L (fun y => u (y, t))) x‖ ≤ A) :
    let w (x : Space) := u (x, t)
    let a := periodicDyadicScale j
    let O := periodicDyadicBandModes j
    let S := periodicTiltedLowStrainModes a L
    let D := annularCutoffModes (8 * a)
    let low := annularCutoffVelocityModes L u t
    let high := annularCutoffVelocityModes (8 * a) u t - low
    let v (n : WaveVector) := if n ∈ O then velocityFourierCoeff w n else 0
    |(periodicConvectionWork D high low v).re| ≤ 3 * A *
      (Real.sqrt (∑ n ∈ S, velocityModeEnergy w n) *
        Real.sqrt (∑ n ∈ O, velocityModeEnergy w n)) := by
  classical
  intro w a O S D low high v
  let V := periodicTerminalAnnularVelocity S w
  let U := periodicLowFrequencyVelocity L w
  let W := periodicTerminalAnnularVelocity O w
  let c := velocityFourierCoeff w
  have ha : 0 < a := periodicDyadicScale_pos j
  have hOD : O ⊆ D := fun q hq => mem_annularCutoffModes.mpr
    ⟨fun h => periodicDyadicBandModes_zero_notMem j (h ▸ hq), by
      linarith only [(mem_periodicDyadicBandModes.mp hq).2, ha]⟩
  have hS (n : WaveVector) : -n ∈ S ↔ n ∈ S := by
    simp [S, periodicTiltedLowStrainModes, Finset.mem_filter, mem_annularCutoffModes, frequencyMagnitude_neg]
  have hO (n : WaveVector) : -n ∈ O ↔ n ∈ O := by
    simp [O, mem_periodicDyadicBandModes, frequencyMagnitude_neg]
  have hv : velocityFourierCoeff V = fun n => if n ∈ S then c n else 0 :=
    funext (velocityFourierCoeff_periodicTerminalAnnularVelocity hw S hS)
  have hu : velocityFourierCoeff U = low := funext (velocityFourierCoeff_periodicLowFrequencyVelocity hw L)
  have hV := smoothPeriodicSolenoidal_periodicTerminalAnnularVelocity hw S
  have hU : SmoothPeriodicSolenoidal U :=
    smoothPeriodicSolenoidal_periodicTerminalAnnularVelocity hw (annularCutoffModes L)
  have hW := smooth_periodicTerminalAnnularVelocity O w
  have hMatch (q : WaveVector) (hq : q ∈ O) :
      fullProjectedConvection high low q = fullProjectedConvection (velocityFourierCoeff V) low q := by
    apply congrArg (fun g : WaveVector → ComplexVelocity => lerayMode q (frequencyUnit • ∑' m, g m))
    funext m
    by_cases hl : q - m ∈ annularCutoffModes L
    · have hlow := (mem_annularCutoffModes.mp hl).2
      have hqf := mem_periodicDyadicBandModes.mp hq
      have htri := frequencyMagnitude_add_le m (q - m)
      rw [show m + (q - m) = q by abel] at htri
      have hsub := frequencyMagnitude_sub_le q (q - m)
      rw [sub_sub_cancel] at hsub
      have hmLo : a - L < frequencyMagnitude m := by linarith only [hqf.1, htri, hlow]
      have hmHi : frequencyMagnitude m < 4 * a + L := by linarith only [hqf.2, hsub, hlow]
      have hm₀ : m ≠ 0 := by
        intro h
        rw [h, frequencyMagnitude, waveLengthSq_zero, Real.sqrt_zero, mul_zero] at hmLo
        linarith only [hmLo, hLow, ha]
      have hmNotLow : m ∉ annularCutoffModes L := fun hm => by
        linarith only [(mem_annularCutoffModes.mp hm).2, hmLo, hLow]
      have hmD : m ∈ annularCutoffModes (8 * a) := mem_annularCutoffModes.mpr
        ⟨hm₀, by linarith only [hmHi, hLow, ha]⟩
      have hmS : m ∈ S := Finset.mem_filter.mpr
        ⟨mem_annularCutoffModes.mpr ⟨hm₀, hmHi.le⟩, hmLo, hmHi⟩
      have hEq : high m = velocityFourierCoeff V m := by
        rw [hv]
        change ((if m ∈ annularCutoffModes (8 * a) then c m else 0) -
          (if m ∈ annularCutoffModes L then c m else 0)) = if m ∈ S then c m else 0
        simp only [if_pos hmD, if_neg hmNotLow, sub_zero, if_pos hmS]
      rw [convectionSummand, convectionSummand, hEq]
    · have hz : low (q - m) = 0 := if_neg hl
      simp [convectionSummand, hz]
  have hWork : periodicConvectionWork D high low v =
      periodicConvectionWork D (velocityFourierCoeff V) (velocityFourierCoeff U) v := by
    simp only [periodicConvectionWork, inner_periodicModeSynthesis_eq_modePairing, hu]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro q _
    by_cases hq : q ∈ O
    · rw [hMatch q hq]
    · simp [v, hq]
  rw [hWork, re_periodicConvectionWork_eq_cellTransport hV hU hw hOD corner]
  have hBound := abs_cellIntegral_lowStrain_le hV.1.continuous hU.1 hW.continuous corner hA hcap
  rwa [cellEnergy_periodicTerminalAnnularVelocity_eq_sum_modeEnergy hw corner S hS,
    cellEnergy_periodicTerminalAnnularVelocity_eq_sum_modeEnergy hw corner O hO] at hBound

#print axioms abs_periodicTiltedLowStrainWork_le

end NavierStokes
