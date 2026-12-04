import PeriodicRecordedAffineTerminalExterior
import PeriodicCoreAdjoint

open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace NavierStokes

/-- Fourier coefficients of the detector on the selected physical cell.
    A cutoff exterior need only be continuous on the covering space. -/
noncomputable def periodicTerminalCellDetectorModes
    (corner : Space) (g : Space → Space) (k : WaveVector) (i : Fin 3) : ℂ :=
  ∫ x in periodicCell corner, modeCharacter (-k) x * (g x i : ℂ)

/-- Reading the cutoff or its exterior against the preprojected velocity
    is exactly the pairing with the same detector restricted to the annulus. -/
theorem cellIntegral_terminalAnnularVelocity_eq_detectorModes
    (corner : Space) (O : Finset WaveVector) (w g : Space → Space) (hg : Continuous g) :
    cellIntegral corner (fun x => dotVelocity (g x) (periodicTerminalAnnularVelocity O w x)) =
      (periodicBandPairing O (periodicTerminalCellDetectorModes corner g) (velocityFourierCoeff w)).re := by
  let c := velocityFourierCoeff w
  let μ := (volume : Measure Space).restrict (periodicCell corner)
  have hterm (i : Fin 3) (k : WaveVector) : Continuous (fun x : Space =>
      modeCharacter k x * (g x i : ℂ)) :=
    (smooth_modeCharacter k).continuous.mul (Complex.continuous_ofReal.comp ((continuous_apply i).comp hg))
  have hcomponent (i : Fin 3) :
      cellIntegral corner (fun x => g x i * periodicTerminalAnnularVelocity O w x i) =
      (∑ k ∈ O, (starRingEnd ℂ) (periodicTerminalCellDetectorModes corner g k i) * c k i).re := by
    let f (k : WaveVector) (x : Space) := c k i * (modeCharacter k x * (g x i : ℂ))
    have hf (k : WaveVector) : Continuous (f k) := continuous_const.mul (hterm i k)
    have hs : Integrable (fun x => ∑ k ∈ O, f k x) μ :=
      (continuous_finset_sum _ fun k _ => hf k).continuousOn.integrableOn_compact isCompact_Icc
    have hconj (k : WaveVector) :
        (∫ x, modeCharacter k x * (g x i : ℂ) ∂μ) =
          (starRingEnd ℂ) (periodicTerminalCellDetectorModes corner g k i) := by
      change _ = Complex.conjCLE.toContinuousLinearMap
        (∫ x, modeCharacter (-k) x * (g x i : ℂ) ∂μ)
      rw [← Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
        ((hterm i (-k)).continuousOn.integrableOn_compact isCompact_Icc :
          Integrable (fun x => modeCharacter (-k) x * (g x i : ℂ)) μ)]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        change _ = conj (modeCharacter (-k) x * (g x i : ℂ))
        rw [map_mul, Complex.conj_ofReal, ← modeCharacter_neg, neg_neg]
    have hread (x : Space) : g x i * periodicTerminalAnnularVelocity O w x i =
        Complex.reCLM (∑ k ∈ O, f k x) := by
      change _ = (∑ k ∈ O, f k x).re
      simp only [periodicTerminalAnnularVelocity, scalarPolynomial, f, c, ← mul_assoc,
        Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, mul_comm]
    change (∫ x, g x i * periodicTerminalAnnularVelocity O w x i ∂μ) = _
    simp_rw [hread]
    rw [Complex.reCLM.integral_comp_comm hs,
      integral_finset_sum (μ := μ) O (fun k _ => (hf k).continuousOn.integrableOn_compact isCompact_Icc)]
    change (∑ k ∈ O, ∫ x, f k x ∂μ).re = _
    apply congrArg Complex.re
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show (∫ x, f k x ∂μ) = c k i * ∫ x, modeCharacter k x * (g x i : ℂ) ∂μ from
      integral_const_mul (c k i) _]
    rw [hconj, mul_comm]
  unfold dotVelocity
  have hprod (i : Fin 3) : Continuous (fun x => g x i * periodicTerminalAnnularVelocity O w x i) :=
    ((continuous_apply i).comp hg).mul
      ((continuous_apply i).comp (smooth_periodicTerminalAnnularVelocity O w).continuous)
  rw [cellIntegral_sum corner (fun i x => g x i * periodicTerminalAnnularVelocity O w x i) hprod]
  simp_rw [hcomponent, ← Complex.re_sum]
  unfold periodicBandPairing
  congr 1
  exact Finset.sum_comm

/-- The same physical-cell detector in the annular Fourier energy space
    used by the projected backward adjoint. -/
noncomputable def periodicTerminalCellDetector
    (corner : Space) (O : Finset WaveVector) (g : Space → Space) : PeriodicCoreEnergySpace O :=
  periodicCoreEnergyEquiv O (fun k => periodicTerminalCellDetectorModes corner g k)

theorem real_inner_periodicTerminalCellDetector_eq_read
    (corner : Space) (O : Finset WaveVector) (scale : ℝ) (w g : Space → Space) (hg : Continuous g) :
    ⟪periodicTerminalCellDetector corner O g,
      periodicCoreEnergyTransport O scale (fun k => velocityFourierCoeff w k)⟫_ℝ =
      Real.sqrt scale * cellIntegral corner (fun x => dotVelocity (g x) (periodicTerminalAnnularVelocity O w x)) := by
  rw [real_inner_periodicCoreEnergyTransport_eq_pairing, cellIntegral_terminalAnnularVelocity_eq_detectorModes
    corner O w g hg]
  congr 2
  unfold periodicBandPairing
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [periodicTerminalCellDetector, ContinuousLinearEquiv.symm_apply_apply, modeValue_of_mem (a := _) hk]

end NavierStokes
