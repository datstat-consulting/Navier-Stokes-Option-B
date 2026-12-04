import PeriodicDiscretePacketFrame
import PeriodicConvectionKernel

open scoped ComplexConjugate

namespace NavierStokes

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize

noncomputable def periodicConvectionGridAmplitude (k : ℤ) : ℝ :=
  (Real.sqrt ((periodicDyadicGridSize k : ℝ) ^ 3))⁻¹

theorem periodicConvectionGridAmplitude_nonneg (k : ℤ) :
    0 ≤ periodicConvectionGridAmplitude k := inv_nonneg.mpr (Real.sqrt_nonneg _)

theorem periodicConvectionGridAmplitude_pos (k : ℤ) : 0 < periodicConvectionGridAmplitude k := by
  apply inv_pos.mpr
  apply Real.sqrt_pos.mpr
  have hn : 0 < (periodicDyadicGridSize k : ℝ) := by
    exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne (periodicDyadicGridSize k)))
  positivity

/-- Squaring the sampled atom normalization gives the normalized
    counting weight of its spatial grid. -/
theorem periodicConvectionGridAmplitude_sq (k : ℤ) :
    periodicConvectionGridAmplitude k ^ 2 = ((periodicDyadicGridSize k : ℝ) ^ 3)⁻¹ := by
  rw [periodicConvectionGridAmplitude, inv_pow, Real.sq_sqrt (by positivity)]

noncomputable def periodicConvectionGridPhase (z : GridPhase) : PacketTorus × WaveVector :=
  (periodicPacketGridPoint z.2.1, z.2.2)

/-- The projected Fourier modes of one sampled ownership-frame atom. -/
noncomputable def periodicDiscreteSolenoidalPacketModes (z : GridPhase)
    (e : ComplexVelocity) (n : WaveVector) : ComplexVelocity :=
  UnitAddTorus.mFourierCoeff (periodicDyadicDiscreteGaussianAtom z : PeriodicSignalL2) n • lerayMode n e

theorem periodicDiscreteSolenoidalPacketModes_eq (z : GridPhase)
    (e : ComplexVelocity) (n : WaveVector) :
    periodicDiscreteSolenoidalPacketModes z e n =
      (periodicConvectionGridAmplitude z.1 : ℂ) •
        periodicSolenoidalPacketModes (periodicGaussianWindow (periodicDyadicScale z.1))
          (periodicDyadicBandModes z.1) (periodicDyadicBand z.1) (periodicConvectionGridPhase z) e n := by
  let d : ℂ := periodicConvectionGridAmplitude z.1
  let atom : PeriodicSignalL2 := periodicBandedPacketAtom (periodicGaussianWindow (periodicDyadicScale z.1))
    (periodicDyadicBandModes z.1) (periodicDyadicBand z.1) (periodicConvectionGridPhase z)
  have hAtom : (periodicDyadicDiscreteGaussianAtom z : PeriodicSignalL2) = d • atom := by
    simp only [periodicDyadicDiscreteGaussianAtom, d, atom, periodicConvectionGridPhase,
      periodicConvectionGridAmplitude, Complex.ofReal_inv]
  unfold periodicDiscreteSolenoidalPacketModes periodicSolenoidalPacketModes
  rw [hAtom]
  change periodicModeFunctional n (d • atom) • lerayMode n e =
    d • (periodicModeFunctional n atom • lerayMode n e)
  rw [map_smul, smul_smul, smul_eq_mul]

/-- Convection tested against the three sampled, grid-normalized atoms. -/
noncomputable def periodicDiscreteConvectionKernel (z₁ z₂ z₃ : GridPhase)
    (e₁ e₂ e₃ : ComplexVelocity) : ℂ :=
  let a := periodicDiscreteSolenoidalPacketModes z₁ e₁
  let b := periodicDiscreteSolenoidalPacketModes z₂ e₂
  let v := periodicDiscreteSolenoidalPacketModes z₃ e₃
  ∑ q ∈ periodicDyadicBandModes z₃.1, ∑ n ∈ (periodicDyadicBandModes z₁.1).filter
    (fun n => q - n ∈ periodicDyadicBandModes z₂.1), (frequencyUnit * waveDot q (a n)) *
      (∑ i : Fin 3, conj (v q i) * b (q - n) i)

set_option maxHeartbeats 2400000 in
/-- Sampling all three legs retains the signed Gaussian kernel, with
    exactly one grid normalization for each ownership-frame atom. -/
theorem periodicDiscreteConvectionKernel_eq_gridNormalization
    (z₁ z₂ z₃ : GridPhase) (e₁ e₂ e₃ : ComplexVelocity) :
    periodicDiscreteConvectionKernel z₁ z₂ z₃ e₁ e₂ e₃ =
      (↑(periodicConvectionGridAmplitude z₁.1 * periodicConvectionGridAmplitude z₂.1 *
        periodicConvectionGridAmplitude z₃.1) : ℂ) *
        periodicDyadicConvectionKernel z₁.1 z₂.1 z₃.1
          (periodicConvectionGridPhase z₁) (periodicConvectionGridPhase z₂)
          (periodicConvectionGridPhase z₃) e₁ e₂ e₃ := by
  classical
  let F (z : GridPhase) := periodicSolenoidalPacketModes (periodicGaussianWindow (periodicDyadicScale z.1))
    (periodicDyadicBandModes z.1) (periodicDyadicBand z.1) (periodicConvectionGridPhase z)
  let g₁ : ℂ := periodicConvectionGridAmplitude z₁.1
  let g₂ : ℂ := periodicConvectionGridAmplitude z₂.1
  let g₃ : ℂ := periodicConvectionGridAmplitude z₃.1
  have h₃ : conj g₃ = g₃ := Complex.conj_ofReal _
  unfold periodicDiscreteConvectionKernel periodicDyadicConvectionKernel
  rw [inner_periodicSolenoidalPacket_convection_eq_sum]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [periodicDiscreteSolenoidalPacketModes_eq, waveDot_smul, Pi.smul_apply,
    smul_eq_mul, map_mul]
  change (frequencyUnit * (g₁ * waveDot q (F z₁ e₁ n))) *
      (∑ i : Fin 3, (conj g₃ * conj (F z₃ e₃ q i)) * (g₂ * F z₂ e₂ (q - n) i)) =
    (g₁ * g₂ * g₃) * ((frequencyUnit * waveDot q (F z₁ e₁ n)) *
      (∑ i : Fin 3, conj (F z₃ e₃ q i) * F z₂ e₂ (q - n) i))
  rw [h₃]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Absolute kernel bounds transfer to the sampled labels with their
    exact grid-amplitude factors. -/
theorem norm_periodicDiscreteConvectionKernel_eq_gridNormalization
    (z₁ z₂ z₃ : GridPhase) (e₁ e₂ e₃ : ComplexVelocity) :
    ‖periodicDiscreteConvectionKernel z₁ z₂ z₃ e₁ e₂ e₃‖ =
      (periodicConvectionGridAmplitude z₁.1 * periodicConvectionGridAmplitude z₂.1 *
        periodicConvectionGridAmplitude z₃.1) *
        ‖periodicDyadicConvectionKernel z₁.1 z₂.1 z₃.1
          (periodicConvectionGridPhase z₁) (periodicConvectionGridPhase z₂)
          (periodicConvectionGridPhase z₃) e₁ e₂ e₃‖ := by
  rw [periodicDiscreteConvectionKernel_eq_gridNormalization, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg
      (mul_nonneg (periodicConvectionGridAmplitude_nonneg _) (periodicConvectionGridAmplitude_nonneg _))
      (periodicConvectionGridAmplitude_nonneg _))]

end NavierStokes
