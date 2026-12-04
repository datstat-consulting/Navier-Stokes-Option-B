import PeriodicDiscreteConvectionLimit
import PeriodicRegistryPacketRetention

open Filter
open scoped Topology

namespace NavierStokes

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize

/-- On the finite Fourier section, the registry's inverse-gradient atom
    is the sampled polarized velocity mode with its inverse frequency. -/
theorem lerayMode_ownershipInverseGradientPacket_gaussian
    (D : Finset WaveVector) (z : GridPhase) (i : Fin 3) (n : WaveVector) :
    lerayMode n (ownershipInverseGradientPacket D (Sum.inr z, i) n) =
      if n ∈ D then (frequencyMagnitude n : ℂ)⁻¹ •
        periodicDiscreteSolenoidalPacketModes z (Pi.single i (1 : ℂ)) n else 0 := by
  classical
  by_cases hn : n ∈ D
  · let g := UnitAddTorus.mFourierCoeff (periodicDyadicDiscreteGaussianAtom z : PeriodicSignalL2) n
    have hPacket : ownershipInverseGradientPacket D (Sum.inr z, i) n =
        (frequencyMagnitude n : ℂ)⁻¹ • (g • (Pi.single i (1 : ℂ) : ComplexVelocity)) := by
      funext j
      rw [ownershipInverseGradientPacket, if_pos hn, ownershipInputPacketFourier_gaussian]
      by_cases hj : i = j
      · subst j
        simp [g, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
      · simp [hj, Ne.symm hj]
    rw [hPacket, if_pos hn]
    change periodicLerayModeLinear n ((frequencyMagnitude n : ℂ)⁻¹ • (g • (Pi.single i (1 : ℂ) : ComplexVelocity))) =
      (frequencyMagnitude n : ℂ)⁻¹ • (g • periodicLerayModeLinear n (Pi.single i (1 : ℂ)))
    rw [map_smul, map_smul]
  · simp only [ownershipInverseGradientPacket, if_neg hn, lerayMode_zero]

set_option maxHeartbeats 1100000 in
/-- Analyze the actual gradient-amplitude section and invert its frequency
    on the retained modes after synthesizing the grid packets. -/
theorem tendsto_periodicDiscreteInverseGradientReconstructedModes
    (D : Finset WaveVector) (hD₀ : (0 : WaveVector) ∉ D) (c : WaveVector → ComplexVelocity) (n : WaveVector) :
    let g := periodicSolenoidalSectionSignal D hD₀ (fun k => (frequencyMagnitude k : ℂ) • c k)
    Tendsto (fun S : Finset GridPhase => if n ∈ D then
      (frequencyMagnitude n : ℂ)⁻¹ • periodicDiscreteReconstructedModes S g n else 0) atTop
      (𝓝 (if n ∈ D then lerayMode n (c n) else 0)) := by
  classical
  intro g
  by_cases hn : n ∈ D
  · let a : ℂ := frequencyMagnitude n
    have hn₀ : n ≠ 0 := fun h => hD₀ (h ▸ hn)
    have hfreq : 0 < frequencyMagnitude n :=
      mul_pos (mul_pos (by norm_num) Real.pi_pos) (Real.sqrt_pos.mpr (waveLengthSq_pos hn₀))
    have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr hfreq.ne'
    have hFourier : (fun i => UnitAddTorus.mFourierCoeff (g i : PeriodicSignalL2) n) = a • lerayMode n (c n) := by
      funext i
      change UnitAddTorus.mFourierCoeff
        (periodicModeSynthesis D (fun k => lerayMode k ((frequencyMagnitude k : ℂ) • c k) i)) n = _
      rw [mFourierCoeff_periodicModeSynthesis, if_pos hn]
      exact congrFun ((periodicLerayModeLinear n).map_smul a (c n)) i
    have hv : lerayMode n (fun i => UnitAddTorus.mFourierCoeff (g i : PeriodicSignalL2) n) =
        a • lerayMode n (c n) := by
      rw [hFourier]
      change periodicLerayModeLinear n (a • lerayMode n (c n)) = _
      rw [map_smul]
      exact congrArg (fun v : ComplexVelocity => a • v) (lerayMode_idem n (c n))
    have h := (tendsto_const_nhds (x := a⁻¹)).smul (tendsto_periodicDiscreteReconstructedModes g n)
    rw [hv, smul_smul, inv_mul_cancel₀ ha, one_smul] at h
    simpa only [if_pos hn, a] using h
  · simpa only [if_neg hn] using
      (tendsto_const_nhds : Tendsto (fun _ : Finset GridPhase => (0 : ComplexVelocity)) atTop (𝓝 0))

end NavierStokes
