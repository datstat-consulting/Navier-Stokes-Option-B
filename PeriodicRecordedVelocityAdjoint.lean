import PeriodicCoreAdjoint
import PeriodicRecurrentExitSequence

open Set
open scoped InnerProductSpace

namespace NavierStokes

set_option maxHeartbeats 4000000 in
/-- Keep the normalized velocity test selected by the registered input.
    Its finite Fourier extension solves the exact backward viscous adjoint
    and transports the inherited physical heat pairing without a loss. -/
theorem HeatInputVelocityParent.exists_normalized_fourierAdjoint
    {ν r a cutoff frontier scale origin : ℝ} {u : Velocity} {P : Finset OwnershipInputPacketIndex}
    (h : HeatInputVelocityParent u r a cutoff frontier P) (hscale : 0 < scale) :
    let D := ownershipInputClusterModes P
    let b := normalizedTime scale origin a
    ∃ v : WaveVector → ComplexVelocity, (∀ k ∉ D, v k = 0) ∧ (∀ k, waveDot k (v k) = 0) ∧
      (∀ t ∈ Ico r a, ‖periodicBandPairing D v (velocityFourierCoeff (fun x => u (x, t)))‖ <
        (periodicBandPairing D v (velocityFourierCoeff (fun x => u (x, a)))).re) ∧
      let φ := periodicCoreEnergyEquiv D (fun k => v k)
      let U (τ : ℝ) := periodicCoreEnergyTransport D scale
        (fun k => velocityFourierCoeff (fun x => u (x, physicalTime scale origin τ)) k)
      let z (τ : ℝ) := periodicCoreEnergyEquiv D
        (fun k => heatFactor ν (a - physicalTime scale origin τ) k • v k)
      ‖φ‖ = 1 ∧ z b = φ ∧
      (∀ τ, HasDerivAt z ((periodicCoreEnergyViscosity D ν scale).adjoint (z τ)) τ) ∧
      (∀ τ, ⟪U τ, z τ⟫_ℝ =
        Real.sqrt scale * (periodicBandPairing D (fun k => heatFactor ν (a - physicalTime scale origin τ) k • v k)
          (velocityFourierCoeff (fun x => u (x, physicalTime scale origin τ)))).re) ∧
      Real.sqrt scale * (Real.sqrt frontier / (4 * cutoff)) ≤ ⟪U b, φ⟫_ℝ := by
  intro D b
  obtain ⟨_, _, v, hv, hsol, hunit, hterminal, hfirst⟩ := h
  refine ⟨v, hv, hsol, hfirst, ?_⟩
  intro φ U z
  have hunitφ : ‖φ‖ = 1 := by
    have hsq : ‖φ‖ ^ 2 = 1 := by
      rw [show φ = periodicCoreEnergyEquiv D (fun k => v k) from rfl,
        norm_sq_periodicCoreEnergyEquiv, show (Finset.univ : Finset {k // k ∈ D}) = D.attach by ext; simp]
      exact (Finset.sum_attach D (fun k : WaveVector => ∑ i : Fin 3, ‖v k i‖ ^ 2)).trans hunit
    nlinarith only [hsq, norm_nonneg φ]
  have hterm : z b = φ := by
    ext ⟨k, i⟩
    simp only [z, φ, b, periodicCoreEnergyEquiv_apply, physicalTime_normalizedTime hscale.ne',
      sub_self, heatFactor, mul_zero, Real.exp_zero]
    change ((↑(1 : ℝ) : ℂ) * v k i) = v k i
    simp
  have hpair (τ : ℝ) : ⟪U τ, z τ⟫_ℝ =
      Real.sqrt scale * (periodicBandPairing D (fun k => heatFactor ν (a - physicalTime scale origin τ) k • v k)
        (velocityFourierCoeff (fun x => u (x, physicalTime scale origin τ)))).re := by
    change ⟪periodicCoreEnergyTransport D scale
      (fun k => velocityFourierCoeff (fun x => u (x, physicalTime scale origin τ)) k), z τ⟫_ℝ = _
    rw [real_inner_comm, real_inner_periodicCoreEnergyTransport_eq_pairing]
    congr 2
    unfold periodicBandPairing
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [modeValue_of_mem (a := (periodicCoreEnergyEquiv D).symm (z τ)) hk, modeValue_of_mem (a := _) hk]
    simp only [z, ContinuousLinearEquiv.symm_apply_apply]
  refine ⟨hunitφ, hterm, ?_, hpair, ?_⟩
  · intro τ
    let vτ (t : ℝ) : ModeState D := fun k => heatFactor ν (a - physicalTime scale origin t) k • v k
    let v' : ModeState D := fun k =>
      (scale⁻¹ ^ 2 * viscousRate ν k) • (vτ τ k)
    have hclock : HasDerivAt (physicalTime scale origin) (scale⁻¹ ^ 2) τ := by
      simpa only [physicalTime, id_eq, mul_one] using
        (((hasDerivAt_id τ).const_mul (scale⁻¹ ^ 2)).add_const origin)
    have hstate : HasDerivAt vτ v' τ := by
      apply hasDerivAt_pi.mpr
      intro k
      have hscalar : HasDerivAt (fun t => heatFactor ν (a - physicalTime scale origin t) k)
          ((scale⁻¹ ^ 2 * viscousRate ν k) * heatFactor ν (a - physicalTime scale origin τ) k) τ := by
        have h := (((hasDerivAt_const τ a).sub hclock).const_mul (-viscousRate ν k)).exp
        simpa [heatFactor, mul_comm] using h
      change HasDerivAt (fun t => heatFactor ν (a - physicalTime scale origin t) k • v k)
        ((scale⁻¹ ^ 2 * viscousRate ν k) • (heatFactor ν (a - physicalTime scale origin τ) k • v k)) τ
      let x := scale⁻¹ ^ 2 * viscousRate ν k
      let y := heatFactor ν (a - physicalTime scale origin τ) k
      have hmul : (x * y) • v k = x • (y • v k) := by
        funext i
        change ((↑(x * y) : ℂ) * v k i) = (↑x : ℂ) * ((↑y : ℂ) * v k i)
        rw [Complex.ofReal_mul, mul_assoc]
      exact hmul ▸ hscalar.smul_const (𝕜' := ℝ) (v k)
    have hz := (periodicCoreEnergyEquiv D).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt τ hstate
    have hderiv : periodicCoreEnergyEquiv D v' = (periodicCoreEnergyViscosity D ν scale).adjoint (z τ) := by
      rw [periodicCoreEnergyViscosity_adjoint]
      ext ⟨k, i⟩
      rw [periodicCoreEnergyViscosity_apply, periodicCoreEnergyEquiv_apply]
      rfl
    exact hderiv ▸ hz
  · rw [← hterm, hpair]
    have hprofile : (fun k : WaveVector => heatFactor ν 0 k • v k) = v := by
      funext k i
      change ((↑(heatFactor ν 0 k) : ℂ) * v k i) = v k i
      simp [heatFactor]
    simpa only [b, physicalTime_normalizedTime hscale.ne', sub_self, hprofile] using
      mul_le_mul_of_nonneg_left hterminal (Real.sqrt_nonneg scale)

#print axioms HeatInputVelocityParent.exists_normalized_fourierAdjoint

end NavierStokes
