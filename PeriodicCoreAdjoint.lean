import AnnularAdjoint
import PeriodicCoreEquation
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Backward tests for the periodic Fourier core

The Euclidean norm is the Fourier component energy on the chosen section.
The normalized physical viscosity has gap `ν * ρ^2` on a section above
frequency `ρ * scale`, and acts as the linear operator in the exact core
equation used by the terminal adjoint.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

abbrev PeriodicCoreEnergySpace (O : Finset WaveVector) := EuclideanSpace ℂ ({k // k ∈ O} × Fin 3)

noncomputable scoped instance periodicCoreEnergyRealInner (O : Finset WaveVector) :
    InnerProductSpace ℝ (PeriodicCoreEnergySpace O) := InnerProductSpace.complexToReal

/-- Flatten the velocity components on the section into the Fourier energy
    space. The real structure records the real part of the Fourier pairing. -/
noncomputable def periodicCoreEnergyEquiv (O : Finset WaveVector) : ModeState O ≃L[ℝ] PeriodicCoreEnergySpace O :=
  ({ toFun := fun x => WithLp.toLp 2 (fun j => x j.1 j.2)
     invFun := fun z k i => z.ofLp (k, i)
     left_inv := fun _ => rfl
     right_inv := fun z => by ext ⟨k, i⟩; rfl
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : ModeState O ≃ₗ[ℝ] PeriodicCoreEnergySpace O).toContinuousLinearEquiv

@[simp] theorem periodicCoreEnergyEquiv_apply (O : Finset WaveVector) (x : ModeState O)
    (k : {n // n ∈ O}) (i : Fin 3) : (periodicCoreEnergyEquiv O x).ofLp (k, i) = x k i := rfl

theorem norm_sq_periodicCoreEnergyEquiv (O : Finset WaveVector) (x : ModeState O) :
    ‖periodicCoreEnergyEquiv O x‖ ^ 2 = ∑ k, ∑ i : Fin 3, ‖x k i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp only [periodicCoreEnergyEquiv_apply]

private noncomputable def sectionViscousModeOperator (O : Finset WaveVector) (ν : ℝ) :
    ModeState O →L[ℝ] ModeState O :=
  ContinuousLinearMap.pi fun k => viscousRate ν k • ContinuousLinearMap.proj k

/-- The normalized physical viscous multiplier in the section energy space. -/
noncomputable def periodicCoreEnergyViscosity (O : Finset WaveVector) (ν scale : ℝ) :
    PeriodicCoreEnergySpace O →L[ℝ] PeriodicCoreEnergySpace O :=
  (periodicCoreEnergyEquiv O).toContinuousLinearMap.comp
    ((scale⁻¹ ^ 2 • sectionViscousModeOperator O ν).comp (periodicCoreEnergyEquiv O).symm.toContinuousLinearMap)

theorem periodicCoreEnergyViscosity_apply (O : Finset WaveVector) (ν scale : ℝ)
    (z : PeriodicCoreEnergySpace O) (k : {n // n ∈ O}) (i : Fin 3) :
    (periodicCoreEnergyViscosity O ν scale z).ofLp (k, i) =
      (scale⁻¹ ^ 2 * viscousRate ν k) • z.ofLp (k, i) := by
  change scale⁻¹ ^ 2 • (viscousRate ν k • z.ofLp (k, i)) = _
  exact (mul_smul _ _ _).symm

theorem periodicCoreEnergyViscosity_eq_modes (O : Finset WaveVector) (ν scale : ℝ) (x : ModeState O) :
    periodicCoreEnergyViscosity O ν scale (periodicCoreEnergyEquiv O x) =
      periodicCoreEnergyEquiv O (scale⁻¹ ^ 2 • sectionViscousModes ν x) := by
  ext ⟨k, i⟩
  rw [periodicCoreEnergyViscosity_apply, periodicCoreEnergyEquiv_apply, periodicCoreEnergyEquiv_apply]
  change (scale⁻¹ ^ 2 * viscousRate ν k) • x k i = scale⁻¹ ^ 2 • ((viscousRate ν k : ℂ) • x k i)
  simp only [Complex.real_smul, smul_eq_mul, Complex.ofReal_mul, mul_assoc]

theorem periodicCoreEnergyViscosity_adjoint (O : Finset WaveVector) (ν scale : ℝ) :
    (periodicCoreEnergyViscosity O ν scale).adjoint = periodicCoreEnergyViscosity O ν scale := by
  ext1 z
  apply ext_inner_right ℝ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [real_inner_eq_re_inner ℂ, PiLp.inner_apply]
  congr 1
  apply Finset.sum_congr rfl
  rintro ⟨k, i⟩ _
  rw [periodicCoreEnergyViscosity_apply, periodicCoreEnergyViscosity_apply]
  change ⟪z.ofLp (k, i), (↑(scale⁻¹ ^ 2 * viscousRate ν k) : ℂ) • w.ofLp (k, i)⟫_ℂ =
    ⟪(↑(scale⁻¹ ^ 2 * viscousRate ν k) : ℂ) • z.ofLp (k, i), w.ofLp (k, i)⟫_ℂ
  simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal]

theorem periodicCoreEnergyViscosity_coercive {ν scale ρ : ℝ} (hν : 0 ≤ ν) (hscale : 0 < scale) (hρ : 0 ≤ ρ)
    (O : Finset WaveVector) (hlo : ∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k) (z : PeriodicCoreEnergySpace O) :
    (ν * ρ ^ 2) * ‖z‖ ^ 2 ≤ ⟪z, periodicCoreEnergyViscosity O ν scale z⟫_ℝ := by
  have hrate (k : {n // n ∈ O}) : ν * ρ ^ 2 ≤ scale⁻¹ ^ 2 * viscousRate ν k := by
    have hk := pow_le_pow_left₀ (mul_nonneg hρ hscale.le) (hlo k k.2) 2
    have hfreq : viscousRate ν k = ν * frequencyMagnitude k ^ 2 := by
      simp only [viscousRate, frequencyMagnitude, mul_pow, Real.sq_sqrt (waveLengthSq_nonneg _)]
    rw [hfreq]
    calc
      _ = scale⁻¹ ^ 2 * (ν * (ρ * scale) ^ 2) := by field_simp [hscale.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk hν) (sq_nonneg _)
  rw [real_inner_eq_re_inner ℂ, EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Finset.mul_sum]
  change (∑ j, (ν * ρ ^ 2) * ‖z.ofLp j‖ ^ 2) ≤ Complex.reCLM (∑ j, ⟪z.ofLp j,
    (periodicCoreEnergyViscosity O ν scale z).ofLp j⟫_ℂ)
  rw [map_sum]
  apply Finset.sum_le_sum
  rintro ⟨k, i⟩ _
  rw [periodicCoreEnergyViscosity_apply]
  change (ν * ρ ^ 2) * ‖z.ofLp (k, i)‖ ^ 2 ≤ Complex.reCLM
    ⟪z.ofLp (k, i), (↑(scale⁻¹ ^ 2 * viscousRate ν k) : ℂ) • z.ofLp (k, i)⟫_ℂ
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
  calc
    _ ≤ (scale⁻¹ ^ 2 * viscousRate ν k) * ‖z.ofLp (k, i)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (hrate k) (sq_nonneg _)
    _ = _ := by
      change _ = ((↑(scale⁻¹ ^ 2 * viscousRate ν k) : ℂ) * (↑‖z.ofLp (k, i)‖ : ℂ) ^ 2).re
      simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_mul, sub_zero, add_zero]

/-- The factor `sqrt scale` converts the physical velocity norm into the
    normalized velocity norm in three dimensions. -/
noncomputable def periodicCoreEnergyTransport (O : Finset WaveVector) (scale : ℝ) :
    ModeState O →L[ℝ] PeriodicCoreEnergySpace O :=
  Real.sqrt scale • (periodicCoreEnergyEquiv O).toContinuousLinearMap

theorem norm_sq_periodicCoreEnergyTransport {scale : ℝ} (hscale : 0 ≤ scale)
    (O : Finset WaveVector) (x : ModeState O) :
    ‖periodicCoreEnergyTransport O scale x‖ ^ 2 = scale * ∑ k, ∑ i : Fin 3, ‖x k i‖ ^ 2 := by
  change ‖Real.sqrt scale • periodicCoreEnergyEquiv O x‖ ^ 2 = _
  have hsmul : Real.sqrt scale • periodicCoreEnergyEquiv O x =
      (Real.sqrt scale : ℂ) • periodicCoreEnergyEquiv O x := by
    simpa only [Complex.real_smul, mul_one, one_smul] using
      (smul_assoc (Real.sqrt scale) (1 : ℂ) (periodicCoreEnergyEquiv O x)).symm
  rw [hsmul, norm_smul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt hscale, norm_sq_periodicCoreEnergyEquiv]

/-- Reading the adjoint back as a section profile gives the physical
    Fourier pairing with exactly the velocity norm scaling. -/
theorem real_inner_periodicCoreEnergyTransport_eq_pairing (O : Finset WaveVector) (scale : ℝ)
    (z : PeriodicCoreEnergySpace O) (x : ModeState O) :
    ⟪z, periodicCoreEnergyTransport O scale x⟫_ℝ = Real.sqrt scale *
      (periodicBandPairing O (modeValue O ((periodicCoreEnergyEquiv O).symm z)) (modeValue O x)).re := by
  have hflat : ⟪z, periodicCoreEnergyEquiv O x⟫_ℂ =
      periodicBandPairing O (modeValue O ((periodicCoreEnergyEquiv O).symm z)) (modeValue O x) := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    unfold periodicBandPairing
    rw [← Finset.sum_attach O]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro i _
    rw [RCLike.inner_apply', periodicCoreEnergyEquiv_apply, modeValue_of_mem (a := x) k.2,
      modeValue_of_mem (a := (periodicCoreEnergyEquiv O).symm z) k.2]
    rfl
  change ⟪z, Real.sqrt scale • periodicCoreEnergyEquiv O x⟫_ℝ = _
  have hsmul : Real.sqrt scale • periodicCoreEnergyEquiv O x =
      (Real.sqrt scale : ℂ) • periodicCoreEnergyEquiv O x := by
    simpa only [Complex.real_smul, mul_one, one_smul] using
      (smul_assoc (Real.sqrt scale) (1 : ℂ) (periodicCoreEnergyEquiv O x)).symm
  rw [real_inner_eq_re_inner ℂ, hsmul, inner_smul_right, hflat]
  change ((Real.sqrt scale : ℂ) * (periodicBandPairing O
    (modeValue O ((periodicCoreEnergyEquiv O).symm z)) (modeValue O x))).re = _
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Transport the exact mode equation into the normalized Fourier energy space. -/
theorem hasDerivWithinAt_periodicCoreEnergy {J : Set ℝ} {τ ν scale : ℝ} {O : Finset WaveVector}
    {y : ℝ → ModeState O} {f : ModeState O}
    (hy : HasDerivWithinAt y (-(scale⁻¹ ^ 2 • sectionViscousModes ν (y τ)) + f) J τ) :
    let E := periodicCoreEnergyTransport O scale
    HasDerivWithinAt (fun t => E (y t)) (-(periodicCoreEnergyViscosity O ν scale (E (y τ))) + E f) J τ := by
  intro E
  have h := E.hasFDerivAt.comp_hasDerivWithinAt τ hy
  refine h.congr_deriv ?_
  have hlinear : E (scale⁻¹ ^ 2 • sectionViscousModes ν (y τ)) = periodicCoreEnergyViscosity O ν scale (E (y τ)) := by
    change (Real.sqrt scale) • periodicCoreEnergyEquiv O (scale⁻¹ ^ 2 • sectionViscousModes ν (y τ)) =
      periodicCoreEnergyViscosity O ν scale ((Real.sqrt scale) • periodicCoreEnergyEquiv O (y τ))
    rw [← periodicCoreEnergyViscosity_eq_modes, map_smul]
  rw [map_add, map_neg, hlinear]

private theorem uniformFourierDecayOn_modeValue {J : Set ℝ} (hJ : IsCompact J) {O : Finset WaveVector}
    {x : ℝ → ModeState O} (hx : ContinuousOn x J) : UniformFourierDecayOn J (fun t => modeValue O (x t)) := by
  obtain ⟨M, hM⟩ := hJ.exists_bound_of_continuousOn hx
  intro p
  let W := ∑ k ∈ O, waveWeight p k
  have hW : 0 ≤ W := Finset.sum_nonneg fun k _ => waveWeight_nonneg p k
  refine ⟨W * max M 0, mul_nonneg hW (le_max_right _ _), fun t ht k => ?_⟩
  change waveWeight p k * ‖modeValue O (x t) k‖ ≤ W * max M 0
  by_cases hk : k ∈ O
  · rw [modeValue_of_mem (a := x t) hk]
    have hkW : waveWeight p k ≤ W := Finset.single_le_sum (fun j _ => waveWeight_nonneg p j) hk
    have hnorm : ‖x t ⟨k, hk⟩‖ ≤ max M 0 :=
      (norm_le_pi_norm (x t) ⟨k, hk⟩).trans ((hM t ht).trans (le_max_left _ _))
    exact mul_le_mul hkW hnorm (norm_nonneg _) hW
  · rw [modeValue_of_notMem (a := x t) hk, norm_zero, mul_zero]
    exact mul_nonneg hW (le_max_right _ _)

private theorem continuousOn_modeValue {J : Set ℝ} {O : Finset WaveVector} {x : ℝ → ModeState O}
    (hx : ContinuousOn x J) (k : WaveVector) : ContinuousOn (fun t => modeValue O (x t) k) J := by
  by_cases hk : k ∈ O
  · simpa only [modeValue, dif_pos hk, Function.comp_apply] using (continuous_apply ⟨k, hk⟩).comp_continuousOn hx
  · simpa only [modeValue, dif_neg hk] using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ComplexVelocity)) J)

private theorem continuousOn_sectionProjectedConvection {J : Set ℝ} (O : Finset WaveVector)
    {a b : ℝ → WaveVector → ComplexVelocity} (ha : UniformFourierDecayOn J a) (hb : UniformFourierDecayOn J b)
    (hca : ∀ k, ContinuousOn (fun t => a t k) J) (hcb : ∀ k, ContinuousOn (fun t => b t k) J) :
    ContinuousOn (fun t => sectionProjectedConvection O (a t) (b t)) J := by
  apply continuousOn_pi.mpr
  intro k
  exact (smooth_lerayMode k.1).continuous.comp_continuousOn (continuousOn_fullConvection ha hb hca hcb k.1)

private theorem continuousOn_periodicCoreModeSources {J : Set ℝ} (hJ : IsCompact J) {O : Finset WaveVector}
    (ν scale : ℝ) {P P' : ℝ → ModeState O →L[ℝ] ModeState O} {c : ℝ → WaveVector → ComplexVelocity}
    (hP : ContinuousOn P J) (hP' : ContinuousOn P' J)
    (hc : ∀ k, ContinuousOn (fun t => c t k) J) (hdecay : UniformFourierDecayOn J c) :
    ContinuousOn (fun t => periodicCoreQuadraticModes scale (P t) (c t)) J ∧
      ∀ j, ContinuousOn (fun t => periodicCoreResidualModes ν scale (P t) (P' t) (c t) j) J := by
  let x (t : ℝ) : ModeState O := fun k => c t k
  let y (t : ℝ) := P t (x t)
  let v (t : ℝ) := modeValue O (y t)
  let w (t : ℝ) := modeValue O (x t)
  let d (t : ℝ) := w t - v t
  let e (t : ℝ) := c t - w t
  have hx : ContinuousOn x J := continuousOn_pi.mpr fun k => hc k.1
  have hy : ContinuousOn y J := hP.clm_apply hx
  have hv := uniformFourierDecayOn_modeValue hJ hy
  have hw := uniformFourierDecayOn_modeValue hJ hx
  have hvc (k : WaveVector) : ContinuousOn (fun t => v t k) J := continuousOn_modeValue hy k
  have hwc (k : WaveVector) : ContinuousOn (fun t => w t k) J := continuousOn_modeValue hx k
  have hd : UniformFourierDecayOn J d := hw.sub hv
  have he : UniformFourierDecayOn J e := hdecay.sub hw
  have hdc (k : WaveVector) : ContinuousOn (fun t => d t k) J := (hwc k).sub (hvc k)
  have hec (k : WaveVector) : ContinuousOn (fun t => e t k) J := (hc k).sub (hwc k)
  let D := sectionViscousModes (O := O) ν
  have hD : Continuous D := by
    apply continuous_pi
    intro k
    exact (continuous_apply k).const_smul (viscousRate ν k : ℂ)
  have hvv := continuousOn_sectionProjectedConvection O hv hv hvc hvc
  refine ⟨(hvv.const_smul (scale⁻¹ ^ 2 : ℝ)).neg, ?_⟩
  intro j
  fin_cases j
  · exact hP'.clm_apply hx
  · exact ((hD.comp_continuousOn hy).sub (hP.clm_apply (hD.comp_continuousOn hx))).const_smul (scale⁻¹ ^ 2 : ℝ)
  · exact (hvv.sub (hP.clm_apply hvv)).const_smul (scale⁻¹ ^ 2 : ℝ)
  · exact ((hP.clm_apply (continuousOn_sectionProjectedConvection O hd hv hdc hvc)).const_smul (scale⁻¹ ^ 2 : ℝ)).neg
  · exact ((hP.clm_apply (continuousOn_sectionProjectedConvection O hv hd hvc hdc)).const_smul (scale⁻¹ ^ 2 : ℝ)).neg
  · exact ((hP.clm_apply (continuousOn_sectionProjectedConvection O hd hd hdc hdc)).const_smul (scale⁻¹ ^ 2 : ℝ)).neg
  · exact ((hP.clm_apply (continuousOn_sectionProjectedConvection O he hdecay hec hc)).const_smul (scale⁻¹ ^ 2 : ℝ)).neg
  · exact ((hP.clm_apply (continuousOn_sectionProjectedConvection O hw he hwc hec)).const_smul (scale⁻¹ ^ 2 : ℝ)).neg

/-- On a regular physical prefix, the normalized core sources are continuous
    on the closed chart interval. -/
theorem SolvesOn.continuousOn_periodicCoreSources {T ν scale origin r s : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hscale : 0 < scale) (hr : 0 ≤ r) (hs : s < T) (O : Finset WaveVector)
    (P P' : ℝ → ModeState O →L[ℝ] ModeState O) :
    let J := Icc (normalizedTime scale origin r) (normalizedTime scale origin s)
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, physicalTime scale origin t))
    let E := periodicCoreEnergyTransport O scale
    ContinuousOn P J → ContinuousOn P' J →
      ContinuousOn (fun t => E (periodicCoreQuadraticModes scale (P t) (c t))) J ∧
      ∀ j, ContinuousOn (fun t => E (periodicCoreResidualModes ν scale (P t) (P' t) (c t) j)) J := by
  intro J c E hP hP'
  have hclock : MapsTo (physicalTime scale origin) J (Icc 0 s) := by
    intro t ht
    exact ⟨hr.trans ((physicalTime_normalizedTime hscale.ne' origin r).symm.trans_le
      (physicalTime_monotone scale origin ht.1)),
      (physicalTime_monotone scale origin ht.2).trans_eq (physicalTime_normalizedTime hscale.ne' origin s)⟩
  have hclockc : ContinuousOn (physicalTime scale origin) J := by unfold physicalTime; fun_prop
  have hc (k : WaveVector) : ContinuousOn (fun t => c t k) J :=
    (hu.continuousOn_velocityFourierCoeff hs k).comp hclockc hclock
  have hdec : UniformFourierDecayOn J c := by
    obtain h := uniformFourierDecayOn_of_smooth_periodic_prefix hu.velocitySmooth hu.velocityPeriodic hs
    intro n
    obtain ⟨M, hM, hbound⟩ := h n
    exact ⟨M, hM, fun t ht => hbound (physicalTime scale origin t) (hclock ht)⟩
  obtain ⟨hf, hR⟩ := continuousOn_periodicCoreModeSources (J := J) isCompact_Icc ν scale hP hP' hc hdec
  exact ⟨E.continuous.comp_continuousOn hf, fun j => E.continuous.comp_continuousOn (hR j)⟩

set_option maxHeartbeats 1700000 in
/-- Apply the terminal adjoint to the exact periodic core equation. The
    annular frequency bound supplies coercivity, and the two source outcomes
    concern the internal projected convection and the explicit residuals. -/
theorem SolvesOn.exists_periodic_core_backward_crossing {T ν scale origin r s ρ frontier cap : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hscale : 0 < scale) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T)
    (hρ : 0 < ρ) (hfrontier : 0 < frontier) (hcap : 0 < cap)
    (O : Finset WaveVector) (hlo : ∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k)
    (p₀ p₂ p'₀ p'₂ : ℝ → WaveVector → ℝ) (Q C Q' C' : ℝ → PeriodicSignalL2 →L[ℝ] PeriodicSignalL2)
    (φ : PeriodicCoreEnergySpace O) (hφ : ‖φ‖ = 1) :
    let a := normalizedTime scale origin r
    let b := normalizedTime scale origin s
    let J := Icc a b
    let G (t : ℝ) := periodicCoreSignalFilter O (p₀ t) (p₂ t) (Q t) (C t)
    let G' (t : ℝ) := periodicCoreSignalFilter O (p₀ t) (p'₂ t) (Q t) (C t) +
      periodicCoreSignalFilter O (p₀ t) (p₂ t) (Q' t) (C t) + periodicCoreSignalFilter O (p₀ t) (p₂ t) (Q t) (C' t) +
      periodicCoreSignalFilter O (p'₀ t) (p₂ t) (Q t) (C t)
    let P (t : ℝ) := periodicCoreModeFilter O (G t)
    let P' (t : ℝ) := periodicCoreModeFilter O (G' t)
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, physicalTime scale origin t))
    let E := periodicCoreEnergyTransport O scale
    let y (t : ℝ) := E (P t (fun k => c t k))
    let f (t : ℝ) := E (periodicCoreQuadraticModes scale (P t) (c t))
    let R (j : Fin 8) (t : ℝ) := E (periodicCoreResidualModes ν scale (P t) (P' t) (c t) j)
    let A := periodicCoreEnergyViscosity O ν scale
    let κ := ν * ρ ^ 2
    (∀ t ∈ J, ∀ k ∈ O, HasDerivWithinAt (fun q => p₀ q k) (p'₀ t k) J t ∧
      HasDerivWithinAt (fun q => p₂ q k) (p'₂ t k) J t) →
    (∀ t ∈ J, HasDerivWithinAt Q (Q' t) J t ∧ HasDerivWithinAt C (C' t) J t) →
    ContinuousOn P' J →
    (∀ t ∈ J, ‖y t‖ ≤ cap) → frontier ≤ |⟪y b, φ⟫_ℝ| →
    ∃ z : ℝ → PeriodicCoreEnergySpace O, z b = φ ∧
      (∀ t ∈ J, HasDerivWithinAt z (A.adjoint (z t)) J t) ∧
      (∀ t ∈ J, ‖z t‖ ≤ Real.exp (-κ * (b - t))) ∧ (∫ t in a..b, ‖z t‖ ^ 2) ≤ 1 / (2 * κ) ∧
      (frontier / 2 ≤ |⟪y a, z a⟫_ℝ| ∨ ∃ q ∈ Ioo a b, |⟪y q, z q⟫_ℝ| = frontier / 2 ∧
        (∀ t ∈ Ioc q b, frontier / 2 < |⟪y t, z t⟫_ℝ|) ∧ b - q ≤ Real.log (2 * cap / frontier) / κ ∧
        (frontier / 4 ≤ |∫ t in q..b, ⟪f t, z t⟫_ℝ| ∨ ∃ j, frontier / 32 ≤ |∫ t in q..b, ⟪R j t, z t⟫_ℝ|)) := by
  intro a b J G G' P P' c E y f R A κ hp hQC hP' hsize hhit
  have hab : a ≤ b := normalizedTime_monotone scale origin hrs
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  have hP (t : ℝ) (ht : t ∈ J) : HasDerivWithinAt P (P' t) J t :=
    hasDerivWithinAt_periodicCoreModeFilter O (hasDerivWithinAt_periodicCoreSignalFilter O
      (fun k hk => (hp t ht k hk).1) (fun k hk => (hp t ht k hk).2) (hQC t ht).1 (hQC t ht).2)
  obtain ⟨hf, hR⟩ := hu.continuousOn_periodicCoreSources (origin := origin) hscale hr hs O P P'
    (fun t ht => (hP t ht).continuousWithinAt) hP'
  have hy (t : ℝ) (ht : t ∈ J) : HasDerivWithinAt y (-(A (y t)) + (f t + ∑ j, R j t)) J t := by
    have h := hu.hasDerivWithinAt_periodic_core_equation hν hscale hr hs ht O p₀ p₂ (p'₀ t) (p'₂ t) Q C (Q' t) (C' t)
      (fun k hk => (hp t ht k hk).1) (fun k hk => (hp t ht k hk).2) (hQC t ht).1 (hQC t ht).2
    have he := hasDerivWithinAt_periodicCoreEnergy h
    change HasDerivWithinAt y (-(A (y t)) + E
      (periodicCoreQuadraticModes scale (P t) (c t) + ∑ j, periodicCoreResidualModes ν scale (P t) (P' t) (c t) j)) J t at he
    simpa only [map_add, map_sum, f, R] using he
  have h := exists_annular_adjoint_first_crossing hab hκ hfrontier hcap (by decide : 0 < 8)
    (fun _ : ℝ => A) continuousOn_const (fun _ _ => periodicCoreEnergyViscosity_coercive hν.le hscale hρ.le O hlo)
    R φ hφ hy hf hR hsize hhit
  simpa only [Nat.cast_ofNat, show (4 : ℝ) * 8 = 32 by norm_num] using h

end NavierStokes
