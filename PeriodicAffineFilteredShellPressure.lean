import PeriodicAffineShellPressureSourcePairing
import PeriodicAffineOutputGatedSource
import PeriodicRecordedAffineAnnularSplit

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace NavierStokes

/-- The pressure section retains the sum frequency of the two inputs. -/
def periodicPressureSectionGate (O : Finset WaveVector) (k : WaveVector) : ℝ :=
  if k ∈ O then 1 else 0

theorem periodicPressureSectionGate_mem_Icc (O : Finset WaveVector) (k : WaveVector) :
    periodicPressureSectionGate O k ∈ Icc (0 : ℝ) 1 := by
  by_cases hk : k ∈ O <;> simp [periodicPressureSectionGate, hk]

/-- The exact physical pairing of the annular pressure with a compact scalar test. -/
theorem integral_mul_periodicTerminalAnnularPressure_eq_stressModes
    {w : Space → Space} (hw : SmoothPeriodicSolenoidal w) (O : Finset WaveVector)
    (A : Space →L[ℝ] Space) (center : Space) (σ : ℝ)
    {f : Space → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    (∫ x, σ * periodicTerminalAnnularPressure O (velocityFourierCoeff w) (A x + center) * f x) =
      (∑ k ∈ O, (σ : ℂ) * periodicStressPressureMode (periodicVelocityStressCoeff w) k *
        affineScalarFourierTest A center (fun x => (f x : ℂ)) k).re := by
  let h := fourierPressure (velocityFourierCoeff w)
  let F (x : Space) : ℂ := f x
  let d (k : WaveVector) (x : Space) := (σ : ℂ) * h k * (F x * modeCharacter k (A x + center))
  have hI (k : WaveVector) : Integrable (d k) := by
    have hcont : Continuous (fun x => F x * modeCharacter k (A x + center)) :=
      (Complex.continuous_ofReal.comp hf).mul ((smooth_modeCharacter k).continuous.comp (A.continuous.add continuous_const))
    have hsupp : HasCompactSupport (fun x => F x * modeCharacter k (A x + center)) := by
      apply hfc.of_isClosed_subset (isClosed_tsupport _)
      exact closure_mono fun x hx hz => hx (by simp [F, hz])
    exact (hcont.integrable_of_hasCompactSupport hsupp).const_mul _
  have hsum : Integrable (fun x => ∑ k ∈ O, d k x) := integrable_finset_sum _ (fun k _ => hI k)
  have hval (x : Space) : σ * periodicTerminalAnnularPressure O (velocityFourierCoeff w) (A x + center) * f x =
      (∑ k ∈ O, d k x).re := by
    have hfactor : (∑ k ∈ O, d k x) =
        ((σ * f x : ℝ) : ℂ) * scalarPolynomial O h (A x + center) := by
      rw [scalarPolynomial, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      dsimp only [d, F]
      push_cast
      ring
    rw [hfactor, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    change σ * (scalarPolynomial O h (A x + center)).re * f x = _
    ring
  simp_rw [hval]
  have hreal : (∫ x : Space, (∑ k ∈ O, d k x).re) = (∫ x : Space, ∑ k ∈ O, d k x).re :=
    integral_re hsum
  rw [hreal, integral_finset_sum _ (fun k _ => hI k)]
  apply congrArg Complex.re
  apply Finset.sum_congr rfl
  intro k _
  change (∫ x, ((σ : ℂ) * fourierPressure (velocityFourierCoeff w) k) *
    (F x * modeCharacter k (A x + center))) = _
  calc
    _ = ((σ : ℂ) * fourierPressure (velocityFourierCoeff w) k) * affineScalarFourierTest A center F k :=
      integral_const_mul _ (fun x : Space => F x * modeCharacter k (A x + center))
    _ = _ := by simp only [fourierPressure_velocityFourierCoeff_eq_stress hw k, F]

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4500000 in
/-- Pairing the pressure on the actual annular output section leaves both
    physical velocity inputs in the normalized source unchanged. -/
theorem SolvesOn.affineCutoffAnnularPressure_work_eq_normalizedSource
    {T ν origin t : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (O : Finset WaveVector) (scale : ℝˣ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space) (ht : physicalTime scale origin t ∈ Ico 0 T)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    {Ψ : V → C³} (hΨ : Continuous Ψ)
    (hmean : velocityFourierCoeff (fun x => u (x, physicalTime scale origin t)) 0 = 0) :
    let clock := physicalTime scale origin
    let B := parabolicFrame (fun _ => scale) F
    let σ := (scale : ℝ)⁻¹ ^ 2
    let pO : Pressure := fun z => periodicTerminalAnnularPressure O (velocityFourierCoeff (fun x => u (x, z.2))) z.1
    let P := affinePressure clock center B pO
    let g (x : Space) : Space := fun i => fderiv ℝ (χ ∘ chart.symm) x (basis i)
    let profile (x : Space) : ℂ := (dotVelocity (complexPacketRealVelocity (Ψ (chart.symm x))) (g x) : ℝ)
    let H := affineShellPressureKernel scale (F t) (center t) profile
    ∀ hk : Summable (periodicSourceKernelWeight H),
      (∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ y)) ((σ * P (chart y, t)) • g (chart y))) =
        (⟪physicalSourceOutputRealMultiplier (periodicPressureSectionGate O) (periodicPressureSectionGate_mem_Icc O)
          (periodicSourceTest zero_lt_one H hk), normalizedFourierSourceAt hu zero_lt_one 0 (clock t)⟫_ℂ).re := by
  intro clock B σ pO P g profile H hk
  let w (x : Space) := u (x, clock t)
  let A : Space →L[ℝ] Space := (scale : ℝ)⁻¹ • (F t).toContinuousLinearMap
  let f (x : Space) := dotVelocity (complexPacketRealVelocity (Ψ (chart.symm x))) (g x)
  let gate := periodicPressureSectionGate O
  have hgate := periodicPressureSectionGate_mem_Icc O
  have hw := hu.smoothPeriodicSolenoidal_slice ht
  obtain ⟨hk', heq⟩ := physicalSourceOutputRealMultiplier_periodicSourceTest_eq gate hgate H hk
  rw [heq, hu.inner_periodicSourceTest_eq_tsum ht hmean _ hk'
    (summable_norm_outputGated_affineShellPressureKernel_terms hw scale (F t) (center t) profile gate hgate).of_norm,
    tsum_outputGated_affineShellPressureKernel_terms_eq_stressModes hw scale (F t) (center t) profile gate hgate]
  have hg : Continuous g := continuous_pi fun i =>
    ((hχ.comp chart.symm.contDiff).continuous_fderiv (by simp)).clm_apply continuous_const
  have hf : Continuous f := continuous_dotVelocity
    (complexPacketRealVelocity.continuous.comp (hΨ.comp chart.symm.continuous)) hg
  have hfc : HasCompactSupport f := by
    apply (hc.comp_homeomorph chart.symm.toHomeomorph).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra hx'
    have hzero : fderiv ℝ (χ ∘ chart.symm) x = 0 := fderiv_of_notMem_tsupport ℝ hx'
    exact hx (by simp [f, g, hzero, dotVelocity])
  have hchart : MeasurePreserving (chart : V → Space) vol volume := PiLp.volume_preserving_ofLp (Fin 3)
  have hpos (y : Space) : B t y = A y := parabolicFrame_apply (fun _ => scale) F t y
  calc
    _ = ∫ x : Space, σ * periodicTerminalAnnularPressure O (velocityFourierCoeff w) (A x + center t) * f x := by
      rw [← hchart.integral_comp chart.toHomeomorph.measurableEmbedding]
      apply integral_congr_ae
      refine Eventually.of_forall fun y => ?_
      have hp : P (chart y, t) = periodicTerminalAnnularPressure O (velocityFourierCoeff w) (A (chart y) + center t) := by
        change periodicTerminalAnnularPressure O (velocityFourierCoeff w) (B t (chart y) + center t) = _
        rw [hpos]
      change dotVelocity (complexPacketRealVelocity (Ψ y)) ((σ * P (chart y, t)) • g (chart y)) =
        σ * periodicTerminalAnnularPressure O (velocityFourierCoeff w) (A (chart y) + center t) * f (chart y)
      rw [← hp]
      simp only [f, chart.symm_apply_apply]
      simp only [dotVelocity, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = (∑ k ∈ O, (σ : ℂ) * periodicStressPressureMode (periodicVelocityStressCoeff w) k *
        affineScalarFourierTest A (center t) profile k).re :=
      integral_mul_periodicTerminalAnnularPressure_eq_stressModes hw O A (center t) σ hf hfc
    _ = _ := by
      apply congrArg Complex.re
      rw [tsum_eq_sum (s := O) (fun k hk => by simp [gate, periodicPressureSectionGate, hk])]
      exact Finset.sum_congr rfl fun k hk => by
        simp only [gate, periodicPressureSectionGate, if_pos hk, Complex.ofReal_one, one_mul, A, σ, w, clock]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4500000 in
/-- The projected pressure shell has the same one-cell source norm cap as
    the full pressure shell, by contractivity of the output restriction. -/
theorem SolvesOn.exists_affineCutoffAnnularPressure_normalizedSource_bound
    {T ν origin t : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (O : Finset WaveVector) (scale : ℝˣ) (hscale : 1 ≤ (scale : ℝ))
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space) (ht : physicalTime scale origin t ∈ Ico 0 T)
    (hdet : LinearMap.det (F t).toLinearEquiv.toLinearMap = 1)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (corner : Space)
    (hcell : tsupport (χ ∘ chart.symm) ⊆ affinePosition scale (center t) (F t) ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    {Ψ : V → C³} (hΨ : Continuous Ψ)
    (hmean : velocityFourierCoeff (fun x => u (x, physicalTime scale origin t)) 0 = 0) :
    let clock := physicalTime scale origin
    let B := parabolicFrame (fun _ => scale) F
    let σ := (scale : ℝ)⁻¹ ^ 2
    let pO : Pressure := fun z => periodicTerminalAnnularPressure O (velocityFourierCoeff (fun x => u (x, z.2))) z.1
    let P := affinePressure clock center B pO
    let g (x : Space) : Space := fun i => fderiv ℝ (χ ∘ chart.symm) x (basis i)
    let profile (x : Space) : ℂ := (dotVelocity (complexPacketRealVelocity (Ψ (chart.symm x))) (g x) : ℝ)
    let H := affineShellPressureKernel scale (F t) (center t) profile
    ∃ hk : Summable (periodicSourceKernelWeight H),
      let G := physicalSourceOutputRealMultiplier (periodicPressureSectionGate O) (periodicPressureSectionGate_mem_Icc O)
        (periodicSourceTest zero_lt_one H hk)
      (∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ y)) ((σ * P (chart y, t)) • g (chart y))) =
        (⟪G, normalizedFourierSourceAt hu zero_lt_one 0 (clock t)⟫_ℂ).re ∧
      ‖G‖ ^ 2 ≤ 360 * (scale : ℝ)⁻¹ ^ 2 * (2 * (∫ y, ‖profile y‖) ^ 2 + ∫ y, ‖profile y‖ ^ 2) := by
  intro clock B σ pO P g profile H
  have hg : Continuous g := continuous_pi fun i =>
    ((hχ.comp chart.symm.contDiff).continuous_fderiv (by simp)).clm_apply continuous_const
  have hprof : Continuous profile := Complex.continuous_ofReal.comp
    (continuous_dotVelocity (complexPacketRealVelocity.continuous.comp (hΨ.comp chart.symm.continuous)) hg)
  have hprofSupp : tsupport profile ⊆ tsupport (χ ∘ chart.symm) := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra hx'
    have hzero : fderiv ℝ (χ ∘ chart.symm) x = 0 := fderiv_of_notMem_tsupport ℝ hx'
    exact hx (by simp [profile, g, hzero, dotVelocity])
  obtain ⟨hk, hbound⟩ := exists_affineShellPressureKernel_source_bound hscale (F t) hdet
    (center t) corner hprof (hprofSupp.trans hcell)
  refine ⟨hk, hu.affineCutoffAnnularPressure_work_eq_normalizedSource O scale F center ht χ hχ hc hΨ hmean hk, ?_⟩
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_physicalSourceOutputRealMultiplier_le
    (periodicPressureSectionGate O) (periodicPressureSectionGate_mem_Icc O) (periodicSourceTest zero_lt_one H hk)) 2).trans hbound

end NavierStokes
