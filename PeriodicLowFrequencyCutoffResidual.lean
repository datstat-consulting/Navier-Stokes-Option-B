import PeriodicLowFrequencyHessian
import AffineCutoffDriftResidual
import AffineProjectedAnnularEnergyTest

/-!
# Cutoff commutator of the periodic low-frequency remainder

The rescaled periodic Hessian gives the time majorant for the cutoff
Taylor commutator on the affine strip. The estimate uses the initial
periodic energy and the normalized energy bound of the receiver.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace NNReal SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- The Taylor coefficient of the parameterized field is the periodic
    chart drift before multiplication by the spatial cutoff. -/
theorem affineTaylorDrift_periodicLowParameters_eq (a M : ℝ) (e : Space ≃L[ℝ] Space)
    (x : Space) (w : Space → Space) (y : V) :
    let S := annularCutoffModes M
    let q := periodicLowParameters S a e x (velocityFourierCoeff w)
    affineTaylorDrift (periodicLowVelocityFromParameters S) (q, y) =
      chart.symm (parabolicAffineRemainderDrift a e (periodicLowFrequencyVelocity M w) x (chart y)) := by
  intro S q
  let b (z : V) := periodicLowVelocityFromParameters S (q, z)
  have heq : b = euclideanParabolicLowVelocity a e (periodicLowFrequencyVelocity M w) x :=
    funext (periodicLowVelocityFromParameters_eq a M e x w)
  change b y - b 0 - fderiv ℝ b 0 y = _
  rw [heq]
  exact euclideanParabolicLowVelocity_remainder_eq a e
    ((smooth_periodicLowFrequencyVelocity M w).differentiable (by simp)) x y

/-- The spatial cutoff of the contravariant periodic low-frequency drift. -/
noncomputable def periodicLowCutoffTaylorCoefficients (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (a M : ℝ) (e : Space ≃L[ℝ] Space) (x : Space) (w : Space → Space) :
    Fin 3 → 𝓢(V, ℝ) :=
  let S := annularCutoffModes M
  let t := periodicLowParameters S a e x (velocityFourierCoeff w)
  schwartzCutoffDrift χ hχ hc (fun y => affineTaylorDrift (periodicLowVelocityFromParameters S) (t, y))
    ((smooth_affineTaylorDrift (smooth_periodicLowVelocityFromParameters S)).comp
      (contDiff_const.prodMk contDiff_id))

theorem periodicLowCutoffTaylorCoefficients_apply (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (a M : ℝ) (e : Space ≃L[ℝ] Space) (x : Space) (w : Space → Space)
    (i : Fin 3) (y : V) :
    periodicLowCutoffTaylorCoefficients χ hχ hc a M e x w i y =
      χ y * (chart.symm (parabolicAffineRemainderDrift a e (periodicLowFrequencyVelocity M w) x (chart y))) i := by
  let S := annularCutoffModes M
  let t := periodicLowParameters S a e x (velocityFourierCoeff w)
  change χ y * (affineTaylorDrift (periodicLowVelocityFromParameters S) (t, y)) i = _
  rw [affineTaylorDrift_periodicLowParameters_eq a M e x w y]

/-- The projected cutoff commutator of one periodic low-frequency slice. -/
noncomputable def periodicLowCutoffTaylorDriftCommutator (σ : ℝ) (hσ : 1 ≤ σ)
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    (G : C³ ≃L[ℂ] C³) (m : ℕ) (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (a M : ℝ) (e : Space ≃L[ℝ] Space) (x : Space) (w : Space → Space) : Packet →L[ℝ] Packet :=
  let S := annularCutoffModes M
  let t := periodicLowParameters S a e x (velocityFourierCoeff w)
  transportedCutoffTaylorDriftCommutator σ hσ A hdet G m ψ hψ χ hχ hc
    (periodicLowVelocityFromParameters S) (smooth_periodicLowVelocityFromParameters S) t

/-- The difference of the two physical weak transport pairings. -/
noncomputable def periodicLowCutoffTaylorDriftWork
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    (G : C³ ≃L[ℂ] C³) (m : ℕ) (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (a M : ℝ) (e : Space ≃L[ℝ] Space) (x : Space) (w : Space → Space)
    (f g : 𝓢(V, C³)) : ℝ :=
    let q := periodicLowCutoffTaylorCoefficients χ hχ hc a M e x w
    let Q := affineProjectedShortTimeAntiWick G (affineAntiWickWindow A ψ)
      (affineAntiWickWindow_normalized A hdet ψ hψ) (affineExpandingAntiWickMask A m)
      (measurable_affineExpandingAntiWickMask A m) (abs_affineExpandingAntiWickMask_le A m)
    (⟪Q (f.toLp 2 volume), (schwartzDriftTestAdjoint q g).toLp 2 volume⟫_ℂ -
      ⟪Q ((schwartzDriftTransport q f).toLp 2 volume), g.toLp 2 volume⟫_ℂ).re

set_option maxHeartbeats 750000 in
set_option maxRecDepth 3000 in
/-- The physical weak transport terms give the real Bessel pairing of the
    periodic cutoff commutator on smooth input and test fields. -/
theorem periodicLowCutoffTaylorDriftCommutator_schwartz {σ : ℝ} (hσ : 1 ≤ σ)
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    (G : C³ ≃L[ℂ] C³) (m : ℕ) (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (a M : ℝ) (e : Space ≃L[ℝ] Space) (x : Space) (w : Space → Space)
    (f g : 𝓢(V, C³)) {v : Packet} (hv : RepresentsFourierSobolev σ (g.toLp 2 volume) v) :
    (⟪periodicLowCutoffTaylorDriftCommutator σ hσ A hdet G m ψ hψ χ hχ hc a M e x w
        (f.toLp 2 volume), v⟫_ℂ).re =
      periodicLowCutoffTaylorDriftWork A hdet G m ψ hψ χ hχ hc a M e x w f g := by
  exact transportedCutoffTaylorDriftCommutator_schwartz hσ A hdet G m ψ hψ χ hχ hc
    (periodicLowVelocityFromParameters (annularCutoffModes M))
    (smooth_periodicLowVelocityFromParameters (annularCutoffModes M))
    (periodicLowParameters (annularCutoffModes M) a e x (velocityFourierCoeff w)) f g hv

set_option maxRecDepth 2400 in
/-- On a finite affine strip, the cutoff Taylor commutator of the periodic
    low-frequency velocity decays as (a^{-1/5}) at the cutoff (a^\theta).
    Smooth auxiliary parameters and a continuous parameter path
    provide the time regularity of the drift coefficients. -/
theorem SolvesOn.exists_memLp_eLpNorm_periodicLowCutoffTaylorDriftResidual_le
    {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν)
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {μ : Measure X} [IsFiniteMeasure μ] {σ : ℝ} (hσ : 1 ≤ σ)
    (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    (L I P Le Ie : ℝ) (hIe : 0 ≤ Ie)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    {K R : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hχ₁ : ∀ x, |χ x| ≤ 1) (hχ' : ∀ x, ‖fderiv ℝ χ x‖ ≤ K)
    (hsupp : tsupport χ ⊆ Metric.closedBall 0 R) :
    ∃ C ≥ (0 : ℝ), ∀ {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      {τ : X → Y} (_ : Continuous τ) {A : X → V ≃L[ℝ] V}
      (hdet : ∀ t, LinearMap.det (A t).toLinearEquiv.toLinearMap = 1)
      (_ : Continuous (fun t => (A t).toContinuousLinearMap))
      (_ : Continuous (fun t => (A t).symm.toContinuousLinearMap))
      {G : X → C³ ≃L[ℂ] C³}
      (_ : Continuous (fun t => (G t).toContinuousLinearMap))
      (_ : Continuous (fun t => (G t).symm.toContinuousLinearMap))
      (_ : ∀ t, ‖(A t).toContinuousLinearMap‖ ≤ L)
      (_ : ∀ t, ‖(A t).symm.toContinuousLinearMap‖ ≤ I)
      (_ : ∀ t, ‖(G t).symm.toContinuousLinearMap‖ * ‖(G t).toContinuousLinearMap‖ ≤ P)
      (m : ℕ) (a : ℝ) (_ : 1 ≤ a) (θ : ℝ) (_ : θ ∈ Icc (0 : ℝ) (4 / 5))
      (clock : X → ℝ) (_ : ∀ t, clock t ∈ Ico 0 T)
      (e : X → Space ≃L[ℝ] Space)
      (_ : ∀ t, ‖(e t).toContinuousLinearMap‖ ≤ Le)
      (_ : ∀ t, ‖(e t).symm.toContinuousLinearMap‖ ≤ Ie)
      (center : X → Space) (b : Y × V → V) (hb : ContDiff ℝ ∞ b)
      (_ : ∀ t y, b (τ t, y) = euclideanParabolicLowVelocity a (e t)
        (periodicLowFrequencyVelocity (a ^ θ) (fun x => u (x, clock t))) (center t) y)
      (z : X → Packet) (_ : MemLp z ⊤ μ),
      let Q (t : X) := transportedCutoffTaylorDriftCommutator σ hσ (A t) (hdet t) (G t) m ψ hψ
        χ hχ hc b hb (τ t) (z t)
      MemLp Q (4 / 3) μ ∧ eLpNorm Q (4 / 3) μ ≤ ENNReal.ofReal (C * a ^ (-(1 / 5 : ℝ))) * eLpNorm z ⊤ μ := by
  obtain ⟨D, hD, hess⟩ := hu.exists_euclideanParabolicLowVelocity_hessian_decay (L := Le) hν hIe
  obtain ⟨C₀, hC₀, hres⟩ := exists_memLp_eLpNorm_cutoffTaylorDriftResidual_le_of_local_hessian
    (μ := μ) hσ ψ hψ L I P χ hχ hc hK hR hχ₁ hχ' hsupp
  let H : X → ℝ := fun _ => D
  have hHlp : MemLp H 2 μ := memLp_const D
  let Hnorm := (eLpNorm H 2 μ).toReal
  refine ⟨C₀ * Hnorm, mul_nonneg hC₀ ENNReal.toReal_nonneg, ?_⟩
  intro Y _ _ τ hτ A hdet hA hInv G hG hGi hAb hAinv hGb m a ha θ hθ clock hclock e he hei x b hb hb_eq z hz Q
  let η := a ^ (-(1 / 5 : ℝ))
  have hη : 0 ≤ η := Real.rpow_nonneg (zero_le_one.trans ha) _
  have hlocal (t : X) (y : V) :
      ‖fderiv ℝ (fderiv ℝ (fun y' => b (τ t, y'))) y‖ ≤ η * H t := by
    let low := euclideanParabolicLowVelocity a (e t)
      (periodicLowFrequencyVelocity (a ^ θ) (fun w => u (w, clock t))) (x t)
    rw [show (fun y' => b (τ t, y')) = low from funext (hb_eq t)]
    exact (hess (clock t) (hclock t) a ha θ hθ (e t) (he t) (hei t) (x t) y).trans_eq (mul_comm D η)
  obtain ⟨hQ, hnorm⟩ := hres hτ hdet hA hInv hG hGi hAb hAinv hGb m b hb η hη H (fun _ => hD) hHlp
    (fun t y _ => hlocal t y) z hz
  refine ⟨hQ, hnorm.trans_eq ?_⟩
  change ENNReal.ofReal (C₀ * η) * eLpNorm H 2 μ * eLpNorm z ⊤ μ =
    ENNReal.ofReal (C₀ * Hnorm * η) * eLpNorm z ⊤ μ
  rw [show C₀ * Hnorm * η = (C₀ * η) * Hnorm by ring,
    ENNReal.ofReal_mul (mul_nonneg hC₀ hη), ENNReal.ofReal_toReal hHlp.eLpNorm_lt_top.ne]

set_option maxHeartbeats 550000 in
set_option maxRecDepth 2400 in
/-- On a regular strip the periodic Fourier coefficients, center and
    affine chart define the cutoff commutator with continuous time data.
    The same decay constant works across the low bands and mask indices. -/
theorem SolvesOn.exists_memLp_eLpNorm_periodicLowCutoffTaylorDriftResidual_le_of_continuous_data
    {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν)
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {μ : Measure X} [IsFiniteMeasure μ] {σ : ℝ} (hσ : 1 ≤ σ)
    (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    (L I P Le Ie : ℝ) (hIe : 0 ≤ Ie)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    {K R : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hχ₁ : ∀ x, |χ x| ≤ 1) (hχ' : ∀ x, ‖fderiv ℝ χ x‖ ≤ K)
    (hsupp : tsupport χ ⊆ Metric.closedBall 0 R) :
    ∃ C ≥ (0 : ℝ), ∀ {A : X → V ≃L[ℝ] V}
      (hdet : ∀ t, LinearMap.det (A t).toLinearEquiv.toLinearMap = 1)
      (_ : Continuous (fun t => (A t).toContinuousLinearMap))
      (_ : Continuous (fun t => (A t).symm.toContinuousLinearMap))
      {G : X → C³ ≃L[ℂ] C³}
      (_ : Continuous (fun t => (G t).toContinuousLinearMap))
      (_ : Continuous (fun t => (G t).symm.toContinuousLinearMap))
      (_ : ∀ t, ‖(A t).toContinuousLinearMap‖ ≤ L)
      (_ : ∀ t, ‖(A t).symm.toContinuousLinearMap‖ ≤ I)
      (_ : ∀ t, ‖(G t).symm.toContinuousLinearMap‖ * ‖(G t).toContinuousLinearMap‖ ≤ P)
      (m : ℕ) (a : ℝ) (_ : 1 ≤ a) (θ : ℝ) (_ : θ ∈ Icc (0 : ℝ) (4 / 5))
      (s : ℝ) (_ : s < T) (clock : X → ℝ) (_ : Continuous clock) (_ : ∀ t, clock t ∈ Icc 0 s)
      (e : X → Space ≃L[ℝ] Space)
      (_ : Continuous (fun t => (e t).toContinuousLinearMap))
      (_ : Continuous (fun t => (e t).symm.toContinuousLinearMap))
      (_ : ∀ t, ‖(e t).toContinuousLinearMap‖ ≤ Le)
      (_ : ∀ t, ‖(e t).symm.toContinuousLinearMap‖ ≤ Ie)
      (center : X → Space) (_ : Continuous center)
      (z : X → Packet) (_ : MemLp z ⊤ μ),
      let S := annularCutoffModes (a ^ θ)
      let τ (t : X) := periodicLowParameters S a (e t) (center t) (velocityFourierCoeff (fun x => u (x, clock t)))
      let Q (t : X) := transportedCutoffTaylorDriftCommutator σ hσ (A t) (hdet t) (G t) m ψ hψ χ hχ hc
        (periodicLowVelocityFromParameters S) (smooth_periodicLowVelocityFromParameters S) (τ t) (z t)
      MemLp Q (4 / 3) μ ∧ eLpNorm Q (4 / 3) μ ≤ ENNReal.ofReal (C * a ^ (-(1 / 5 : ℝ))) * eLpNorm z ⊤ μ := by
  obtain ⟨C, hC, hres⟩ := hu.exists_memLp_eLpNorm_periodicLowCutoffTaylorDriftResidual_le
    (μ := μ) hν hσ ψ hψ L I P Le Ie hIe χ hχ hc hK hR hχ₁ hχ' hsupp
  refine ⟨C, hC, ?_⟩
  intro A hdet hA hInv G hG hGi hAb hAinv hGb m a ha θ hθ s hs clock hclock hclock_mem
    e he heInv he_norm hei_norm x hx z hz S τ Q
  have hτ : Continuous τ := by
    apply continuous_periodicLowParameters S a he heInv hx
    intro k _
    exact (hu.continuousOn_velocityFourierCoeff hs k).comp_continuous hclock hclock_mem
  exact hres hτ hdet hA hInv hG hGi hAb hAinv hGb m a ha θ hθ clock
    (fun t => ⟨(hclock_mem t).1, (hclock_mem t).2.trans_lt hs⟩) e he_norm hei_norm x
    (periodicLowVelocityFromParameters S) (smooth_periodicLowVelocityFromParameters S)
    (fun t y => periodicLowVelocityFromParameters_eq a (a ^ θ) (e t) (x t) (fun w => u (w, clock t)) y) z hz

set_option maxHeartbeats 900000 in
set_option maxRecDepth 2600 in
/-- At diverging parabolic scales the periodic cutoff Taylor residual
    vanishes against uniformly bounded weak tests and against the
    localized metric energy tests obtained from upper Sobolev control. -/
theorem SolvesOn.tendsto_periodicLowCutoffTaylorDriftResidualWork_zero
    {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν)
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {μ : Measure X} [IsFiniteMeasure μ] {σ : ℝ} (hσ : 1 ≤ σ)
    (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    {L I P Le Ie : ℝ} (hIe : 0 ≤ Ie)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    {K R : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hχ₁ : ∀ x, |χ x| ≤ 1) (hχ' : ∀ x, ‖fderiv ℝ χ x‖ ≤ K)
    (hsupp : tsupport χ ⊆ Metric.closedBall 0 R)
    {A : ℕ → X → V ≃L[ℝ] V} (hdet : ∀ n t, LinearMap.det (A n t).toLinearEquiv.toLinearMap = 1)
    (hA : ∀ n, Continuous (fun t => (A n t).toContinuousLinearMap))
    (hAinv : ∀ n, Continuous (fun t => (A n t).symm.toContinuousLinearMap))
    {G : ℕ → X → C³ ≃L[ℂ] C³}
    (hG : ∀ n, Continuous (fun t => (G n t).toContinuousLinearMap))
    (hGinv : ∀ n, Continuous (fun t => (G n t).symm.toContinuousLinearMap))
    (hAb : ∀ n t, ‖(A n t).toContinuousLinearMap‖ ≤ L)
    (hAinvb : ∀ n t, ‖(A n t).symm.toContinuousLinearMap‖ ≤ I)
    (hGb : ∀ n t, ‖(G n t).symm.toContinuousLinearMap‖ * ‖(G n t).toContinuousLinearMap‖ ≤ P)
    (m : ℕ → ℕ) {a : ℕ → ℝ} (ha : ∀ n, 1 ≤ a n) (ha_tendsto : Tendsto a atTop atTop)
    {θ : ℕ → ℝ} (hθ : ∀ n, θ n ∈ Icc (0 : ℝ) (4 / 5))
    {s : ℕ → ℝ} (hs : ∀ n, s n < T)
    {clock : ℕ → X → ℝ} (hclock : ∀ n, Continuous (clock n)) (hclock_mem : ∀ n t, clock n t ∈ Icc 0 (s n))
    {e : ℕ → X → Space ≃L[ℝ] Space}
    (he : ∀ n, Continuous (fun t => (e n t).toContinuousLinearMap))
    (heInv : ∀ n, Continuous (fun t => (e n t).symm.toContinuousLinearMap))
    (heb : ∀ n t, ‖(e n t).toContinuousLinearMap‖ ≤ Le)
    (heInvb : ∀ n t, ‖(e n t).symm.toContinuousLinearMap‖ ≤ Ie)
    {center : ℕ → X → Space} (hcenter : ∀ n, Continuous (center n))
    {z : ℕ → X → Packet} (hz : ∀ n, MemLp (z n) ⊤ μ)
    {E : ℝ≥0} (hzBound : ∀ n, ∀ᵐ t ∂μ, ‖z n t‖ ≤ (E : ℝ)) :
    let d (n : ℕ) (t : X) := periodicLowCutoffTaylorDriftCommutator σ hσ
      (A n t) (hdet n t) (G n t) (m n) ψ hψ χ hχ hc (a n) (a n ^ θ n) (e n t) (center n t)
      (fun y => u (y, clock n t)) (z n t)
    (∀ n, MemLp (d n) (4 / 3) μ) ∧
      Tendsto (fun n => (eLpNorm (d n) (4 / 3) μ).toReal) atTop (𝓝 0) ∧
      (∀ {f g : ℕ → X → 𝓢(V, C³)} {v : ℕ → X → Packet} {C : ℝ},
        (∀ n, ∀ᵐ t ∂μ, z n t = (f n t).toLp 2 volume) →
        (∀ n, ∀ᵐ t ∂μ, RepresentsFourierSobolev σ ((g n t).toLp 2 volume) (v n t)) →
        (∀ n, MemLp (v n) 4 μ) →
        (∀ᶠ n in atTop, (eLpNorm (v n) 4 μ).toReal ≤ C) →
        Tendsto (fun n => ∫ t, periodicLowCutoffTaylorDriftWork (A n t) (hdet n t)
          (G n t) (m n) ψ hψ χ hχ hc (a n) (a n ^ θ n) (e n t) (center n t)
          (fun y => u (y, clock n t)) (f n t) (g n t) ∂μ) atTop (𝓝 0)) ∧
      (∀ (χE : 𝓢(V, ℂ)) {Rₑ : ℝ} (hRₑ : 1 ≤ Rₑ)
        {k H B : ℝ} (_ : 2 * σ ≤ k) (_ : 0 ≤ H)
        {v : ℕ → X → Packet} {gInv : ℕ → X → C³ →L[ℂ] C³}
        (_ : ∀ n, AEStronglyMeasurable (gInv n) μ)
        (_ : ∀ n, ∀ᵐ t ∂μ, ‖gInv n t‖ ≤ H)
        (_ : ∀ n, MemLp (v n) 2 μ)
        (_ : ∀ n, ∀ᵐ t ∂μ, RepresentsFourierSobolev k (z n t) (v n t))
        (_ : ∀ᶠ n in atTop, (eLpNorm (v n) 2 μ).toReal ≤ B),
        ∃ test : ℕ → X → Packet,
          (∀ n, ∀ᵐ t ∂μ, RepresentsFourierSobolev σ
            (affineLocalizedEnergyVelocity χE Rₑ (zero_lt_one.trans_le hRₑ).ne' (gInv n t) (z n t))
            (test n t)) ∧
          Tendsto (fun n => ∫ t, (⟪d n t, test n t⟫_ℂ).re ∂μ) atTop (𝓝 0)) := by
  intro d
  obtain ⟨C, hC, hres⟩ := hu.exists_memLp_eLpNorm_periodicLowCutoffTaylorDriftResidual_le_of_continuous_data
    (μ := μ) hν hσ ψ hψ L I P Le Ie hIe χ hχ hc hK hR hχ₁ hχ' hsupp
  have hD (n : ℕ) : MemLp (d n) (4 / 3) μ ∧
      eLpNorm (d n) (4 / 3) μ ≤ ENNReal.ofReal (C * a n ^ (-(1 / 5 : ℝ))) * eLpNorm (z n) ⊤ μ := by
    simpa only [d, periodicLowCutoffTaylorDriftCommutator] using
      hres (hdet n) (hA n) (hAinv n) (hG n) (hGinv n) (hAb n) (hAinvb n) (hGb n)
        (m n) (a n) (ha n) (θ n) (hθ n) (s n) (hs n) (clock n) (hclock n) (hclock_mem n)
        (e n) (he n) (heInv n) (heb n) (heInvb n) (center n) (hcenter n) (z n) (hz n)
  have hd (n : ℕ) : MemLp (d n) (4 / 3) μ := (hD n).1
  have hztop (n : ℕ) : eLpNorm (z n) ⊤ μ ≤ (E : ℝ≥0∞) := by
    rw [eLpNorm_exponent_top]
    exact eLpNormEssSup_le_of_ae_nnnorm_bound ((hzBound n).mono fun _ ht => NNReal.coe_le_coe.mp ht)
  have hp : Tendsto (fun n => a n ^ (-(1 / 5 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 5 by norm_num)).comp ha_tendsto
  have hmajor : Tendsto (fun n => (C * a n ^ (-(1 / 5 : ℝ))) * (E : ℝ≥0∞).toReal) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (hp.const_mul C).mul_const (E : ℝ≥0∞).toReal
  have hNorm : Tendsto (fun n => (eLpNorm (d n) (4 / 3) μ).toReal) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
      (Eventually.of_forall fun n => ?_) hmajor
    have hcoef : 0 ≤ C * a n ^ (-(1 / 5 : ℝ)) :=
      mul_nonneg hC (Real.rpow_nonneg (zero_le_one.trans (ha n)) _)
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top)
      ((hD n).2.trans (mul_le_mul_right (hztop n) _))
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hcoef] at h
  refine ⟨hd, hNorm, ?_, ?_⟩
  · intro f g v C₀ hf hrep hv hvBound
    refine (tendsto_integral_realSobolevResidualPairing_zero hd hNorm hv hvBound).congr (fun n => ?_)
    apply integral_congr_ae
    filter_upwards [hf n, hrep n] with t hft hgt
    dsimp only [d]
    rw [hft]
    exact periodicLowCutoffTaylorDriftCommutator_schwartz hσ (A n t) (hdet n t) (G n t) (m n)
      ψ hψ χ hχ hc (a n) (a n ^ θ n) (e n t) (center n t) (fun y => u (y, clock n t))
      (f n t) (g n t) hgt
  · intro χE Rₑ hRₑ k H B hk hH v gInv hgInv hgInvBound hv hvrep hvb
    exact @exists_localizedEnergyTest_realSobolevResidualPairing_zero C³ _ _ _
      (IsScalarTower.restrictScalars ℝ ℂ C³) X _ μ χE Rₑ hRₑ σ k (E : ℝ) H B
      (zero_le_one.trans hσ) hk E.coe_nonneg hH z v d gInv
      hzBound hgInv hgInvBound hv hvrep hvb hd hNorm

set_option maxHeartbeats 700000 in
set_option maxRecDepth 2400 in
/-- The periodic Taylor commutator in negative order represents the physical
    commutator on a localized velocity with positive Sobolev regularity. -/
theorem represents_periodicLowCutoffTaylorPhysicalDriftCommutator {σ : ℝ} (hσ : 1 ≤ σ)
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    (G : C³ ≃L[ℂ] C³) (m : ℕ) (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (a M : ℝ) (e : Space ≃L[ℝ] Space) (x : Space) (w : Space → Space)
    {v z : Packet} (hz : RepresentsFourierSobolev σ v z) :
    RepresentsFourierSobolev (-σ)
      (transportedAffinePhysicalDriftCommutator σ hσ A hdet G m ψ hψ
        (periodicLowCutoffTaylorCoefficients χ hχ hc a M e x w) z)
      (periodicLowCutoffTaylorDriftCommutator σ hσ A hdet G m ψ hψ χ hχ hc a M e x w v) := by
  unfold periodicLowCutoffTaylorDriftCommutator transportedCutoffTaylorDriftCommutator
  exact represents_transportedAffinePhysicalDriftCommutator hσ A hdet G m ψ hψ _ _ _ _ _ hz

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 2900 in
/-- The cutoff Taylor commutator acts on the localized annular field.
    Its physical work against the squared cutoff times the metric inverse
    of the projected velocity vanishes at diverging parabolic scales. -/
theorem SolvesOn.tendsto_periodicLowCutoffTaylorDrift_projectedEnergyWork_zero
    {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν)
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {μ : Measure X} [IsFiniteMeasure μ] {σ : ℝ} (hσ : 1 ≤ σ)
    (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    {L I P Le Ie : ℝ} (hIe : 0 ≤ Ie)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    {K R : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hχ₁ : ∀ x, |χ x| ≤ 1) (hχ' : ∀ x, ‖fderiv ℝ χ x‖ ≤ K)
    (hsupp : tsupport χ ⊆ Metric.closedBall 0 R)
    {A : ℕ → X → V ≃L[ℝ] V} (hdet : ∀ n t, LinearMap.det (A n t).toLinearEquiv.toLinearMap = 1)
    (hA : ∀ n, Continuous (fun t => (A n t).toContinuousLinearMap))
    (hAi : ∀ n, Continuous (fun t => (A n t).symm.toContinuousLinearMap))
    {G : ℕ → X → C³ ≃L[ℂ] C³}
    (hG : ∀ n, Continuous (fun t => (G n t).toContinuousLinearMap))
    (hGi : ∀ n, Continuous (fun t => (G n t).symm.toContinuousLinearMap))
    (hAb : ∀ n t, ‖(A n t).toContinuousLinearMap‖ ≤ L)
    (hAib : ∀ n t, ‖(A n t).symm.toContinuousLinearMap‖ ≤ I)
    (hGb : ∀ n t, ‖(G n t).symm.toContinuousLinearMap‖ * ‖(G n t).toContinuousLinearMap‖ ≤ P)
    (m : ℕ → ℕ) {a : ℕ → ℝ} (ha : ∀ n, 1 ≤ a n) (ha_tendsto : Tendsto a atTop atTop)
    {θ : ℕ → ℝ} (hθ : ∀ n, θ n ∈ Icc (0 : ℝ) (4 / 5))
    {s : ℕ → ℝ} (hs : ∀ n, s n < T)
    {clock : ℕ → X → ℝ} (hclock : ∀ n, Continuous (clock n)) (hclock_mem : ∀ n t, clock n t ∈ Icc 0 (s n))
    {e : ℕ → X → Space ≃L[ℝ] Space}
    (he : ∀ n, Continuous (fun t => (e n t).toContinuousLinearMap))
    (hei : ∀ n, Continuous (fun t => (e n t).symm.toContinuousLinearMap))
    (heb : ∀ n t, ‖(e n t).toContinuousLinearMap‖ ≤ Le)
    (heib : ∀ n t, ‖(e n t).symm.toContinuousLinearMap‖ ≤ Ie)
    {center : ℕ → X → Space} (hcenter : ∀ n, Continuous (center n))
    {B : Set V} (hB : IsCompact B) (χV : 𝓢(V, ℂ)) {Rᵥ : ℕ → ℝ} (hRᵥ : ∀ n, 1 ≤ Rᵥ n)
    {w : ℕ → X → Packet} {M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ n, AEStronglyMeasurable (w n) μ) (hwBound : ∀ n, ∀ᵐ t ∂μ, ‖w n t‖ ≤ M)
    (hband : ∀ n, ∀ᵐ t ∂μ, ∀ᵐ ξ ∂(volume : Measure V), ξ ∉ B → (𝓕 (w n t)) ξ = 0)
    (χE : 𝓢(V, ℂ)) {Rₑ : ℝ} (hRₑ : 1 ≤ Rₑ) {D : ℝ} (hD : 0 ≤ D)
    {gInv : ℕ → X → C³ →L[ℂ] C³}
    (hgInv : ∀ n, AEStronglyMeasurable (gInv n) μ) (hgInvBound : ∀ n, ∀ᵐ t ∂μ, ‖gInv n t‖ ≤ D) :
    let v (n : ℕ) (t : X) := schwartzCutoffL2
      (dilatedSpatialCutoff χV (Rᵥ n) (zero_lt_one.trans_le (hRᵥ n)).ne') (w n t)
    let W (n : ℕ) (t : X) := transportedAffineProjectedShortTimeAntiWick
      (A n t) (hdet n t) (G n t) (m n) ψ hψ (v n t)
    let d (n : ℕ) (t : X) := periodicLowCutoffTaylorDriftCommutator σ hσ
      (A n t) (hdet n t) (G n t) (m n) ψ hψ χ hχ hc (a n) (a n ^ θ n) (e n t) (center n t)
      (fun y => u (y, clock n t)) (v n t)
    (∀ n, MemLp (d n) (4 / 3) μ) ∧
      Tendsto (fun n => (eLpNorm (d n) (4 / 3) μ).toReal) atTop (𝓝 0) ∧
      ∃ z : ℕ → X → Packet, (∀ n, MemLp (z n) 2 μ) ∧
        (∀ n, ∀ᵐ t ∂μ, RepresentsFourierSobolev σ (v n t) (z n t)) ∧
        Tendsto (fun n => ∫ t, (⟪transportedAffinePhysicalDriftCommutator σ hσ
          (A n t) (hdet n t) (G n t) (m n) ψ hψ
          (periodicLowCutoffTaylorCoefficients χ hχ hc (a n) (a n ^ θ n) (e n t) (center n t)
            (fun y => u (y, clock n t))) (z n t),
          affineLocalizedEnergyVelocity χE Rₑ (zero_lt_one.trans_le hRₑ).ne' (gInv n t) (W n t)⟫_ℂ).re ∂μ)
          atTop (𝓝 0) := by
  intro v W d
  let hTower : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
  let hs₀ := zero_le_one.trans hσ
  let Cχ := SchwartzMap.seminorm ℂ 0 0 χV
  have hCχ : 0 ≤ Cχ := apply_nonneg _ _
  let E : ℝ≥0 := ⟨Cχ * M, mul_nonneg hCχ hM⟩
  have hvBound (n : ℕ) : ∀ᵐ t ∂μ, ‖v n t‖ ≤ (E : ℝ) :=
    (hwBound n).mono fun t ht =>
      (norm_dilatedSpatialCutoffL2_le χV (Rᵥ n) (zero_lt_one.trans_le (hRᵥ n)).ne' _).trans
        (mul_le_mul_of_nonneg_left ht hCχ)
  have hv (n : ℕ) : MemLp (v n) ⊤ μ := by
    let C := schwartzCutoffL2CLM (F := C³)
      (dilatedSpatialCutoff χV (Rᵥ n) (zero_lt_one.trans_le (hRᵥ n)).ne')
    exact MemLp.of_bound (C.continuous.comp_aestronglyMeasurable (hw n)) E (hvBound n)
  have hres := hu.tendsto_periodicLowCutoffTaylorDriftResidualWork_zero
    (μ := μ) hν hσ ψ hψ hIe χ hχ hc hK hR hχ₁ hχ' hsupp
    hdet hA hAi hG hGi hAb hAib hGb m ha ha_tendsto hθ hs hclock hclock_mem
    he hei heb heib hcenter hv (E := E) hvBound
  have hd : ∀ n, MemLp (d n) (4 / 3) μ := hres.1
  have hlim : Tendsto (fun n => (eLpNorm (d n) (4 / 3) μ).toReal) atTop (𝓝 0) := hres.2.1
  have hwLp (n : ℕ) : MemLp (w n) 2 μ := MemLp.of_bound (hw n) M (hwBound n)
  obtain ⟨_, _, z, hz, hzrep⟩ := @exists_memLp_spatiallyLocalizedBand_fourierSobolevCoordinate
    C³ _ _ _ hTower B hB χV σ hs₀ X _ μ 2 Rᵥ hRᵥ w hwLp hband
  obtain ⟨test, htest, hwork⟩ := exists_localizedEnergyTest_of_projectedAnnularBand_residual_zero
    hB χV hRᵥ χE hRₑ hs₀ hdet hA hAi hG hGi hAb hAib hGb m ψ hψ
    hM hD hw hwBound hband hgInv hgInvBound hd hlim
  refine ⟨hd, hlim, z, fun n => (hz n).1, hzrep, hwork.congr fun n => integral_congr_ae ?_⟩
  filter_upwards [htest n, hzrep n] with t ht htV
  have hRphys := represents_periodicLowCutoffTaylorPhysicalDriftCommutator hσ
    (A n t) (hdet n t) (G n t) (m n) ψ hψ χ hχ hc (a n) (a n ^ θ n) (e n t) (center n t)
    (fun y => u (y, clock n t)) htV
  exact congrArg Complex.re
    (@inner_eq_of_opposite_fourierSobolevCoordinates C³ _ _ _ hTower _ _ _ _ _ ht hRphys)

end NavierStokes
