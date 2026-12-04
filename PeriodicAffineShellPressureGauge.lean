import AffineSchwartzPressureGradient
import RealFieldComplexPacketPairing
import PeriodicPressureFourier
import ParabolicAffineMomentum

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ
private noncomputable abbrev cutoffGradient (χ : V → ℝ) (y : V) : Space :=
  fun i => fderiv ℝ (χ ∘ chart.symm) (chart y) (basis i)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
/-- The real compact potential yields a Schwartz gradient of its exact
    physical chart representative. -/
theorem exists_affineCutoffGradient_schwartz
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ φ : 𝓢(V, ℂ), ∀ y : V,
      schwartzPressureGradient φ y =
        complexAffineVelocity (fun i => fderiv ℝ (χ ∘ chart.symm) (chart y) (basis i)) := by
  let f (y : V) : ℂ := χ y
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp hχ
  have hfc : HasCompactSupport f := hc.comp_left Complex.ofReal_zero
  let φ := hfc.toSchwartzMap hf
  let g := schwartzPressureGradient φ
  have hg (y : V) : g y = complexAffineVelocity (cutoffGradient χ y) := by
    apply PiLp.ext
    intro i
    rw [show g y i = _ from schwartzPressureGradient_apply φ y i, SchwartzMap.lineDerivOp_apply_eq_fderiv]
    change fderiv ℝ f y (EuclideanSpace.basisFun (Fin 3) ℝ i) = _
    have hχS : ContDiff ℝ ∞ (χ ∘ chart.symm) := hχ.comp chart.symm.contDiff
    have hfun : f = fun x : V => ((χ ∘ chart.symm) (chart x) : ℂ) := by
      funext x
      simp [f, Function.comp_apply]
    rw [hfun]
    have hd : HasFDerivAt (fun x : V => ((χ ∘ chart.symm) (chart x) : ℂ))
        (Complex.ofRealCLM.comp ((fderiv ℝ (χ ∘ chart.symm) (chart y)).comp chart.toContinuousLinearMap)) y :=
      Complex.ofRealCLM.hasFDerivAt.comp y
        (((hχS.differentiable (by simp) (chart y)).hasFDerivAt).comp y chart.hasFDerivAt)
    rw [hd.fderiv]
    have hb : chart (EuclideanSpace.basisFun (Fin 3) ℝ i) = basis i := by
      rw [EuclideanSpace.basisFun_apply]
      rfl
    change (fderiv ℝ (χ ∘ chart.symm) (chart y) (chart (EuclideanSpace.basisFun (Fin 3) ℝ i)) : ℂ) = _
    rw [hb]
    rfl
  exact ⟨φ, hg⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
/-- A spatial pressure constant drops out of the pressure-shell test in the
    range of a Leray adjoint. -/
theorem integrable_and_integral_affineCutoffGradient_lerayAdjoint_zero
    (D : C³ ≃L[ℂ] C³) (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (z : Packet) (Ψ : V → C³) (hΨ : Ψ =ᵐ[vol] ((affinePhysicalLeray D).adjoint z : V → C³)) :
    Integrable (fun y => dotVelocity (complexPacketRealVelocity (Ψ y)) (cutoffGradient χ y)) ∧
      (∫ y, dotVelocity (complexPacketRealVelocity (Ψ y)) (cutoffGradient χ y)) = 0 := by
  obtain ⟨φ, hg⟩ := exists_affineCutoffGradient_schwartz χ hχ hc
  let g := schwartzPressureGradient φ
  have hgAE : ∀ᵐ y ∂vol, (g.toLp 2 vol) y = complexAffineVelocity (cutoffGradient χ y) :=
    (g.coeFn_toLp 2 vol).trans (Eventually.of_forall hg)
  obtain ⟨hInt, hpair⟩ := realField_complexPacket_pairing (g.toLp 2 vol)
    ((affinePhysicalLeray D).adjoint z) (cutoffGradient χ) Ψ hgAE hΨ.symm
  refine ⟨hInt, ?_⟩
  rw [hpair, ContinuousLinearMap.adjoint_inner_right]
  change ⟪affinePhysicalLeray D ((schwartzPressureGradient φ).toLp 2 vol), z⟫_ℝ = 0
  rw [affinePhysicalLeray_schwartzPressureGradient D φ, inner_zero_left]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
/-- The pressure-shell work of a regular periodic solution against a Leray
    adjoint equals the work of the canonical quadratic Fourier pressure. -/
theorem SolvesOn.affineCutoffShellPressure_work_eq_fourierPressure
    {T ν origin t : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (scale : ℝˣ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space) (ht : physicalTime scale origin t ∈ Ico 0 T)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (D : C³ ≃L[ℂ] C³) (z : Packet) (Ψ : V → C³) (hΨc : Continuous Ψ)
    (hΨ : Ψ =ᵐ[vol] ((affinePhysicalLeray D).adjoint z : V → C³)) :
    let clock := physicalTime scale origin
    let B := parabolicFrame (fun _ => scale) F
    let σ := (scale : ℝ)⁻¹ ^ 2
    let W := fun x : Space => u (x, clock t)
    let P := affinePressure clock center B p
    (∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ y))
      ((σ * P (chart y, t)) • cutoffGradient χ y)) =
      ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ y))
        ((σ * (pressureFourierSeries (velocityFourierCoeff W) (B t (chart y) + center t)).re) • cutoffGradient χ y) := by
  intro clock B σ W P
  obtain ⟨c, hcP⟩ := hu.pressure_slice_eq_fourierPressure_add_const hν ht
  let q (y : V) := (pressureFourierSeries (velocityFourierCoeff W) (B t (chart y) + center t)).re
  have hP (y : V) : P (chart y, t) = q y + c := hcP _
  have hPc : Continuous (fun y : V => P (chart y, t)) := by
    change Continuous (fun y : V => p (B t (chart y) + center t, clock t))
    exact (smooth_space_slice hu.pressureSmooth ht).continuous.comp
      (((B t).continuous.comp chart.continuous).add continuous_const)
  have hq : Continuous q := by
    have hqEq : q = fun y => P (chart y, t) - c := funext fun y => by rw [hP, add_sub_cancel_right]
    rw [hqEq]
    exact hPc.sub continuous_const
  let g (y : V) := dotVelocity (complexPacketRealVelocity (Ψ y)) (cutoffGradient χ y)
  obtain ⟨hg, hgzero⟩ := integrable_and_integral_affineCutoffGradient_lerayAdjoint_zero D χ hχ hc z Ψ hΨ
  let Q (y : V) := dotVelocity (complexPacketRealVelocity (Ψ y)) ((σ * q y) • cutoffGradient χ y)
  have hdot_smul (v w : Space) (k : ℝ) : dotVelocity v (k • w) = k * dotVelocity v w := by
    simp [dotVelocity, ← Finset.mul_sum, mul_left_comm]
  have hpoint (y : V) : dotVelocity (complexPacketRealVelocity (Ψ y))
      ((σ * P (chart y, t)) • cutoffGradient χ y) = Q y + (σ * c) * g y := by
    rw [hP, hdot_smul]
    dsimp only [Q, g]
    rw [hdot_smul]
    ring
  have hQ : Integrable Q := by
    have hcG : Continuous (cutoffGradient χ) := continuous_pi fun i =>
      (((hχ.comp chart.symm.contDiff).continuous_fderiv (by simp)).comp chart.continuous).clm_apply
        continuous_const
    have hQcont : Continuous Q := by
      have hvel : Continuous complexPacketRealVelocity := continuous_pi fun i =>
        Complex.continuous_re.comp (EuclideanSpace.proj i).continuous
      have hgrad : Continuous (fun y => (σ * q y) • cutoffGradient χ y) := (hq.const_mul σ).smul hcG
      apply continuous_finset_sum
      intro i _
      exact ((continuous_apply i).comp (hvel.comp hΨc)).mul ((continuous_apply i).comp hgrad)
    apply hQcont.integrable_of_hasCompactSupport
    apply hc.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport _)
    intro y hy
    by_contra hy'
    have hnear : χ =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hy'] with y' hnin
      exact image_eq_zero_of_notMem_tsupport hnin
    have hchart : Tendsto chart.symm (𝓝 (chart y)) (𝓝 y) := by
      simpa only [chart.symm_apply_apply] using chart.symm.continuous.tendsto (chart y)
    have hnear' : (χ ∘ chart.symm) =ᶠ[𝓝 (chart y)] fun _ => 0 := by
      change ∀ᶠ x in 𝓝 (chart y), χ (chart.symm x) = 0
      exact hchart.eventually hnear
    have hder : fderiv ℝ (χ ∘ chart.symm) (chart y) = 0 := by
      rw [hnear'.fderiv_eq (𝕜 := ℝ), (hasFDerivAt_const (x := chart y) (c := (0 : ℝ))).fderiv]
    exact hy (by simp [Q, cutoffGradient, hder, dotVelocity])
  simp_rw [hpoint]
  rw [integral_add hQ (hg.const_mul (σ * c)), integral_const_mul, hgzero, mul_zero, add_zero]

end NavierStokes
