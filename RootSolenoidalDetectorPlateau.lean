import PeriodicCollarParentRealFourierRead
import AffineSchwartzPressureGradient

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
local notation "vol" => (volume : Measure V)
local notation "∂ₛ" => LineDeriv.lineDerivOp
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ

private theorem fourier_scalar_directionalDerivative (φ : 𝓢(V, ℂ)) (i : Fin 3) (ξ : V) :
    (𝓕 (∂ₛ (e i) φ) : 𝓢(V, ℂ)) ξ =
      (2 * Real.pi * Complex.I) * (ξ i : ℂ) * (𝓕 φ : 𝓢(V, ℂ)) ξ := by
  have ht : Function.HasTemperateGrowth (fun ξ : V => ⟪ξ, e i⟫_ℝ) := by
    let A : V →L[ℝ] ℝ := innerSL ℝ (e i)
    rw [show (fun ξ : V => ⟪ξ, e i⟫_ℝ) = (A : V → ℝ) from
      funext fun ξ => (real_inner_comm ξ (e i)).symm]
    exact A.hasTemperateGrowth
  rw [SchwartzMap.fourier_lineDerivOp_eq]
  change (2 * Real.pi * Complex.I) •
    SchwartzMap.smulLeftCLM ℂ (fun x => ⟪x, e i⟫_ℝ) (𝓕 φ) ξ = _
  rw [SchwartzMap.smulLeftCLM_apply ht]
  have hi : ⟪ξ, e i⟫_ℝ = ξ.ofLp i :=
    (real_inner_comm _ _).trans (((e).repr_apply_apply ξ i).symm.trans
      (EuclideanSpace.basisFun_repr (Fin 3) ℝ ξ i))
  change (2 * Real.pi * Complex.I) • (⟪ξ, e i⟫_ℝ • (𝓕 φ) ξ) = _
  rw [hi]
  simp only [Complex.real_smul, smul_eq_mul]
  ring

set_option maxHeartbeats 4400000 in
/-- A compactly supported real detector can equal a prescribed coordinate
    vector on a whole ball while remaining transverse in Fourier space.
    A two-coordinate skew derivative of one scalar potential gives it. -/
theorem exists_realSchwartz_transverse_detector_plateau {r : ℝ} (hr : 0 < r) (i : Fin 3) :
    ∃ Φ : 𝓢(V, C³),
      (∀ y, Φ y = complexAffineVelocity (complexPacketRealVelocity (Φ y))) ∧
      (∀ y ∈ Metric.closedBall (0 : V) r, Φ y = complexAffineVelocity (basis i)) ∧
      ∀ ξ : V, (∑ k : Fin 3, (ξ k : ℂ) * (𝓕 Φ : 𝓢(V, C³)) ξ k) = 0 := by
  classical
  obtain ⟨j, hji⟩ : ∃ j : Fin 3, j ≠ i := exists_ne i
  let b : ContDiffBump (0 : V) := ⟨r + 1, r + 2, by linarith, by linarith⟩
  let J : V →L[ℝ] ℝ := EuclideanSpace.proj j
  let f (y : V) := b y * J y
  have hf : ContDiff ℝ ∞ f := b.contDiff.mul J.contDiff
  have hfc : HasCompactSupport f := b.hasCompactSupport.mul_right
  let φ : 𝓢(V, ℂ) := (hfc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hf)
  have hDeriv (y : V) (k : Fin 3) :
      (∂ₛ (e k) φ) y = (fderiv ℝ f y (e k) : ℂ) := by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    change fderiv ℝ (Complex.ofRealCLM ∘ f) y (e k) = _
    rw [(Complex.ofRealCLM.hasFDerivAt.comp y (hf.differentiable (by simp) y).hasFDerivAt).fderiv]
    rfl
  let F (k : Fin 3) : 𝓢(V, ℂ) :=
    if k = i then ∂ₛ (e j) φ else if k = j then -(∂ₛ (e i) φ) else 0
  let Φ := terminalComplexChartSchwartzVelocity F
  have hFi (y : V) : Φ y i = (∂ₛ (e j) φ) y := by
    rw [terminalComplexChartSchwartzVelocity_apply]
    simp [F]
  have hFj (y : V) : Φ y j = -(∂ₛ (e i) φ) y := by
    rw [terminalComplexChartSchwartzVelocity_apply]
    simp [F, hji]
  have hFzero (y : V) {k : Fin 3} (hki : k ≠ i) (hkj : k ≠ j) : Φ y k = 0 := by
    rw [terminalComplexChartSchwartzVelocity_apply]
    simp [F, hki, hkj]
  refine ⟨Φ, ?_, ?_, ?_⟩
  · intro y
    apply PiLp.ext
    intro k
    change Φ y k = (((Φ y k).re : ℝ) : ℂ)
    rcases eq_or_ne k i with rfl | hki
    · rw [hFi, hDeriv, Complex.ofReal_re]
    rcases eq_or_ne k j with rfl | hkj
    · rw [hFj, hDeriv, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_neg]
    · simp [hFzero y hki hkj]
  · intro y hy
    have hy' : y ∈ Metric.ball (0 : V) (r + 1) :=
      Metric.closedBall_subset_ball (lt_add_one _) hy
    have heq : f =ᶠ[𝓝 y] J := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy'] with z hz
      change b z * J z = J z
      rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall hz), one_mul]
    have hd : fderiv ℝ f y = J := heq.fderiv_eq.trans J.fderiv
    have hJ (k : Fin 3) : J (e k) = if j = k then 1 else 0 := by
      change (e k) j = _
      simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply]
    apply PiLp.ext
    intro k
    change Φ y k = (basis i k : ℂ)
    rcases eq_or_ne k i with rfl | hki
    · rw [hFi, hDeriv, hd, hJ]
      simp [basis]
    rcases eq_or_ne k j with rfl | hkj
    · rw [hFj, hDeriv, hd, hJ]
      simp [basis, hji]
    · simp [hFzero y hki hkj, basis, hki]
  · intro ξ
    change (∑ k : Fin 3, (ξ k : ℂ) * (𝓕 (terminalComplexChartSchwartzVelocity F) : 𝓢(V, C³)) ξ k) = 0
    simp_rw [fourier_terminalComplexChartSchwartzVelocity_apply]
    have hSum (k : Fin 3) :
        (ξ k : ℂ) * (𝓕 (F k) : 𝓢(V, ℂ)) ξ =
          (if k = i then (ξ i : ℂ) * (𝓕 (∂ₛ (e j) φ) : 𝓢(V, ℂ)) ξ else 0) -
          (if k = j then (ξ j : ℂ) * (𝓕 (∂ₛ (e i) φ) : 𝓢(V, ℂ)) ξ else 0) := by
      rcases eq_or_ne k i with rfl | hki
      · simp [F, Ne.symm hji]
      rcases eq_or_ne k j with rfl | hkj
      · simp [F, hji]
      · simp [F, hki, hkj]
    simp_rw [hSum]
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [fourier_scalar_directionalDerivative, fourier_scalar_directionalDerivative]
    ring

#print axioms exists_realSchwartz_transverse_detector_plateau

end NavierStokes
