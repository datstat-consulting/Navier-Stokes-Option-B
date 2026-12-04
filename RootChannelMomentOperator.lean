import RootChannelGradientMoment
import CompactPhaseSchwartzLinear

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Signal" => Lp ℂ 2 vol
private noncomputable abbrev phaseVol := (vol).prod vol
local notation "PhasePacket" => Lp ℂ 2 phaseVol

set_option maxHeartbeats 1800000 in
/-- The first spatial gradient moment of banded anti-Wick synthesis is a
bounded linear readout of the phase coefficients on the fixed compact box. -/
theorem exists_rootChannelPhaseGradientMomentOperator
    (p : V → ℝ) (hp : ContDiff ℝ ∞ p) (hpc : HasCompactSupport p) (hb : ∀ ξ, |p ξ| ≤ 1)
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ x : V, ‖ψ x‖ₑ ^ (2 : ℕ)) = 1)
    {K : Set (V × V)} (hK : IsCompact K) (b : V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ M : V → PhasePacket →L[ℂ] Signal,
      (∀ d g, ‖M d g‖ ≤ C * ‖d‖ * ‖g‖) ∧
      ∀ (a : V × V → ℝ) (ha : Measurable a) (hab : ∀ z, |a z| ≤ 1),
        (∀ᵐ z ∂phaseVol, z ∉ K → a z = 0) → ∀ f : Signal,
        let g := realL2Multiplier a ha hab (shortTimeFourierIsometry ψ hψ f)
        ∃ w : 𝓢(V, ℂ), w.toLp 2 vol =
            rootFourierBand p hp.continuous.measurable hb (shortTimeAntiWick ψ hψ a ha hab f) ∧
          ∀ d, M d g = (rootChannelSpatialGradientMoment b d w).toLp 2 vol := by
  let S := tsupport p
  have hS : IsCompact S := hpc
  have hp0 (ξ : V) (hξ : ξ ∉ S) : p ξ = 0 := by
    by_contra hNot
    exact hξ (subset_closure hNot)
  let k (s : (V × V) × V) := ⟪b, s.2⟫_ℝ • ((p s.2 : ℂ) * shortTimeFourierAtomSpectrum ψ s.1 s.2)
  have hLin : ContDiff ℝ ∞ (fun s : (V × V) × V => ⟪b, s.2⟫_ℝ) :=
    (innerSL ℝ b).contDiff.comp contDiff_snd
  have hk : ContDiff ℝ ∞ k := hLin.smul <|
    (Complex.ofRealCLM.contDiff.comp (hp.comp contDiff_snd)).mul (contDiff_shortTimeFourierAtomSpectrum ψ)
  have hSupport (z : V × V) (ξ : V) (hξ : ξ ∉ S) : k (z, ξ) = 0 := by simp [k, hp0 ξ hξ]
  let R := compactPhaseSchwartzLinearMap hK hS hk hSupport
  have hR (g : PhasePacket) (ξ : V) : R g ξ = ∫ z in K, g z • k (z, ξ) ∂phaseVol := rfl
  obtain ⟨A, hA, hDerivative⟩ := exists_norm_fderiv_compactPhaseKernelIntegral_le (μ := phaseVol) hK hS hk
  let C := A * Real.sqrt (phaseVol K).toReal * Real.sqrt (vol S).toReal
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let F : Signal ≃ₗᵢ[ℂ] Signal := Lp.fourierTransformₗᵢ V ℂ
  let P := SchwartzMap.toLpCLM ℂ ℂ 2 vol
  let D (d : V) : 𝓢(V, ℂ) →L[ℂ] 𝓢(V, ℂ) := LineDeriv.lineDerivOpCLM ℂ 𝓢(V, ℂ) d
  let L (d : V) : PhasePacket →ₗ[ℂ] Signal :=
    (-F.symm.toLinearIsometry.toContinuousLinearMap).toLinearMap.comp ((P.comp (D d)).toLinearMap.comp R)
  have hNorm (d : V) (g : PhasePacket) : ‖L d g‖ ≤ (C * ‖d‖) * ‖g‖ := by
    change ‖-F.symm ((LineDeriv.lineDerivOp d (R g) : 𝓢(V, ℂ)).toLp 2 vol)‖ ≤ _
    rw [norm_neg, F.symm.norm_map]
    let U : 𝓢(V, ℂ) := LineDeriv.lineDerivOp d (R g)
    have hU (ξ : V) : U ξ = fderiv ℝ (R g : V → ℂ) ξ d :=
      SchwartzMap.lineDerivOp_apply_eq_fderiv d (R g) ξ
    let E := ∫ z in K, ‖g z‖ ∂phaseVol
    have hE : 0 ≤ E := integral_nonneg fun _ => norm_nonneg _
    let cap := A * E * ‖d‖
    have hcap : 0 ≤ cap := by dsimp [cap]; positivity
    have hPoint (ξ : V) (hξ : ξ ∈ S) : ‖U ξ‖ ≤ cap := by
      rw [hU, show (R g : V → ℂ) = fun ξ => ∫ z in K, g z • k (z, ξ) ∂phaseVol from funext (hR g)]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        (hDerivative g (integrableOn_shortTimeFourierPhaseCoefficient hK g) ξ hξ) (norm_nonneg _))
    have hZero (ξ : V) (hξ : ξ ∉ S) : U ξ = 0 := by
      have he : (R g : V → ℂ) =ᶠ[𝓝 ξ] fun _ => 0 := by
        filter_upwards [hS.isClosed.isOpen_compl.mem_nhds hξ] with η hη
        simp [hR, hSupport _ _ hη]
      rw [hU, he.fderiv_eq (𝕜 := ℝ), (hasFDerivAt_const (0 : ℂ) ξ).fderiv, ContinuousLinearMap.zero_apply]
    let v : Signal := indicatorConstLp 2 hS.isClosed.measurableSet hS.measure_lt_top.ne (cap : ℂ)
    have hv : (v : V → ℂ) =ᵐ[vol] S.indicator (fun _ => (cap : ℂ)) := indicatorConstLp_coeFn
    have hComparison : ‖U.toLp 2 vol‖ ≤ ‖v‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [U.coeFn_toLp 2 vol, hv] with ξ h₁ h₂
      rw [h₁, h₂]
      by_cases hξ : ξ ∈ S
      · rw [indicator_of_mem hξ, Complex.norm_real, Real.norm_of_nonneg hcap]
        exact hPoint ξ hξ
      · rw [indicator_of_notMem hξ, hZero ξ hξ]
    have hvNorm : ‖v‖ = cap * Real.sqrt (vol S).toReal := by
      dsimp only [v]
      rw [norm_indicatorConstLp (by norm_num) (by simp), Complex.norm_real, Real.norm_of_nonneg hcap,
        measureReal_def, Real.sqrt_eq_rpow]
      norm_num
    rw [hvNorm] at hComparison
    refine hComparison.trans ?_
    calc
      cap * Real.sqrt (vol S).toReal ≤ A * (‖g‖ * Real.sqrt (phaseVol K).toReal) * ‖d‖ * Real.sqrt (vol S).toReal :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (integral_norm_phaseCoefficient_le hK g) hA) (norm_nonneg _)) (Real.sqrt_nonneg _)
      _ = _ := by dsimp [C]; ring
  let M (d : V) := (L d).mkContinuous (C * ‖d‖) (hNorm d)
  refine ⟨C, hC, M, hNorm, fun a ha hab haK f => ?_⟩
  intro g
  obtain ⟨w, hw, hSpectrum⟩ := exists_schwartz_rootFourierBand_shortTimeAntiWick p hp hpc hb
    ψ hψ hK a ha hab haK f
  refine ⟨w, hw, fun d => ?_⟩
  have hRwg : R g = SchwartzMap.smulLeftCLM ℂ (fun ξ : V => ⟪b, ξ⟫_ℝ) (𝓕 w) := by
    apply SchwartzMap.ext
    intro ξ
    have hTemperate : Function.HasTemperateGrowth (fun ξ : V => ⟪b, ξ⟫_ℝ) := (innerSL ℝ b).hasTemperateGrowth
    rw [hR, SchwartzMap.smulLeftCLM_apply_apply hTemperate, hSpectrum ξ]
    calc
      _ = ∫ z in K, ⟪b, ξ⟫_ℝ • (g z • ((p ξ : ℂ) * shortTimeFourierAtomSpectrum ψ z ξ)) ∂phaseVol :=
        integral_congr_ae (Eventually.of_forall fun z => smul_comm _ _ _)
      _ = _ := integral_smul _ _
  apply F.injective
  change F (-F.symm ((LineDeriv.lineDerivOp d (R g) : 𝓢(V, ℂ)).toLp 2 vol)) =
    (𝓕 ((rootChannelSpatialGradientMoment b d w).toLp 2 vol) : Signal)
  rw [map_neg, F.apply_symm_apply, hRwg, SchwartzMap.toLp_fourier_eq, fourier_rootChannelSpatialGradientMoment]
  exact (P.map_neg _).symm

end NavierStokes
