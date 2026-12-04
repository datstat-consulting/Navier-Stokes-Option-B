import AffineSchwartzMetricDivergence
import PeriodicAffineHighVelocityDivergence
import PeriodicAffineHighReceiverPressure
import PeriodicRecordedAffineAnnularSolenoidalProjection
import PeriodicAffineReceiverCellVolume

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "ScalarPacket" => Lp ℂ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2100000 in
/-- The metric divergence of the actual annular cutoff state has a scalar
    L² representative equal to the cutoff derivative applied to the
    contravariant velocity. Its Fourier symbol uses the same affine Leray frame. -/
theorem exists_metricDivergence_of_periodicTerminalAnnular_cutoff
    {w : Space → Space} (hw : SmoothPeriodicSolenoidal w) (O : Finset WaveVector)
    {scale : ℝ} (hscale : 0 < scale) (center : Space) (F : Space ≃L[ℝ] Space)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (U : Packet)
    (hU : ∀ᵐ y ∂vol, U y = complexAffineVelocity (χ y • (scale⁻¹ •
      spatialTranspose F.toContinuousLinearMap (periodicTerminalAnnularVelocity O w
        (affinePosition scale center F (chart y)))))) :
    let D := affineFrameInverseTranspose F
    ∃ d : ScalarPacket,
      (∀ᵐ y ∂vol, d y = (fderiv ℝ (χ ∘ chart.symm) (chart y)
        (scale⁻¹ • F.symm (periodicTerminalAnnularVelocity O w
          (affinePosition scale center F (chart y)))) : ℂ)) ∧
      (∀ᵐ ξ ∂vol, (𝓕 d : ScalarPacket) ξ =
        (((2 * Real.pi : ℝ) : ℂ) * Complex.I) *
          ⟪D (affineFrequencyCovector ξ), D ((𝓕 U : Packet) ξ)⟫_ℂ) := by
  intro D
  let v := periodicTerminalAnnularVelocity O w
  have hv := smoothPeriodicSolenoidal_periodicTerminalAnnularVelocity hw O
  let pos := affinePosition scale center F
  let A := spatialTranspose F.toContinuousLinearMap
  let χS : Space → ℝ := χ ∘ chart.symm
  let W (x : Space) := χS x • (scale⁻¹ • A (v (pos x)))
  let Vup (x : Space) := scale⁻¹ • F.symm (v (pos x))
  let g (y : V) := complexAffineVelocityCLM (scale⁻¹ • A (v (pos (chart y))))
  have hpos : ContDiff ℝ ∞ pos := (F.contDiff.const_smul scale⁻¹).add contDiff_const
  have hχS : ContDiff ℝ ∞ χS := hχ.comp chart.symm.contDiff
  have hW : ContDiff ℝ ∞ W := hχS.smul ((A.contDiff.comp (hv.1.comp hpos)).const_smul scale⁻¹)
  have hVup : ContDiff ℝ ∞ Vup := (F.symm.contDiff.comp (hv.1.comp hpos)).const_smul scale⁻¹
  have hg : ContDiff ℝ ∞ g := complexAffineVelocityCLM.contDiff.comp
    (((A.contDiff.comp (hv.1.comp hpos)).const_smul scale⁻¹).comp chart.contDiff)
  let f : 𝓢(V, C³) := hc.smul_right.toSchwartzMap (hχ.smul hg)
  have hf (y : V) : f y = complexAffineVelocity (W (chart y)) := by
    change χ y • complexAffineVelocityCLM (scale⁻¹ • A (v (pos (chart y)))) =
      complexAffineVelocityCLM (χ (chart.symm (chart y)) • (scale⁻¹ • A (v (pos (chart y)))))
    rw [chart.symm_apply_apply]
    exact (complexAffineVelocityCLM.map_smul _ _).symm
  have hPacket : f.toLp 2 vol = U := by
    apply Lp.ext
    filter_upwards [f.coeFn_toLp 2 vol, hU] with y hfy hUy
    rw [hfy, hf, hUy]
    simp only [W, χS, Function.comp_apply, chart.symm_apply_apply, A, v, pos]
  have hUp : (fun x => affineSharp F (W x)) = fun x => χS x • Vup x := by
    funext x
    change affineSharp F (χS x • (scale⁻¹ • A (v (pos x)))) = _
    rw [map_smul, map_smul, affineSharp_spatialTranspose]
  have hvd : Differentiable ℝ v := hv.1.differentiable (by simp)
  have hvDiv (z : Space) : spatialDivergence v z = 0 := by
    refine (Finset.sum_congr rfl fun i _ => ?_).trans (hv.2.2 z)
    have h := (ContinuousLinearMap.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp z (hvd z).hasFDerivAt
    exact congrArg (fun A : Space →L[ℝ] ℝ => A (basis i)) h.fderiv
  have hDiv (x : Space) : spatialDivergence Vup x = 0 :=
    spatialDivergence_parabolicAffineVelocity (Units.mk0 scale hscale.ne') F center hvd hvDiv x
  let div := affineSchwartzMetricDivergence D f
  have hd (y : V) : div y = (fderiv ℝ χS (chart y) (Vup (chart y)) : ℂ) := by
    rw [show div y = _ from affineSchwartzMetricDivergence_apply_of_real F f
      (hW.differentiable (by simp)) hf y, hUp]
    rw [spatialDivergence_cutoff_of_solenoidal (hχS.differentiable (by simp) (chart y))
      (hVup.differentiable (by simp) (chart y)) (hDiv (chart y))]
  refine ⟨div.toLp 2 vol, (div.coeFn_toLp 2 vol).mono fun y hy => hy.trans (hd y), ?_⟩
  rw [← hPacket]
  simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat, div] using
    ae_fourier_affineSchwartzMetricDivergence_toLp D f

#print axioms exists_metricDivergence_of_periodicTerminalAnnular_cutoff

end NavierStokes
