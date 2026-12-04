import PeriodicRecordedAffineAnnularHighSource

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4500000 in
/-- Pair the signed high source of the weighted chart with a detector
    on its actual spatial cutoff. The Fourier test has the same output
    weights at the sum of the two original input frequencies. -/
theorem SolvesOn.weightedAnnularCutoffHigh_work_eq_gatedSource
    {T ν M origin t : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (O : Finset WaveVector) (v : WaveVector → ℝ)
    (hv : ∀ k, v k ∈ Icc (0 : ℝ) 1) (hO : ∀ k ∉ O, v k = 0)
    (scale : ℝˣ) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (ht : physicalTime scale origin t ∈ Ico 0 T)
    (hmean : velocityFourierCoeff (fun x => u (x, physicalTime scale origin t)) 0 = 0)
    (χ : V → ℝ) (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ)
    (Ψ : V → C³) (hΨ : ContDiff ℝ 1 Ψ) (g : PhysicalPeriodicSource)
    (hg : AffineHighDerivativeSourceBundle scale (F t) (center t)
      (fun x => χ (chart.symm x) • complexPacketRealVelocity (Ψ (chart.symm x)))
      {n | M < frequencyMagnitude n} g) :
    let B := parabolicFrame (fun _ => scale) F
    let c := velocityFourierCoeff (fun x => u (x, physicalTime scale origin t))
    let cLow := velocityFourierCoeff (periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
    let C := fullConvection c c - fullConvection cLow c
    let high (y : V) := periodicTerminalWeightedSectionRead O v C (B t (chart y) + center t)
    (∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ y))
      (-(χ y • spatialTranspose (B t).toContinuousLinearMap ((scale : ℝ)⁻¹ ^ 2 • high y)))) =
      (⟪physicalSourceOutputRealMultiplier v hv g,
        normalizedFourierSourceAt hu zero_lt_one 0 (physicalTime scale origin t)⟫_ℂ).re := by
  intro B c cLow C high
  let χS (x : Space) := χ (chart.symm x)
  let θ (x : Space) := χS x • complexPacketRealVelocity (Ψ (chart.symm x))
  let A : Space →L[ℝ] Space := (scale : ℝ)⁻¹ • (F t).toContinuousLinearMap
  let S (x : Space) :=
    spatialTranspose A ((scale : ℝ)⁻¹ ^ 2 • periodicTerminalWeightedSectionRead O v C (A x + center t))
  have hθ : ContDiff ℝ 1 θ := (hχ.comp chart.symm.contDiff).smul
    (complexPacketRealVelocity.contDiff.comp (hΨ.comp chart.symm.contDiff))
  have hθc : HasCompactSupport θ := (hχc.comp_homeomorph chart.symm.toHomeomorph).smul_right
  have hsource := hu.inner_weightedAnnularOutput_affineHighSource_re_eq_physical
    ht hmean hθ hθc hg O v hv hO
  change (⟪physicalSourceOutputRealMultiplier v hv g,
      normalizedFourierSourceAt hu zero_lt_one 0 (physicalTime scale origin t)⟫_ℂ).re =
    -(∫ x, dotVelocity (θ x) (S x)) at hsource
  rw [hsource]
  have hchart : MeasurePreserving (chart : V → Space) (volume : Measure V) volume :=
    PiLp.volume_preserving_ofLp (Fin 3)
  rw [← integral_neg, ← hchart.integral_comp chart.toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  have hForce : spatialTranspose (B t).toContinuousLinearMap ((scale : ℝ)⁻¹ ^ 2 • high y) = S (chart y) := by
    simp only [high, S, A, B, parabolicFrame_toCLM, parabolicFrame_apply, ContinuousLinearMap.smul_apply]
    rfl
  change dotVelocity (complexPacketRealVelocity (Ψ y))
    (-(χ y • spatialTranspose (B t).toContinuousLinearMap ((scale : ℝ)⁻¹ ^ 2 • high y))) =
      -dotVelocity (θ (chart y)) (S (chart y))
  rw [hForce]
  simp only [θ, χS, chart.symm_apply_apply, dotVelocity, Pi.smul_apply, Pi.neg_apply,
    smul_eq_mul, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

#print axioms SolvesOn.weightedAnnularCutoffHigh_work_eq_gatedSource

end NavierStokes
