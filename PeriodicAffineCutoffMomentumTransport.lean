import PeriodicAffineCutoffSchwartz

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxHeartbeats 6000000 in
/-- The cutoff periodic one-form has a Schwartz snapshot whose packet
    transport is precisely the cutoff Taylor term in its pointwise equation. -/
theorem SolvesOn.exists_periodicOneForm_cutoffEquation_and_transport
    {T ν τ origin M : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (scale : ℝˣ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space) {J : Set ℝ}
    (hτ : τ ∈ J) (hclockMap : MapsTo (physicalTime scale origin) J (Ico 0 T))
    (hcenter : HasDerivWithinAt center
      ((scale : ℝ)⁻¹ ^ 2 • periodicLowFrequencyVelocity M
        (fun x => u (x, physicalTime scale origin τ)) (center τ)) J τ)
    (hF : HasDerivWithinAt (fun s => (F s).toContinuousLinearMap)
      ((scale : ℝ)⁻¹ ^ 2 • ((fderiv ℝ
        (periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin τ)))
        (center τ)).comp (F τ).toContinuousLinearMap)) J τ)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    let clock := physicalTime scale origin
    let B := parabolicFrame (fun _ => scale) F
    let W := affineOneForm clock center B u
    let P := affinePressure clock center B p
    let χS (x : Space) := χ (chart.symm x)
    let Vcut : Velocity := fun z => χS z.1 • W z
    let Q : Pressure := fun z => χS z.1 * P z
    let e := F τ
    let a : ℝ := scale
    let U := periodicLowFrequencyVelocity M (fun x => u (x, clock τ))
    let A := fderiv ℝ U (center τ)
    let L := spatialTranspose (a⁻¹ ^ 2 • (e.symm.toContinuousLinearMap.comp (A.comp e.toContinuousLinearMap)))
    let low := parabolicAffineRemainderDrift a e U (center τ)
    let high (x : Space) := u (affineSpacetime clock center B (x, τ)) -
      U (affineSpacetime clock center B (x, τ)).1
    let q := periodicLowCutoffTaylorCoefficients χ hχ hc a M e (center τ) (fun x => u (x, clock τ))
    ∃ f : 𝓢(V, C³), (∀ y, f y = complexAffineVelocity (Vcut (chart y, τ))) ∧
      (∀ y, HasDerivWithinAt (fun s => Vcut (chart y, s))
        (L (Vcut (chart y, τ)) + ν • affineDiffusion e Vcut (chart y, τ) -
          a⁻¹ ^ 2 • spatialPressureGradient Q (chart y, τ) -
          spatialFDeriv Vcut (chart y, τ) (χ y • low (chart y)) -
          χ y • spatialFDeriv W (chart y, τ) (a⁻¹ • e.symm (high (chart y))) +
          affineLowFrequencyCutoffResidual e ν (a⁻¹ ^ 2) χS W P low (chart y, τ)) J τ) ∧
      ∀ y, schwartzDriftTransport q f y = complexAffineVelocity
        (spatialFDeriv Vcut (chart y, τ) (χ y • low (chart y))) := by
  intro clock B W P χS Vcut Q e a U A L low high q
  have hχS : ContDiff ℝ ∞ χS := hχ.comp chart.symm.contDiff
  have hχSy (y : V) : χS (chart y) = χ y :=
    congrArg χ (chart.symm_apply_apply y)
  obtain ⟨f, hf, htransport⟩ := hu.exists_periodicOneForm_cutoffSchwartzTransport
    scale center F (hclockMap hτ) χ hχ hc
  refine ⟨f, ?_, ?_, ?_⟩
  · intro y
    simpa only [Vcut, χS] using hf y
  · intro y
    have h := hu.parabolicOneForm_lowFrequency_cutoff_hasDerivWithinAt
      scale F center hτ hclockMap hcenter hF χS hχS (chart y)
    simpa only [hχSy] using h
  · intro y
    simpa only [spatialFDeriv, Vcut, χS] using htransport y

end NavierStokes
