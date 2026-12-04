import PeriodicAffineCutoffTransportBridge

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

private noncomputable def toComplex : Space →L[ℝ] C³ :=
  ({ toFun := complexAffineVelocity
     map_add' := by
       intro u v
       apply PiLp.ext
       intro j
       exact Complex.ofReal_add (u j) (v j)
     map_smul' := by
       intro c u
       apply PiLp.ext
       intro j
       change Complex.ofReal (c * u j) = c • Complex.ofReal (u j)
       rw [Complex.ofReal_mul, Complex.real_smul] } : Space →ₗ[ℝ] C³).toContinuousLinearMap

set_option maxHeartbeats 5000000 in
/-- A compact cutoff of a smooth chart field has a Schwartz representative
    whose drift transport is the exact cutoff Taylor transport. -/
theorem exists_periodicCutoffSchwartzTransport
    (scale M : ℝ) (F : Space ≃L[ℝ] Space) (center : Space) (w : Space → Space)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (W : Space → Space) (hW : ContDiff ℝ ∞ W) :
    let cutoffW (x : Space) := χ (chart.symm x) • W x
    ∃ f : 𝓢(V, C³), (∀ y, f y = complexAffineVelocity (cutoffW (chart y))) ∧
      ∀ y, schwartzDriftTransport
          (periodicLowCutoffTaylorCoefficients χ hχ hc scale M F center w) f y =
        complexAffineVelocity (fderiv ℝ cutoffW (chart y)
          (χ y • parabolicAffineRemainderDrift scale F (periodicLowFrequencyVelocity M w) center (chart y))) := by
  intro cutoffW
  have hv : ContDiff ℝ ∞ cutoffW := (hχ.comp chart.symm.contDiff).smul hW
  let g (y : V) := toComplex (W (chart y))
  have hg : ContDiff ℝ ∞ g := toComplex.contDiff.comp (hW.comp chart.contDiff)
  let f : 𝓢(V, C³) := hc.smul_right.toSchwartzMap (hχ.smul hg)
  have hf (y : V) : f y = complexAffineVelocity (cutoffW (chart y)) := by
    change χ y • toComplex (W (chart y)) = toComplex (χ (chart.symm (chart y)) • W (chart y))
    rw [chart.symm_apply_apply, map_smul]
  exact ⟨f, hf, periodicLowCutoffTaylor_schwartzTransport_eq scale M F center w
    χ hχ hc cutoffW (hv.of_le (by simp)) f hf⟩

/-- The Schwartz representative depends on the state cutoff. Its exact
    transport can use a separate cutoff in the Taylor drift. -/
theorem exists_periodicCutoffSchwartzTransport_with_driftCutoff
    (scale M : ℝ) (F : Space ≃L[ℝ] Space) (center : Space) (w : Space → Space)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (ζ : V → ℝ) (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    (W : Space → Space) (hW : ContDiff ℝ ∞ W) :
    let cutoffW (x : Space) := χ (chart.symm x) • W x
    ∃ f : 𝓢(V, C³), (∀ y, f y = complexAffineVelocity (cutoffW (chart y))) ∧
      ∀ y, schwartzDriftTransport (periodicLowCutoffTaylorCoefficients ζ hζ hζc scale M F center w) f y =
        complexAffineVelocity (fderiv ℝ cutoffW (chart y)
          (ζ y • parabolicAffineRemainderDrift scale F (periodicLowFrequencyVelocity M w) center (chart y))) := by
  intro cutoffW
  obtain ⟨f, hf, _⟩ := exists_periodicCutoffSchwartzTransport scale M F center w χ hχ hc W hW
  have hv : ContDiff ℝ ∞ cutoffW := (hχ.comp chart.symm.contDiff).smul hW
  exact ⟨f, hf, periodicLowCutoffTaylor_schwartzTransport_eq scale M F center w
    ζ hζ hζc cutoffW (hv.of_le (by simp)) f hf⟩

set_option maxHeartbeats 5000000 in
/-- A regular periodic solution supplies that Schwartz snapshot in its
    actual parabolic one-form chart. -/
theorem SolvesOn.exists_periodicOneForm_cutoffSchwartzTransport
    {T ν τ origin M : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (scale : ℝˣ)
    (center : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space)
    (ht : physicalTime scale origin τ ∈ Ico 0 T)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    let clock := physicalTime scale origin
    let B := parabolicFrame (fun _ => scale) F
    let W (x : Space) := affineOneForm clock center B u (x, τ)
    let cutoffW (x : Space) := χ (chart.symm x) • W x
    let low := parabolicAffineRemainderDrift scale (F τ)
      (periodicLowFrequencyVelocity M (fun x => u (x, clock τ))) (center τ)
    ∃ f : 𝓢(V, C³), (∀ y, f y = complexAffineVelocity (cutoffW (chart y))) ∧
      ∀ y, schwartzDriftTransport
          (periodicLowCutoffTaylorCoefficients χ hχ hc scale M (F τ) (center τ)
            (fun x => u (x, clock τ))) f y =
        complexAffineVelocity (fderiv ℝ cutoffW (chart y) (χ y • low (chart y))) := by
  intro clock B W cutoffW low
  have hpos : ContDiff ℝ ∞ (fun x : Space => B τ x + center τ) :=
    (B τ).contDiff.add contDiff_const
  have hW : ContDiff ℝ ∞ W :=
    (spatialTranspose (B τ).toContinuousLinearMap).contDiff.comp
      ((smooth_space_slice hu.velocitySmooth ht).comp hpos)
  exact exists_periodicCutoffSchwartzTransport scale M (F τ) (center τ)
    (fun x => u (x, clock τ)) χ hχ hc W hW

#print axioms exists_periodicCutoffSchwartzTransport_with_driftCutoff

end NavierStokes
