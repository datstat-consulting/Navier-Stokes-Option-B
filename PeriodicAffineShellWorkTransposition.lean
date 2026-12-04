import AffineCutoffShellTransposition
import PeriodicAffineShellPressureStressModes

open Filter MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
/-- On a regular slice, the actual cutoff-shell work pairs the uncut
    affine one-form with its transferred detector and the physical Fourier
    stress with the pressure profile. -/
theorem SolvesOn.periodicAffine_shellWork_eq_detector_add_stress
    {T ν origin M t : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (scale : ℝˣ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space) (ht : physicalTime scale origin t ∈ Ico 0 T)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (D : C³ ≃L[ℂ] C³) (z : Packet) (Ψ : V → C³) (hΨsmooth : ContDiff ℝ 1 Ψ)
    (hΨ : Ψ =ᵐ[vol] ((affinePhysicalLeray D).adjoint z : V → C³)) :
    let χS := χ ∘ chart.symm
    let ΨS (x : Space) := complexPacketRealVelocity (Ψ (chart.symm x))
    let clock := physicalTime scale origin
    let B := parabolicFrame (fun _ => scale) F
    let W := affineOneForm clock center B u
    let w (x : Space) := u (x, clock t)
    let low := parabolicAffineRemainderDrift scale (F t) (periodicLowFrequencyVelocity M w) (center t)
    let g (x : Space) : Space := fun i => fderiv ℝ χS x (basis i)
    let profile (x : Space) : ℂ := ((((scale : ℝ)⁻¹ ^ 2) * dotVelocity (ΨS x) (g x)) : ℝ)
    (∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ y))
      (periodicAffineLowCutoffShellSource ν M scale origin F center χS u p (chart y, t))) =
      (∫ x : Space, dotVelocity (affineCutoffShellVelocityDetector (F t) ν χS low ΨS x) (W (x, t))) +
      (∑' k : WaveVector, periodicStressPressureMode (periodicVelocityStressCoeff w) k *
        affineScalarFourierTest (B t).toContinuousLinearMap (center t) profile k).re := by
  intro χS ΨS clock B W w low g profile
  let P := affinePressure clock center B p
  let S (x : Space) := affineLowFrequencyCutoffResidual (F t) ν ((scale : ℝ)⁻¹ ^ 2) χS W P low (x, t)
  have hχS : ContDiff ℝ ∞ χS := hχ.comp chart.symm.contDiff
  have hχc : HasCompactSupport χS := hc.comp_homeomorph chart.symm.toHomeomorph
  have hΨS : ContDiff ℝ 1 ΨS := complexPacketRealVelocity.contDiff.comp (hΨsmooth.comp chart.symm.contDiff)
  have hpos : ContDiff ℝ ∞ (fun x : Space => B t x + center t) := (B t).contDiff.add contDiff_const
  have hW : ContDiff ℝ 1 (fun x => W (x, t)) := by
    have hWs : ContDiff ℝ ∞ (fun x => W (x, t)) :=
      (spatialTranspose (B t).toContinuousLinearMap).contDiff.comp
        ((smooth_space_slice hu.velocitySmooth ht).comp hpos)
    exact hWs.of_le (by simp)
  have hp : Continuous (fun x => P (x, t)) :=
    (smooth_space_slice hu.pressureSmooth ht).continuous.comp hpos.continuous
  have hlow : ContDiff ℝ 1 low := contDiff_parabolicAffineRemainderDrift scale (F t)
    ((smooth_periodicLowFrequencyVelocity M w).of_le (by simp)) (center t)
  have hpull : ∀ f : Space → ℝ, (∫ y : V, f (chart y)) = ∫ x : Space, f x :=
    (PiLp.volume_preserving_ofLp (Fin 3)).integral_comp chart.toHomeomorph.measurableEmbedding
  have hleft : (∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ y))
      (periodicAffineLowCutoffShellSource ν M scale origin F center χS u p (chart y, t))) =
      ∫ x : Space, dotVelocity (ΨS x) (S x) := by
    rw [← hpull (fun x => dotVelocity (ΨS x) (S x))]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      change dotVelocity (complexPacketRealVelocity (Ψ y)) (S (chart y)) =
        dotVelocity (complexPacketRealVelocity (Ψ (chart.symm (chart y)))) (S (chart y))
      rw [chart.symm_apply_apply]
  rw [hleft]
  change (∫ x : Space, dotVelocity (ΨS x)
    (affineLowFrequencyCutoffResidual (F t) ν ((scale : ℝ)⁻¹ ^ 2) χS W P low (x, t))) = _
  rw [integral_affineCutoffShell_work_eq_velocityDetector_add_pressure ν ((scale : ℝ)⁻¹ ^ 2) t (F t)
    hχS hχc hlow hΨS hW hp]
  rw [← hpull (fun x => dotVelocity (ΨS x) ((((scale : ℝ)⁻¹ ^ 2) * P (x, t)) • g x))]
  have hpressure := hu.affineCutoffShellPressure_work_eq_stressModes hν scale F center ht χ hχ hc D z Ψ
    hΨsmooth.continuous hΨ
  simpa only [ΨS, chart.symm_apply_apply] using congrArg
    ((∫ x : Space, dotVelocity (affineCutoffShellVelocityDetector (F t) ν χS low ΨS x) (W (x, t))) + ·) hpressure

end NavierStokes
