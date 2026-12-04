import PeriodicAffineNonDriftStretchSplit
import PeriodicAffineComplexDiffusionPairing
import AffineSchwartzOrderTwoCoordinate

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

/-- High-frequency convection and cutoff terms in the non-drift source. -/
noncomputable def periodicAffineLowCutoffNonDriftTail
    (ν M : ℝ) (scale : ℝˣ) (origin : ℝ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (χ : Space → ℝ) (u : Velocity) (p : Pressure) (z : Spacetime) : Space :=
  let clock := physicalTime scale origin
  let B := parabolicFrame (fun _ => scale) F
  let W := affineOneForm clock center B u
  let P := affinePressure clock center B p
  let e := F z.2
  let a : ℝ := scale
  let U := periodicLowFrequencyVelocity M (fun x => u (x, clock z.2))
  let low := parabolicAffineRemainderDrift a e U (center z.2)
  let high := u (affineSpacetime clock center B z) - U (affineSpacetime clock center B z).1
  affineLowFrequencyCutoffResidual e ν (a⁻¹ ^ 2) χ W P low z -
    χ z.1 • spatialFDeriv W z (a⁻¹ • e.symm high)

theorem periodicAffineLowCutoffNonDriftRemainder_eq_diffusion_add_tail
    (ν M : ℝ) (scale : ℝˣ) (origin : ℝ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (χ : Space → ℝ) (u : Velocity) (p : Pressure) (z : Spacetime) :
    let clock := physicalTime scale origin
    let B := parabolicFrame (fun _ => scale) F
    let W := affineOneForm clock center B u
    let Vcut : Velocity := fun q => χ q.1 • W q
    periodicAffineLowCutoffNonDriftRemainder ν M scale origin F center χ u p z =
      ν • affineDiffusion (F z.2) Vcut z +
        periodicAffineLowCutoffNonDriftTail ν M scale origin F center χ u p z := by
  intro clock B W Vcut
  unfold periodicAffineLowCutoffNonDriftRemainder periodicAffineLowCutoffNonDriftTail
  dsimp only
  abel

private theorem dot_add_right (v w z : Space) :
    dotVelocity v (w + z) = dotVelocity v w + dotVelocity v z := by
  simp [dotVelocity, mul_add, Finset.sum_add_distrib]

set_option maxHeartbeats 10000000 in
/-- On a regular cutoff slice, the exact non-drift remainder separates
    into affine diffusion and the explicit convection-and-cutoff tail. -/
theorem SolvesOn.exists_periodicAffine_complexNonDrift_diffusion_split
    {T ν M τ origin : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (scale : ℝˣ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (ht : physicalTime scale origin τ ∈ Ico 0 T)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (U v : Packet) (Ψ : V → C³) :
    let clock := physicalTime scale origin
    let B := parabolicFrame (fun _ => scale) F
    let W := affineOneForm clock center B u
    let χS (x : Space) := χ (chart.symm x)
    let Vcut : Velocity := fun q => χS q.1 • W q
    let rem := periodicAffineLowCutoffNonDriftRemainder ν M scale origin F center χS u p
    let tail := periodicAffineLowCutoffNonDriftTail ν M scale origin F center χS u p
    (∀ᵐ y ∂vol, U y = complexAffineVelocity (Vcut (chart y, τ))) →
    (∀ᵐ y ∂vol, v y = Ψ y) →
    Integrable (fun y : V => dotVelocity (complexPacketRealVelocity (Ψ y)) (rem (chart y, τ))) →
    ∃ (f : 𝓢(V, C³)) (z₂ : Packet), U = f.toLp 2 vol ∧
      RepresentsFourierSobolev 2 U z₂ ∧
      Integrable (fun y : V => dotVelocity (complexPacketRealVelocity (Ψ y)) (tail (chart y, τ))) ∧
      (∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ y)) (rem (chart y, τ))) =
        ⟪ν • affinePhysicalMetricDiffusion (affineEuclideanFrame (F τ)) z₂, v⟫_ℝ +
          ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ y)) (tail (chart y, τ)) := by
  intro clock B W χS Vcut rem tail hU hv hrem
  let w (x : Space) := Vcut (x, τ)
  have hpos : ContDiff ℝ ∞ (fun x : Space => B τ x + center τ) :=
    (B τ).contDiff.add contDiff_const
  have hW : ContDiff ℝ ∞ (fun x => W (x, τ)) :=
    (spatialTranspose (B τ).toContinuousLinearMap).contDiff.comp
      ((smooth_space_slice hu.velocitySmooth ht).comp hpos)
  have hw : ContDiff ℝ ∞ w := (hχ.comp chart.symm.contDiff).smul hW
  obtain ⟨f, hf, _⟩ := hu.exists_periodicOneForm_cutoffSchwartzTransport (M := M)
    scale center F ht χ hχ hc
  have hUeq : U = f.toLp 2 vol := by
    apply Lp.ext
    filter_upwards [hU, f.coeFn_toLp 2 vol] with y hUy hfy
    rw [hUy, hfy, hf y]
  let z₂ := schwartzOrderTwoCoordinate f
  have hz₂ : RepresentsFourierSobolev 2 (f.toLp 2 vol) z₂ :=
    schwartz_represents_orderTwoBesselCoordinate f
  have hpair := periodicAffine_complexDiffusion_pairing ν (F τ) w hw f hf z₂ v hz₂ Ψ hv
  have hdiffInt : Integrable (fun y : V => dotVelocity (complexPacketRealVelocity (Ψ y))
      (ν • affineDiffusion (F τ) Vcut (chart y, τ))) := hpair.1
  have hdiffPair : (∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ y))
      (ν • affineDiffusion (F τ) Vcut (chart y, τ))) =
      ⟪ν • affinePhysicalMetricDiffusion (affineEuclideanFrame (F τ)) z₂, v⟫_ℝ := hpair.2
  have hsplit (y : V) : rem (chart y, τ) =
      ν • affineDiffusion (F τ) Vcut (chart y, τ) + tail (chart y, τ) :=
    periodicAffineLowCutoffNonDriftRemainder_eq_diffusion_add_tail ν M scale origin F center χS u p (chart y, τ)
  let first (y : V) := dotVelocity (complexPacketRealVelocity (Ψ y))
    (ν • affineDiffusion (F τ) Vcut (chart y, τ))
  let second (y : V) := dotVelocity (complexPacketRealVelocity (Ψ y)) (tail (chart y, τ))
  have hfun : (fun y : V => dotVelocity (complexPacketRealVelocity (Ψ y)) (rem (chart y, τ))) = first + second := by
    funext y
    rw [hsplit, dot_add_right]
    rfl
  have hsecond : Integrable second := by
    have h := hrem.sub hdiffInt
    have heq : (fun y : V => dotVelocity (complexPacketRealVelocity (Ψ y)) (rem (chart y, τ))) - first = second := by
      rw [hfun]
      abel
    rw [heq] at h
    exact h
  refine ⟨f, z₂, hUeq, by rw [hUeq]; exact hz₂, hsecond, ?_⟩
  rw [hfun]
  change (∫ y, first y + second y) = _
  rw [integral_add hdiffInt hsecond]
  exact congrArg (fun r => r + ∫ y, second y) hdiffPair

end NavierStokes
