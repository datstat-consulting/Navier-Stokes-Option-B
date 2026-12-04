import PeriodicAffineCutoffNonDriftSource
import PeriodicAffineComplexStretchPairing

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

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

/-- The diffusion, high-frequency convection and cutoff terms left after
    removing the affine strain from the localized non-drift source. -/
noncomputable def periodicAffineLowCutoffNonDriftRemainder
    (ν M : ℝ) (scale : ℝˣ) (origin : ℝ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (χ : Space → ℝ) (u : Velocity) (p : Pressure) (z : Spacetime) : Space :=
  let clock := physicalTime scale origin
  let B := parabolicFrame (fun _ => scale) F
  let W := affineOneForm clock center B u
  let P := affinePressure clock center B p
  let Vcut : Velocity := fun q => χ q.1 • W q
  let e := F z.2
  let a : ℝ := scale
  let U := periodicLowFrequencyVelocity M (fun x => u (x, clock z.2))
  let low := parabolicAffineRemainderDrift a e U (center z.2)
  let high := u (affineSpacetime clock center B z) - U (affineSpacetime clock center B z).1
  ν • affineDiffusion e Vcut z - χ z.1 • spatialFDeriv W z (a⁻¹ • e.symm high) +
    affineLowFrequencyCutoffResidual e ν (a⁻¹ ^ 2) χ W P low z

/-- The split is an exact identity of the localized momentum source. -/
theorem periodicAffineLowCutoffNonDriftSource_eq_stretch_add_remainder
    (ν M : ℝ) (scale : ℝˣ) (origin : ℝ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (χ : Space → ℝ) (u : Velocity) (p : Pressure) (z : Spacetime) :
    let clock := physicalTime scale origin
    let B := parabolicFrame (fun _ => scale) F
    let W := affineOneForm clock center B u
    let Vcut : Velocity := fun q => χ q.1 • W q
    let e := F z.2
    let U := periodicLowFrequencyVelocity M (fun x => u (x, clock z.2))
    let A := fderiv ℝ U (center z.2)
    let S := spatialTranspose ((scale : ℝ)⁻¹ ^ 2 • (e.symm.toContinuousLinearMap.comp (A.comp e.toContinuousLinearMap)))
    periodicAffineLowCutoffNonDriftSource ν M scale origin F center χ u p z =
      S (Vcut z) + periodicAffineLowCutoffNonDriftRemainder ν M scale origin F center χ u p z := by
  intro clock B W Vcut e U A S
  unfold periodicAffineLowCutoffNonDriftSource periodicAffineLowCutoffNonDriftRemainder
  dsimp only
  abel

private theorem dot_add_right (v w z : Space) :
    dotVelocity v (w + z) = dotVelocity v w + dotVelocity v z := by
  simp [dotVelocity, mul_add, Finset.sum_add_distrib]

set_option maxHeartbeats 7000000 in
/-- On a regular slice, the affine strain in the non-drift source is
    the frame-stretch pairing; the explicit remainder keeps diffusion,
    high-frequency convection, and cutoff contributions. -/
theorem periodicAffine_complexNonDrift_stretch_split
    (ν M : ℝ) (scale : ℝˣ) (origin t : ℝ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (χ : Space → ℝ) (u : Velocity) (p : Pressure) (U w : Packet) (Ψ : V → C³) :
    let clock := physicalTime scale origin
    let B := parabolicFrame (fun _ => scale) F
    let W := affineOneForm clock center B u
    let Vcut : Velocity := fun z => χ z.1 • W z
    let lowVelocity := periodicLowFrequencyVelocity M (fun x => u (x, clock t))
    let A := fderiv ℝ lowVelocity (center t)
    let F' := (scale : ℝ)⁻¹ ^ 2 • A.comp (F t).toContinuousLinearMap
    let R := periodicAffineLowCutoffNonDriftSource ν M scale origin F center χ u p
    let rem := periodicAffineLowCutoffNonDriftRemainder ν M scale origin F center χ u p
    (∀ᵐ y ∂vol, U y = complexAffineVelocity (Vcut (chart y, t))) →
    (∀ᵐ y ∂vol, w y = Ψ y) →
    Integrable (fun y : V => dotVelocity (complexPacketRealVelocity (Ψ y)) (R (chart y, t))) →
    Integrable (fun y : V => dotVelocity (complexPacketRealVelocity (Ψ y)) (rem (chart y, t))) ∧
      (∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ y)) (R (chart y, t))) =
        ⟪affineFramePacketStretch (F t) F' U, w⟫_ℝ +
          ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ y)) (rem (chart y, t)) := by
  intro clock B W Vcut lowVelocity A F' R rem hU hw hR
  let S := spatialTranspose ((scale : ℝ)⁻¹ ^ 2 •
    ((F t).symm.toContinuousLinearMap.comp (A.comp (F t).toContinuousLinearMap)))
  obtain ⟨hSint, hSpair⟩ := periodicAffine_complexStretch_pairing scale (F t) A U w
    (fun y => Vcut (chart y, t)) Ψ hU hw
  have hsplit (y : V) : R (chart y, t) = S (Vcut (chart y, t)) + rem (chart y, t) :=
    periodicAffineLowCutoffNonDriftSource_eq_stretch_add_remainder ν M scale origin F center χ u p (chart y, t)
  let first (y : V) := dotVelocity (complexPacketRealVelocity (Ψ y)) (S (Vcut (chart y, t)))
  let second (y : V) := dotVelocity (complexPacketRealVelocity (Ψ y)) (rem (chart y, t))
  have hfun : (fun y : V => dotVelocity (complexPacketRealVelocity (Ψ y)) (R (chart y, t))) = first + second := by
    funext y
    change dotVelocity (complexPacketRealVelocity (Ψ y)) (R (chart y, t)) = _
    rw [hsplit, dot_add_right]
    rfl
  have hsecond : Integrable second := by
    have h := hR.sub hSint
    have heq : (fun y : V => dotVelocity (complexPacketRealVelocity (Ψ y)) (R (chart y, t))) - first = second := by
      rw [hfun]
      abel
    rw [heq] at h
    exact h
  refine ⟨hsecond, ?_⟩
  rw [hfun]
  change (∫ y, first y + second y) = _
  rw [integral_add hSint hsecond]
  exact congrArg (fun r => r + ∫ y, second y) hSpair

end NavierStokes
