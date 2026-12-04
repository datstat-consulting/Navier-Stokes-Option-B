import PeriodicAffineCutoffPacketMomentum
import AffinePeriodicFrameRegularity
import RootCollarProfileTimeRegularity
import RootFiniteProjectedVelocityC1

open Filter MeasureTheory Set
open scoped ContDiff ENNReal SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

attribute [local irreducible] finiteRootVelocity rootPacketRealProjection affinePhysicalLeray affineFrameInverseTranspose

set_option maxHeartbeats 1600000 in
/-- The physical periodic cutoff and the selected collar profiles give a
    continuous derivative of the actual real projected finite mask. -/
theorem SolvesOn.exists_periodicAffineCutoff_rootShellMask_momentum_path
    {T ν M origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a < b)
    (scale : ℝˣ) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {ι κ : Type*} [DecidableEq ι] (H : Finset κ) (shell : κ → ι)
    (bnd : ι → V → ℝ) (hbnd : ∀ j, Measurable (bnd j)) (hbnd₁ : ∀ j ξ, |bnd j ξ| ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (profile rate : ℝ → κ → V × V → ℝ) (L : κ → ℝ)
    (hL : ∀ i ∈ H, 0 ≤ L i)
    (hProfile : ∀ t i, i ∈ H → ∀ z, profile t i z ∈ Icc (0 : ℝ) 1)
    (hMeas : ∀ t i, i ∈ H → Measurable (profile t i))
    (hRate : ∀ t ∈ Icc a b, ∀ i ∈ H, Measurable (rate t i))
    (hTaylor : ∀ t ∈ Icc a b, ∀ i ∈ H, ∀ h z,
      |profile (t + h) i z - profile t i z - h * rate t i z| ≤ L i / 2 * h ^ 2) :
    let J := Icc a b
    let I := H.image shell
    let c (t : ℝ) := rootShellCollarMask H shell (profile t)
    let hc (t : ℝ) (j : ι) : Measurable (c t j) :=
      measurable_rootShellCollarMask H shell (profile t) (hMeas t) j
    let hc₁ (t : ℝ) (j : ι) (z : V × V) : |c t j z| ≤ 1 :=
      let h := rootShellCollarMask_bounds H shell (profile t) (hProfile t) j z
      (abs_of_nonneg h.1).trans_le h.2
    let χS (x : Space) := χ (chart.symm x)
    let V₀ := affineOneForm (physicalTime scale origin) center (parabolicFrame (fun _ => scale) F) u
    let R := periodicAffineLowCutoffMomentumSource ν M scale origin F center χS u p
    let W (U : ℝ → Packet) (t : ℝ) := rootPacketRealProjection (affinePhysicalLeray
      (affineFrameInverseTranspose (F t)) (finiteRootVelocity I bnd hbnd hbnd₁ ψ hψ (c t) (hc t) (hc₁ t) (U t)))
    ∃ U G dW : ℝ → Packet, ContinuousOn G J ∧ ContinuousOn dW J ∧
      (∀ t ∈ J, ∀ᵐ y ∂vol, U t y = complexAffineVelocity (χS (chart y) • V₀ (chart y, t))) ∧
      (∀ t ∈ J, ∀ᵐ y ∂vol, G t y = complexAffineVelocity (R (chart y, t))) ∧
      (∀ t ∈ J, HasDerivAt U (G t) t) ∧
      (∀ t ∈ J, HasDerivWithinAt (W U) (dW t) J t) := by
  intro J I c hc hc₁ χS V₀ R W
  obtain ⟨U, G, hGc, hU, hG, hdu⟩ := hu.exists_periodicAffineLowCutoff_packet_momentum
    hν hM hab scale F center hclock hchart χ hχ hχc
  let F' (t : ℝ) := (scale : ℝ)⁻¹ ^ 2 •
    (fderiv ℝ (periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      (center t)).comp (F t).toContinuousLinearMap
  obtain ⟨hF, _, _, hF', _⟩ :=
    hu.periodicLowFrequencyChart_frame_regularity hν hM hab.le scale center F hclock hchart
  obtain ⟨B, hB, d, hd, hdB, hdc, hT⟩ := exists_timeDerivative_rootShellCollarMask_of_quadraticTaylor
    H shell L profile rate hL hProfile hMeas hRate hTaylor
  obtain ⟨dW, hdWc, hDW⟩ := exists_continuous_derivative_realAffineProjected_finiteRootVelocity
    I bnd hbnd hbnd₁ ψ hψ c d hc hc₁ hB hd hdB (fun j _ => hdc j)
    (fun t ht j _ => hT t ht j) F F' hF hF' U G hdu hGc
  exact ⟨U, G, dW, hGc, hdWc, hU, hG, hdu, fun t ht => (hDW t ht).2⟩

#print axioms SolvesOn.exists_periodicAffineCutoff_rootShellMask_momentum_path

end NavierStokes
