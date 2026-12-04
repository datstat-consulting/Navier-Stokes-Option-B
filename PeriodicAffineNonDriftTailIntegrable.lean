import PeriodicAffineComplexCutoffSourceSplit
import PeriodicAffineAdjointDerivativePairing
import PeriodicAffineNonDriftDiffusionSplit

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

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000 in
/-- On each regular chart slice, the non-drift tail is integrable against
    the actual complex adjoint representative. -/
theorem SolvesOn.integrable_periodicAffine_complexNonDrift_tail
    {T ν M origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a < b) (scale : ℝˣ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (A : ℝ → Packet →L[ℝ] Packet) (z U : ℝ → Packet) (Ψ Ψ' : V × ℝ → C³)
    (hΨ : ContinuousOn Ψ (univ ×ˢ Icc a b)) (hΨ' : ContinuousOn Ψ' (univ ×ˢ Icc a b)) :
    let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
    let w (t : ℝ) := L (z t)
    let clock := physicalTime scale origin
    let B := parabolicFrame (fun _ => scale) F
    let χS (x : Space) := χ (chart.symm x)
    let W := affineOneForm clock center B u
    let Vcut : Velocity := fun x => χS x.1 • W x
    let tail := periodicAffineLowCutoffNonDriftTail ν M scale origin F center χS u p
    (∀ t ∈ Icc a b, ∀ᵐ y ∂vol, U t y = complexAffineVelocity (Vcut (chart y, t))) →
    (∀ t ∈ Icc a b, (fun y => Ψ (y, t)) =ᵐ[vol] (w t : V → C³)) →
    (∀ t ∈ Icc a b, (fun y => Ψ' (y, t)) =ᵐ[vol] (L ((A t).adjoint (z t)) : V → C³)) →
    ∀ t ∈ Icc a b, Integrable (fun y : V =>
      dotVelocity (complexPacketRealVelocity (Ψ (y, t))) (tail (chart y, t))) := by
  intro L w clock B χS W Vcut tail hU hrep hrep' t ht
  let R := periodicAffineLowCutoffNonDriftSource ν M scale origin F center χS u p
  have hΨt : ContinuousOn (fun y => Ψ (y, t)) (tsupport χ) :=
    hΨ.comp (continuous_id.prodMk continuous_const).continuousOn (fun y _ => ⟨mem_univ _, ht⟩)
  have hΨ't : ContinuousOn (fun y => Ψ' (y, t)) (tsupport χ) :=
    hΨ'.comp (continuous_id.prodMk continuous_const).continuousOn (fun y _ => ⟨mem_univ _, ht⟩)
  have hsol : ∀ᵐ y ∂vol, (affinePhysicalLeray (affineFrameInverseTranspose (F t))).adjoint (w t) y = Ψ (y, t) := by
    have hfixed : L (w t) = w t := affinePhysicalLeray_idempotent _ (z t)
    rw [affinePhysicalLeray_adjoint_eq_self_of_euclidean _ _ hfixed]
    exact (hrep t ht).symm
  obtain ⟨hrest, _hsplit⟩ := hu.periodicAffineLowCutoffComplexNonDrift_integral_split
    hν hM hab scale F center hclock hchart χ hχ hc (fun y => Ψ (y, t)) (fun y => Ψ' (y, t))
    hΨt hΨ't ht (w t) hsol
  have hderInt := periodicAffine_cutoff_adjointDerivative_integrable (U t) (z t) (A t)
    (fun y => Vcut (chart y, t)) (fun y => Ψ' (y, t)) (hU t ht) (hrep' t ht)
  change Integrable (fun y : V => dotVelocity (complexPacketRealVelocity (Ψ' (y, t))) (Vcut (chart y, t)) +
    dotVelocity (complexPacketRealVelocity (Ψ (y, t))) (R (chart y, t))) at hrest
  have hrestOnly : Integrable (fun y : V => dotVelocity (complexPacketRealVelocity (Ψ (y, t))) (R (chart y, t))) := by
    have h := hrest.sub hderInt
    have heq : (fun y : V => dotVelocity (complexPacketRealVelocity (Ψ' (y, t))) (Vcut (chart y, t)) +
        dotVelocity (complexPacketRealVelocity (Ψ (y, t))) (R (chart y, t))) -
        (fun y : V => dotVelocity (complexPacketRealVelocity (Ψ' (y, t))) (Vcut (chart y, t))) =
        (fun y : V => dotVelocity (complexPacketRealVelocity (Ψ (y, t))) (R (chart y, t))) := by
      funext y
      dsimp only [Pi.sub_apply]
      abel
    rw [heq] at h
    exact h
  have hstretch := periodicAffine_complexNonDrift_stretch_split ν M scale origin t F center χS u p
    (U t) (w t) (fun y => Ψ (y, t)) (hU t ht) (hrep t ht).symm hrestOnly
  obtain ⟨_f, _z₂, _hUeq, _hrep₂, htailInt, _hdiffsplit⟩ :=
    hu.exists_periodicAffine_complexNonDrift_diffusion_split (M := M) scale F center (hclock ht)
      χ hχ hc (U t) (w t) (fun y => Ψ (y, t)) (hU t ht) (hrep t ht).symm hstretch.1
  exact htailInt

end NavierStokes
