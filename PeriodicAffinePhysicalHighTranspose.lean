import PeriodicAffineHighConvectionTranspose
import PeriodicAffineHighVelocityDivergence
import PeriodicAffineHighSourceShell
import AffineBandlimitedRegularity
import PeriodicAffineComplexMovingWeak

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

noncomputable local instance : NormedSpace ℝ C³ := NormedSpace.complexToReal
local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³

set_option maxRecDepth 4096
set_option maxHeartbeats 10000000 in
/-- On a regular slice, the actual high-convection work transfers to the
    derivative of a compactly supported annular adjoint representative. -/
theorem SolvesOn.periodicAffine_highConvection_transpose_slice
    {K : Set V} (hK : IsCompact K) {T ν M origin t : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (scale : ℝˣ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (ht : physicalTime scale origin t ∈ Ico 0 T)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (test : Packet) (htest : test ∈ packetFourierBand K) (Ψ : V → C³)
    (hΨ : Ψ =ᵐ[vol] (test : V → C³)) :
    let clock := physicalTime scale origin
    let B := parabolicFrame (fun _ => scale) F
    let W (x : Space) := affineOneForm clock center B u (x, t)
    let χS (x : Space) := χ (chart.symm x)
    let high (x : Space) := u ((scale : ℝ)⁻¹ • F t x + center t, clock t) -
      periodicLowFrequencyVelocity M (fun y => u (y, clock t)) ((scale : ℝ)⁻¹ • F t x + center t)
    let v (x : Space) := (scale : ℝ)⁻¹ • (F t).symm (high x)
    ∃ ψ : Space → Space, ContDiff ℝ 1 ψ ∧
      (∀ᵐ y ∂vol, ψ (chart y) = complexPacketRealVelocity (Ψ y)) ∧
      (∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ y))
        (periodicAffineLowCutoffHighConvection M scale origin F center χS u (chart y, t))) =
      ∫ x : Space, dotVelocity (fderiv ℝ (fun y => χS y • ψ y) x (v x)) (W x) := by
  intro clock B W χS high v
  obtain ⟨f, hfsmooth, hfrep⟩ := packetFourierBand_compact_exists_smoothRepresentative hK htest
  let ψ (x : Space) := complexPacketRealVelocity (f (chart.symm x))
  have hψ : ContDiff ℝ 1 ψ := by
    have h : ContDiff ℝ ∞ ψ := complexPacketRealVelocity.contDiff.comp (hfsmooth.comp chart.symm.contDiff)
    exact h.of_le (by simp)
  have hψrep : ∀ᵐ y ∂vol, ψ (chart y) = complexPacketRealVelocity (Ψ y) := by
    filter_upwards [hfrep, hΨ] with y hfy hΨy
    change complexPacketRealVelocity (f (chart.symm (chart y))) = complexPacketRealVelocity (Ψ y)
    rw [chart.symm_apply_apply, hfy, hΨy]
  have hχS : ContDiff ℝ 1 χS := ((hχ.comp chart.symm.contDiff).of_le (by simp))
  have hχSc : HasCompactSupport χS := hc.comp_homeomorph chart.symm.toHomeomorph
  have hpos : ContDiff ℝ ∞ (fun x : Space => B t x + center t) := (B t).contDiff.add contDiff_const
  have hW : ContDiff ℝ 1 W := by
    have h : ContDiff ℝ ∞ W :=
      (spatialTranspose (B t).toContinuousLinearMap).contDiff.comp
        ((smooth_space_slice hu.velocitySmooth ht).comp hpos)
    exact h.of_le (by simp)
  have hv : ContDiff ℝ 1 v := by
    have hphys : ContDiff ℝ ∞ (fun x : Space => u (x, clock t) -
        periodicLowFrequencyVelocity M (fun y => u (y, clock t)) x) :=
      (smooth_space_slice hu.velocitySmooth ht).sub
        (smooth_periodicLowFrequencyVelocity M (fun y => u (y, clock t)))
    have h : ContDiff ℝ ∞ v := by
      change ContDiff ℝ ∞ (fun x : Space => (scale : ℝ)⁻¹ • (F t).symm
        ((fun y : Space => u (y, clock t) - periodicLowFrequencyVelocity M (fun y => u (y, clock t)) y)
          ((scale : ℝ)⁻¹ • F t x + center t)))
      exact (((F t).symm.contDiff.comp (hphys.comp (((F t).contDiff.const_smul ((scale : ℝ)⁻¹)).add contDiff_const)))).const_smul _
    exact h.of_le (by simp)
  have hdiv (x : Space) : spatialDivergence v x = 0 :=
    hu.spatialDivergence_parabolicAffineHighVelocity ht scale (F t) (center t) x
  have htranspose := integral_cutoff_highConvection_transpose hχS hχSc hW hψ hv hdiv
  have hhigh (x : Space) : periodicAffineLowCutoffHighConvection M scale origin F center χS u (x, t) =
      -(χS x • fderiv ℝ W x (v x)) := by
    simp only [periodicAffineLowCutoffHighConvection, spatialFDeriv, affineSpacetime,
      parabolicFrame_apply, W, high, v, clock, B]
  have hchart : MeasurePreserving (chart : V → Space) vol volume := PiLp.volume_preserving_ofLp (Fin 3)
  refine ⟨ψ, hψ, hψrep, ?_⟩
  calc
    _ = ∫ y : V, dotVelocity (ψ (chart y))
        (periodicAffineLowCutoffHighConvection M scale origin F center χS u (chart y, t)) := by
      apply integral_congr_ae
      filter_upwards [hψrep] with y hy
      rw [hy]
    _ = ∫ x : Space, dotVelocity (ψ x) (-(χS x • fderiv ℝ W x (v x))) := by
      rw [← hchart.integral_comp chart.toHomeomorph.measurableEmbedding
        (fun x : Space => dotVelocity (ψ x) (-(χS x • fderiv ℝ W x (v x))))]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => congrArg (dotVelocity (ψ (chart y))) (hhigh (chart y))
    _ = _ := htranspose

end NavierStokes
