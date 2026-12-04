import PeriodicAffineMetricForcedNamedTransposition
import FixedTranspositionAlternative
import AffineSolenoidalGalerkinSections
import PeriodicAffineMetricDriftForcedContinuousBalance
import PeriodicAffineTailWorkContinuity
import PeriodicAffineMetricLeakageTime
import PeriodicAffineComplexDriftForcedContinuousBalance
import PeriodicAffineComplexDriftAdjointBalance
import AffineMetricProjectedLinearBalance
import AffineDualDriftWork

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
set_option maxHeartbeats 15000000 in
/-- The cutoff balance with the metric-projected dual generator, retaining
    affine cutoff, off-band leakage, physical source tail, and adjoint forcing. -/
theorem SolvesOn.exists_periodicAffine_metricDrift_forcedNamedDetectorAlternative
    {K : Set V} (hK : IsCompact K) {T ν M origin a b : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a < b) (scale : ℝˣ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (A : ℝ → Packet →L[ℝ] Packet) (hA : ContinuousOn A (Icc a b))
    (g : ℝ → Packet) (hg : ContinuousOn g (Icc a b)) (z : ℝ → Packet)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t) - g t) (Icc a b) t)
    (hband : ∀ t ∈ Icc a b, z t ∈ packetFourierBand K)
    (hterminal : z b = 0)
    {δ cap : ℝ} (hδ : 0 < δ) (hcap : 0 < cap)
    (hzcap : ∀ t ∈ Icc a b, ‖z t‖ ≤ cap)
    (C : Packet →L[ℝ] Packet)
    (hC : ∀ v ∈ packetFourierBand K, RepresentsFourierSobolev 1 v (C v))
    {D E : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hbound : ∀ t ∈ Icc a b, ∀ i y,
      |periodicLowCutoffTaylorCoefficients χ hχ hc scale M (F t) (center t)
        (fun x => u (x, physicalTime scale origin t)) i y| ≤ D)
    (hdiv : ∀ t ∈ Icc a b, ∀ y,
      |schwartzDriftDivergence (periodicLowCutoffTaylorCoefficients χ hχ hc scale M (F t) (center t)
        (fun x => u (x, physicalTime scale origin t))) y| ≤ E)
    (Dop : ℝ → Packet →L[ℝ] Packet)
    (hDop : ∀ t ∈ Icc a b, ∀ v ∈ packetFourierBand K, ∀ᵐ ξ ∂vol,
      (𝓕 (Dop t v) : Packet) ξ =
        ((ν * (-affineMetricDiffusionSymbol (euclideanPressureFrame (F t)) ξ) : ℝ) : ℂ) • (𝓕 v : Packet) ξ)
    (hformula : letI : CompleteSpace (packetFourierBand K) :=
        (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
      let P := (packetFourierBand K).starProjection
      let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
      ∀ t ∈ Icc a b, (A t).adjoint (z t) = Dop t (z t) + P (L
        (-(affinePhysicalLeray (affineFrameInverseTranspose (F t))).adjoint
            ((affineFramePacketStretch (F t) ((scale : ℝ)⁻¹ ^ 2 •
              (fderiv ℝ (periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
                (center t)).comp (F t).toContinuousLinearMap)).adjoint (L (P (z t)))) +
          (affinePhysicalLeray (affineFrameInverseTranspose (F t))).adjoint
            ((affineCompactBandDrift hK C (periodicLowCutoffTaylorCoefficients χ hχ hc scale M (F t) (center t)
              (fun x => u (x, physicalTime scale origin t)))).adjoint (L (P (z t))))))) :
    let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
    let w (t : ℝ) := L (z t)
    let G (t : ℝ) := affinePhysicalLeray (affineFrameInverseTranspose (F t))
    let clock := physicalTime scale origin
    let B := parabolicFrame (fun _ => scale) F
    let χS (x : Space) := χ (chart.symm x)
    let W := affineOneForm clock center B u
    let Vcut : Velocity := fun x => χS x.1 • W x
    let cutoffW (t : ℝ) (x : Space) := Vcut (x, t)
    let q (t : ℝ) := periodicLowCutoffTaylorCoefficients χ hχ hc scale M (F t) (center t)
      (fun x => u (x, clock t))
    let Fprime (t : ℝ) := (scale : ℝ)⁻¹ ^ 2 •
      (fderiv ℝ (periodicLowFrequencyVelocity M (fun x => u (x, clock t))) (center t)).comp
        (F t).toContinuousLinearMap
    let rem := periodicAffineLowCutoffNonDriftRemainder ν M scale origin F center χS u p
    let tail := periodicAffineLowCutoffNonDriftTail ν M scale origin F center χS u p
    letI : CompleteSpace (packetFourierBand K) :=
      (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    ∃ (U : ℝ → Packet) (Ψ Ψ' : V × ℝ → C³) (f : ℝ → 𝓢(V, C³)) (s : ℝ → Packet),
      ContinuousOn Ψ (univ ×ˢ Icc a b) ∧ ContinuousOn Ψ' (univ ×ˢ Icc a b) ∧
      (∀ t ∈ Icc a b, ∀ᵐ y ∂vol, U t y = complexAffineVelocity (Vcut (chart y, t))) ∧
      (∀ t ∈ Icc a b, (fun y => Ψ (y, t)) =ᵐ[vol] (w t : V → C³)) ∧
      (∀ t ∈ Icc a b, (fun y => Ψ' (y, t)) =ᵐ[vol] (L ((A t).adjoint (z t) - g t) : V → C³)) ∧
      (∀ t ∈ Icc a b, U t = (f t).toLp 2 vol ∧ RepresentsFourierSobolev 1 (U t) (s t)) ∧
      (∀ t ∈ Icc a b, RepresentsFourierSobolev 2 (U t) (schwartzOrderTwoCoordinate (f t))) ∧
      ContinuousOn (fun t => ⟪U t, w t⟫_ℝ) (Icc a b) ∧
      let leak := affineMetricLeakageFamilyTrace P C G
        (fun t => affineFramePacketStretch (F t) (Fprime t))
        (fun t => affineCompactBandDrift hK C (q t)) U s (fun (_ : Unit) t => w t) q ()
      let source (t : ℝ) := ∫ y : V,
        dotVelocity (complexPacketRealVelocity (Ψ (y, t))) (tail (chart y, t))
      ContinuousOn leak (Icc a b) ∧ ContinuousOn source (Icc a b) ∧
      ∀ r ∈ Ico a b,
        δ ≤ |∫ t in r..b, ⟪L (U t), g t⟫_ℝ| →
        (∃ φ : Packet, ‖φ‖ = 1 ∧ φ ∈ annularEuclideanSolenoidalBand K ∧
          δ / (2 * cap) ≤ |⟪U r, φ⟫_ℝ|) ∨
        δ / 4 ≤ |∫ t in r..b, leak t| ∨ δ / 4 ≤ |∫ t in r..b, source t| := by
  classical
  intro L w G clock B χS W Vcut cutoffW q Fprime rem tail
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P
  obtain ⟨U, Ψ, Ψ', f, s, hΨ, hΨ', hU, hrep, hrep', hrep1, hrep2, hcont,
    hleak, hsource, htrans⟩ :=
    hu.exists_periodicAffine_metricDrift_forcedNamedTransposition hK hν hM hab scale F center
      hclock hchart χ hχ hc A hA g hg z hz hband hterminal C hC hD hE hbound hdiv Dop hDop hformula
  refine ⟨U, Ψ, Ψ', f, s, hΨ, hΨ', hU, hrep, hrep', hrep1, hrep2, hcont, hleak, hsource, ?_⟩
  intro r hr hcharge
  let Vband := annularEuclideanSolenoidalBand K
  letI : CompleteSpace Vband := (isClosed_annularEuclideanSolenoidalBand hK.isClosed.measurableSet).completeSpace_coe
  letI : Vband.HasOrthogonalProjection := inferInstance
  have hwband : w r ∈ packetFourierBand K :=
    affinePhysicalLeray_mem_packetFourierBand _ K (hband r ⟨hr.1, hr.2.le⟩)
  have hLfixed : L (w r) = w r := affinePhysicalLeray_idempotent _ (z r)
  have hwV : w r ∈ Vband := mem_annularEuclideanSolenoidalBand.mpr ⟨hwband, hLfixed⟩
  have hPfixed : Vband.starProjection (w r) = w r := (Submodule.starProjection_eq_self_iff).2 hwV
  have hwcap : ‖w r‖ ≤ cap := by
    have h : ‖w r‖ ≤ ‖z r‖ := by
      simpa only [one_mul] using L.le_of_opNorm_le norm_affineEuclideanLeray_le_one (z r)
    exact h.trans (hzcap r ⟨hr.1, hr.2.le⟩)
  rcases charged_transposition_fixedPacket_or_two_works hδ hcap hcharge Vband.starProjection
      (U r) (w r) hPfixed hwcap (htrans r hr) with ⟨φ, hφ, hφfixed, hhit⟩ | hleak' | hsource'
  · exact Or.inl ⟨φ, hφ, (Submodule.starProjection_eq_self_iff).1 hφfixed, hhit⟩
  · exact Or.inr (Or.inl hleak')
  · exact Or.inr (Or.inr hsource')

end NavierStokes
