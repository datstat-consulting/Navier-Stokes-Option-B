import PeriodicAffineLeakageInteriorDefect
import OrthogonalComplementNorming
import FourierRadialEscape
import PeriodicAffineLeakageSupportedPackets
import FourierBandComplementSupport
import PeriodicAffineLeakageStateDefect
import OrthogonalComplementNorming
import PeriodicAffineLeakageDefectAlternatives
import AffineBandCommutatorDefect
import PeriodicAffineSolenoidalLeakageDetectorSplit
import AffineSolenoidalComplementDefect
import PeriodicAffineMetricLeakageDetectorSplit
import AffineSolenoidalDetectorPairing
import PeriodicAffineMetricLeakageTime
import AffineMetricLeakageTime
import PeriodicAffineCutoffRepresentedOrderOne
import PeriodicLowCutoffChartContinuity
import AffinePeriodicStoppedInputs
import AffineLerayTimeContinuity

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxRecDepth 4096
set_option maxHeartbeats 10000000 in
/-- Charged cutoff leakage produces solenoidal detector work or a unit
    low-frequency, high-frequency, or non-solenoidal norming packet. -/
theorem SolvesOn.periodicAffine_metricLeakage_solenoidal_or_interiorRadialPacket
    {K : Set V} (hK : IsCompact K) {low high : ℝ}
    (hannulus : K = {ξ : V | low ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ high}) {T ν M origin a b : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a < b)
    (scale : ℝˣ) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (C : Packet →L[ℝ] Packet) (U s z : ℝ → Packet)
    (hU : ∀ t ∈ Icc a b, ∀ᵐ y ∂vol, U t y = complexAffineVelocity
      (χ y • affineOneForm (physicalTime scale origin) center
        (parabolicFrame (fun _ => scale) F) u (chart y, t)))
    (hs : ∀ t ∈ Icc a b, RepresentsFourierSobolev 1 (U t) (s t))
    (hz : ContinuousOn z (Icc a b))
    (hC : ∀ v ∈ packetFourierBand K, RepresentsFourierSobolev 1 v (C v))
    (hzband : ∀ t ∈ Icc a b, z t ∈ packetFourierBand K)
    {M₀ B₀ W : ℝ} (hM₀ : 0 ≤ M₀) (hB₀ : 0 ≤ B₀) (hW : 0 ≤ W)
    (hρbound : ∀ t ∈ Icc a b, ∀ i y,
      |periodicLowCutoffTaylorCoefficients χ hχ hc scale M (F t) (center t)
        (fun x => u (x, physicalTime scale origin t)) i y| ≤ M₀)
    (hdivbound : ∀ t ∈ Icc a b, ∀ y,
      |schwartzDriftDivergence (periodicLowCutoffTaylorCoefficients χ hχ hc scale M (F t) (center t)
        (fun x => u (x, physicalTime scale origin t))) y| ≤ B₀)
    (hzbound : ∀ t ∈ Icc a b, ‖z t‖ ≤ W)
    {δ Z : ℝ} (hδ : 0 < δ) (hZ : 0 < Z) :
    letI : CompleteSpace (packetFourierBand K) :=
      (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    letI : CompleteSpace (annularEuclideanSolenoidalBand K) :=
      (isClosed_annularEuclideanSolenoidalBand hK.isClosed.measurableSet).completeSpace_coe
    let Q := (annularEuclideanSolenoidalBand K).starProjection
    let P := (packetFourierBand K).starProjection
    let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
    let G (t : ℝ) := affinePhysicalLeray (affineFrameInverseTranspose (F t))
    let S (t : ℝ) := affineFramePacketStretch (F t) ((scale : ℝ)⁻¹ ^ 2 •
      (fderiv ℝ (periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
        (center t)).comp (F t).toContinuousLinearMap)
    let q (t : ℝ) := periodicLowCutoffTaylorCoefficients χ hχ hc scale M (F t) (center t)
      (fun x => u (x, physicalTime scale origin t))
    let drift (t : ℝ) := affineCompactBandDrift hK C (q t)
    let w (t : ℝ) := L (z t)
    let wf (_ : Unit) (t : ℝ) := w t
    let leak := affineMetricLeakageFamilyTrace P C G S drift U s wf q ()
    let g := affineMetricOrderZeroLeakageDetector P G S drift wf ()
    let gp (t : ℝ) := Q (g t)
    let comm (t : ℝ) := ⟪P (physicalBesselSchwartzDrift 1 le_rfl (q t)
      (s t - C (P (U t)))), w t⟫_ℝ
    δ ≤ |∫ t in a..b, leak t| →
    (∀ t ∈ Icc a b, ‖g t‖ ≤ Z) →
    ContinuousOn g (Icc a b) ∧ ContinuousOn gp (Icc a b) ∧
      (∀ t, gp t ∈ annularEuclideanSolenoidalBand K ∧ ‖gp t‖ ≤ ‖g t‖) ∧ ContinuousOn comm (Icc a b) ∧
      let Zcomm := 1 + (((9 * (2 * Real.pi) * M₀) * ‖C‖ + B₀) * W)
      let threshold := min ((((δ / 4) / 2) / (Z * (b - a))) / 2) (((δ / 2) / (Zcomm * (b - a))) / 2)
      δ / 4 ≤ |∫ t in a..b, ⟪L (U t), gp t⟫_ℝ| ∨
      (∃ t ∈ Ioo a b, ∃ φ : Packet, ‖φ‖ = 1 ∧
        (φ ∈ packetFourierBand {ξ : V | ‖ξ‖ < low} ∨
         φ ∈ packetFourierBand {ξ : V | high < ‖ξ‖}) ∧
        threshold / 4 ≤ |⟪U t, φ⟫_ℝ|) ∨
      ∃ t ∈ Ioo a b, ∃ φ : Packet, ‖φ‖ = 1 ∧ L φ = 0 ∧
        (((δ / 4) / 2) / (Z * (b - a))) / 2 ≤ ⟪U t, φ⟫_ℝ := by
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  letI : CompleteSpace (annularEuclideanSolenoidalBand K) :=
    (isClosed_annularEuclideanSolenoidalBand hK.isClosed.measurableSet).completeSpace_coe
  intro Q P L G S q drift w wf leak g gp comm hcharge hgnorm
  obtain ⟨hgc, hgpc, hgm, hcomm, hsplit⟩ :=
    hu.periodicAffine_metricLeakage_solenoidal_or_interiorDefect hK hν hM hab scale F center hclock hchart
      χ hχ hc C U s z hU hs hz hC hzband hM₀ hB₀ hW hρbound hdivbound hzbound hδ hZ hcharge hgnorm
  refine ⟨hgc, hgpc, hgm, hcomm, ?_⟩
  intro Zcomm threshold
  have htime : 0 < b - a := sub_pos.mpr hab
  have hZcomm : 0 < Zcomm := by dsimp only [Zcomm]; positivity
  have hthreshold : 0 < threshold := by dsimp only [threshold]; positivity
  have hgradThreshold : 0 < (((δ / 4) / 2) / (Z * (b - a))) / 2 := by positivity
  rcases hsplit with hp | ⟨t, ht, hoff⟩ | ⟨t, ht, hnonSolenoidal⟩
  · exact Or.inl hp
  · have hP : P.adjoint = P := (packetFourierBand K).starProjection_isSymmetric.clm_adjoint_eq
    have hPidemp (x : Packet) : P (P x) = P x :=
      (Submodule.starProjection_eq_self_iff).2 ((packetFourierBand K).starProjection_apply_mem x)
    obtain ⟨φ, hφ, hφP, hpair⟩ :=
      exists_orthogonalComplement_norming_packet P hP hPidemp (U t) hthreshold hoff.le
    have hφsupport : φ ∈ packetFourierBand Kᶜ := by
      have h := packetFourierBand_projection_complement_support hK φ
      change (packetFourierBand K).starProjection φ = 0 at hφP
      simpa only [hφP, sub_zero] using h
    rw [hannulus] at hφsupport
    obtain ⟨ψ, hψ, hψregion, hψcharge⟩ :=
      exists_annularComplement_charged_packet low high (U t) φ hthreshold hφ hφsupport
        (hpair.trans (le_abs_self _))
    exact Or.inr (Or.inl ⟨t, ht, ψ, hψ, hψregion, hψcharge⟩)
  · have hL : L.adjoint = L := affineEuclideanLeray_selfAdjoint
    have hLidemp (x : Packet) : L (L x) = L x :=
      affinePhysicalLeray_idempotent (ContinuousLinearEquiv.refl ℂ C³) x
    obtain ⟨φ, hφ, hφL, hpair⟩ :=
      exists_orthogonalComplement_norming_packet L hL hLidemp (U t) hgradThreshold hnonSolenoidal.le
    exact Or.inr (Or.inr ⟨t, ht, φ, hφ, hφL, hpair⟩)

end NavierStokes
