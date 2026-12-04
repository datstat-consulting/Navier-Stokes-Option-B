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
/-- Charged cutoff leakage produces solenoidal detector work in the
    pressure-free balance, complementary work, or order-one commutator work. -/
theorem SolvesOn.periodicAffine_metricLeakage_solenoidalDetector_split
    {K : Set V} (hK : IsCompact K) {T ν M origin a b : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a ≤ b)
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
    {δ : ℝ} :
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
    ContinuousOn g (Icc a b) ∧ ContinuousOn gp (Icc a b) ∧
      (∀ t, gp t ∈ annularEuclideanSolenoidalBand K ∧ ‖gp t‖ ≤ ‖g t‖) ∧ ContinuousOn comm (Icc a b) ∧
      (δ / 4 ≤ |∫ t in a..b, ⟪L (U t), gp t⟫_ℝ| ∨
       δ / 4 ≤ |∫ t in a..b, ⟪U t, g t - gp t⟫_ℝ| ∨
       δ / 2 ≤ |∫ t in a..b, comm t|) := by
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  let W := annularEuclideanSolenoidalBand K
  letI : CompleteSpace W := (isClosed_annularEuclideanSolenoidalBand hK.isClosed.measurableSet).completeSpace_coe
  letI : W.HasOrthogonalProjection := inferInstance
  intro Q P L G S q drift w wf leak g gp comm hcharge
  obtain ⟨hgc, hgpc, hgm, hcomm, hsplit⟩ :=
    hu.periodicAffine_metricLeakage_projectedDetector_split hK hν hM hab scale F center hclock hchart
      χ hχ hc C U s z hU hs hz W hcharge
  refine ⟨hgc, hgpc, hgm, hcomm, ?_⟩
  rcases hsplit with hp | hc | hr
  · left
    have hpair : (∫ t in a..b, ⟪L (U t), gp t⟫_ℝ) =
        ∫ t in a..b, ⟪U t, gp t⟫_ℝ :=
      affineSolenoidalProjectedDetector_work_pairing hK hab U g
    rw [hpair]
    exact hp
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr hr)

end NavierStokes
