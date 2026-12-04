import PeriodicAffineNamedMetricLeakageWorkBound
import PeriodicAffineShellWorkFamilyBound
import FamilyWindowPairedParentResidual
import PeriodicAffineMetricLeakageFamilyContinuity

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

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
/-- On one regular cutoff chart, preselected shell and metric-leakage
    registries resolve every subwindow parent-or-residual alternative in the adjoint family. -/
theorem SolvesOn.exists_periodicAffine_pairedWindow_parent_or_residual_family_registries
    {ι : Type*} {K : Set V} (hK : IsCompact K) {T ν M origin a b frontier : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a < b) (hfrontier : 0 < frontier)
    (scale : ℝˣ) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (C : Packet →L[ℝ] Packet) (U s : ℝ → Packet) (z : ι → ℝ → Packet)
    (hU : ∀ t ∈ Icc a b, ∀ᵐ y ∂vol, U t y = complexAffineVelocity
      (χ y • affineOneForm (physicalTime scale origin) center
        (parabolicFrame (fun _ => scale) F) u (chart y, t)))
    (hs : ∀ t ∈ Icc a b, RepresentsFourierSobolev 1 (U t) (s t))
    {D Z : ℝ} (hcoeff : ∀ t ∈ Icc a b, ∀ i y,
      |periodicLowCutoffTaylorCoefficients χ hχ hc scale M (F t) (center t)
        (fun x => u (x, physicalTime scale origin t)) i y| ≤ D)
    (hz : ∀ i, ContinuousOn (z i) (Icc a b))
    (hzbound : ∀ i t, t ∈ Icc a b → ‖z i t‖ ≤ Z)
    (Ψ : ι → V × ℝ → C³)
    (hrep : ∀ i t, t ∈ Icc a b → (fun y => Ψ i (y, t)) =ᵐ[vol]
      (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) (z i t) : V → C³))
    (parent : ι → ℝ → ℝ → Prop) :
    letI : CompleteSpace (packetFourierBand K) :=
      (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
    let G (t : ℝ) := affinePhysicalLeray (affineFrameInverseTranspose (F t))
    let S (t : ℝ) := affineFramePacketStretch (F t) ((scale : ℝ)⁻¹ ^ 2 •
      (fderiv ℝ (periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
        (center t)).comp (F t).toContinuousLinearMap)
    let q (t : ℝ) := periodicLowCutoffTaylorCoefficients χ hχ hc scale M (F t) (center t)
      (fun x => u (x, physicalTime scale origin t))
    let drift (t : ℝ) := affineCompactBandDrift hK C (q t)
    let w (i : ι) (t : ℝ) := L (z i t)
    let χS (x : Space) := χ (chart.symm x)
    let shell (i : ι) (t : ℝ) := ∫ y : V,
      dotVelocity (complexPacketRealVelocity (Ψ i (y, t)))
        (periodicAffineLowCutoffShellSource ν M scale origin F center χS u p (chart y, t))
    let leak := affineMetricLeakageFamilyTrace P C G S drift U s w q
    ∃ (shellLabels leakLabels : Finset ι)
      (shellAnchors : shellLabels → Finset ℝ) (shellRecords : shellLabels → Finset (ℝ × ℝ))
      (leakAnchors : leakLabels → Finset ℝ) (leakRecords : leakLabels → Finset (ℝ × ℝ)),
      ∀ j r t, r ∈ Icc a b → t ∈ Icc r b → r < t →
        (parent j r t ∨ frontier / 4 ≤ |∫ q in r..t, shell j q + leak j q|) →
        parent j r t ∨
          (∃ i : shellLabels, ∃ s ∈ shellAnchors i, ∃ q ∈ Ioo r t, (s, q) ∈ shellRecords i ∧
            (frontier / 64 ≤ |∫ v in r..q, shell i v|) ∧
            frontier / 64 ≤ |∫ v in r..q, shell j v|) ∨
          (∃ i : leakLabels, ∃ s ∈ leakAnchors i, ∃ q ∈ Ioo r t, (s, q) ∈ leakRecords i ∧
            (frontier / 64 ≤ |∫ v in r..q, leak i v|) ∧
            frontier / 64 ≤ |∫ v in r..q, leak j v|) := by
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P L G S q drift w χS shell leak
  have hw (i : ι) : ContinuousOn (w i) (Icc a b) := L.continuous.comp_continuousOn (hz i)
  have hwbound (i : ι) (t : ℝ) (ht : t ∈ Icc a b) : ‖w i t‖ ≤ Z := by
    have hL : ‖w i t‖ ≤ ‖z i t‖ := by
      simpa only [one_mul] using L.le_of_opNorm_le norm_affineEuclideanLeray_le_one (z i t)
    exact hL.trans (hzbound i t ht)
  obtain ⟨Bs, hBs, hshell, hsb⟩ := hu.exists_periodicAffine_shellWork_family_bound hν hM hab.le
    scale F center hclock hchart χ hχ hc w Ψ hw hwbound hrep
  obtain ⟨Bl, hBl, hleak, hlb⟩ := hu.exists_periodicAffine_namedMetricLeakage_family_work_bound hK hν hM hab.le
    scale F center hclock hchart χ hχ hc C U s z hU hs hcoeff hz hzbound
  let B := max Bs Bl
  have hB : 0 ≤ B := hBs.trans (le_max_left _ _)
  have hsb' : ∀ i t, t ∈ Icc a b → ‖shell i t‖ ≤ B := fun i t ht => (hsb i t ht).trans (le_max_left _ _)
  have hlb' : ∀ i t, t ∈ Icc a b → ‖leak i t‖ ≤ B := fun i t ht => (hlb i t ht).trans (le_max_right _ _)
  exact exists_paired_family_registries_for_window_parent_or_residual hab.le hfrontier hB parent shell leak
    hshell hleak hsb' hlb'

end NavierStokes
