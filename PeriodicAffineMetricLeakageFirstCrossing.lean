import PeriodicAffineCommutatorFirstCrossing
import PeriodicAffineSolenoidalLeakageDetectorSplit
import PeriodicAffineCutoffResetEvacuation

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ
local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
/-- On the fixed physical class, charged metric leakage has either
    solenoidal detector work, complementary cutoff work,
    or an earlier frequency crossing in a common padded annulus. -/
theorem SolvesOn.exists_periodicAffine_metricLeakage_firstCrossing
    {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν)
    {K : Set V} (hK : IsCompact K) (hKzero : (0 : V) ∉ K)
    {M : ℝ} (hM : 1 ≤ M) (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (C : Packet →L[ℝ] Packet)
    (hC : ∀ v ∈ packetFourierBand K, RepresentsFourierSobolev 1 v (C v))
    {δ E cap energy horizon : ℝ} (hδ : 0 < δ)
    (hcap : 0 ≤ cap) (henergy : 0 ≤ energy) (hhorizon : 0 ≤ horizon)
    {reset : ℝ} (hregReset : reset ∈ Ico 0 T) (hE : 0 ≤ E) :
    ∃ (J : Set V) (low high threshold Λ : ℝ), IsCompact J ∧ K ⊆ J ∧
      0 < low ∧ low ≤ high ∧ J ⊆ {ξ : V | low ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ high} ∧
      0 < threshold ∧ 1 ≤ Λ ∧
    letI : CompleteSpace (packetFourierBand K) :=
      (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    letI : CompleteSpace (annularEuclideanSolenoidalBand K) :=
      (isClosed_annularEuclideanSolenoidalBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    let Q := (annularEuclideanSolenoidalBand K).starProjection
    let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
    ∀ a b : ℝ, a < b → b - a ≤ horizon →
    ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) → ∀ origin : ℝ,
    ∀ (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space),
      MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T) →
      physicalTime scale origin a = reset →
      SolvesAffineChartOn
        (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
        ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b) →
      (∀ t ∈ Icc a b, ‖(F t).toContinuousLinearMap‖ ≤ E ∧
        ‖(F t).symm.toContinuousLinearMap‖ ≤ E) →
    ∀ (U s z : ℝ → Packet),
      (∀ t ∈ Icc a b, ∀ᵐ y ∂(volume : Measure V),
        U t y = complexAffineVelocity (χ y • affineOneForm (physicalTime scale origin) center
          (parabolicFrame (fun _ => scale) F) u (chart y, t))) →
      (∀ t ∈ Icc a b, RepresentsFourierSobolev 1 (U t) (s t)) →
      ContinuousOn z (Icc a b) →
      (∀ t ∈ Icc a b, L (z t) ∈ packetFourierBand K ∧ ‖L (z t)‖ ≤ cap) →
    let ρ (t : ℝ) := periodicLowCutoffTaylorCoefficients χ hχ hc scale M (F t) (center t)
      (fun x => u (x, physicalTime scale origin t))
    let G (t : ℝ) := affinePhysicalLeray (affineFrameInverseTranspose (F t))
    let S (t : ℝ) := affineFramePacketStretch (F t) ((scale : ℝ)⁻¹ ^ 2 •
      (fderiv ℝ (periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
        (center t)).comp (F t).toContinuousLinearMap)
    let drift (t : ℝ) := affineCompactBandDrift hK C (ρ t)
    let w (t : ℝ) := L (z t)
    let wf (_ : Unit) (t : ℝ) := w t
    let leak := affineMetricLeakageFamilyTrace P C G S drift U s wf ρ ()
    let g := affineMetricOrderZeroLeakageDetector P G S drift wf ()
    let gp (t : ℝ) := Q (g t)
    ∀ {R B : ℝ}, 0 ≤ R → 0 ≤ B →
      (∀ t ∈ Icc a b, ∀ i x, |ρ t i x| ≤ R) →
      (∀ t ∈ Icc a b, ∀ x, |schwartzDriftDivergence (ρ t) x| ≤ B) →
    (∀ t ∈ Icc a b, ‖U t - P (U t)‖ ≤ energy) →
    δ ≤ |∫ t in a..b, leak t| →
      δ / 4 ≤ |∫ t in a..b, ⟪L (U t), gp t⟫_ℝ| ∨
      δ / 4 ≤ |∫ t in a..b, ⟪U t, g t - gp t⟫_ℝ| ∨
      ∃ t ∈ Ioo a b, ∃ ψ : Packet, ‖ψ‖ = 1 ∧ ψ ∈ packetFourierBand (J ∩ Kᶜ) ∧
        |⟪U t, ψ⟫_ℝ| = threshold ∧ ∀ q ∈ Ico a t, |⟪U q, ψ⟫_ℝ| < threshold := by
  obtain ⟨J, low, high, threshold, hJ, hKJ, hlow, horder, hband, hthreshold, hselect⟩ :=
    hu.exists_periodicAffine_commutator_firstCrossing hν hK hKzero M χ hχ hc C hC
      (E := E) (by positivity : 0 < δ / 2) hcap henergy hhorizon
  obtain ⟨Λ, hΛ, hreset⟩ := hu.exists_periodicAffine_cutoff_reset_below_frontier
    (detectorBound := 1) hregReset hE zero_le_one hthreshold χ hχ.continuous hc
  refine ⟨J, low, high, threshold, Λ, hJ, hKJ, hlow, horder, hband, hthreshold, hΛ, ?_⟩
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  letI : CompleteSpace (annularEuclideanSolenoidalBand K) :=
    (isClosed_annularEuclideanSolenoidalBand hK.isClosed.measurableSet).completeSpace_coe
  intro P Q L a b hab hlen scale hscale origin F center hclock hresetTime hchart hF U s z hU hs hz hw
    ρ G S drift w wf leak g gp R B hR hB hρ hdiv henergyU hcharge
  obtain ⟨_, _, _, hcomm, hsplit⟩ :=
    hu.periodicAffine_metricLeakage_solenoidalDetector_split hK hν hM hab.le scale F center hclock hchart
      χ hχ hc C U s z hU hs hz hcharge
  rcases hsplit with hprojected | hcomplement | hcommCharge
  · exact Or.inl hprojected
  · exact Or.inr (Or.inl hcomplement)
  · right
    right
    have hUrep (t : ℝ) (ht : t ∈ Icc a b) : ∀ᵐ y ∂(volume : Measure V),
        U t y = complexAffineVelocity (χ (chart.symm (chart y)) •
          affineOneForm (physicalTime scale origin) center
            (parabolicFrame (fun _ => scale) F) u (chart y, t)) := by
      simpa only [chart.symm_apply_apply] using hU t ht
    have hUc := hu.continuousOn_periodicAffine_cutoff_L2 scale F center hclock hchart
      χ hχ.continuous hc U hUrep
    have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
    have hsmall : ∀ ψ ∈ packetFourierBand (J ∩ Kᶜ), ‖ψ‖ = 1 → |⟪U a, ψ⟫_ℝ| < threshold :=
      fun ψ _ hψ => hreset scale hscale (physicalTime scale origin) center F a
        hresetTime (hF a ha).1 (U a) (hU a ha) ψ hψ.le
    exact hselect a b hab hlen scale (hΛ.trans hscale) origin F center hclock hF U s w hs hw hR hB hρ hdiv
      hcomm henergyU hcommCharge hUc threshold le_rfl hsmall

end NavierStokes
