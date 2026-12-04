import AffineMetricLeakageBufferedAbsorption
import PeriodicAffineHeatFloorCellWidthMetricCoefficients
import PeriodicRecordedAffineAnnularFactoredForces
import PeriodicRecurrentAnnularBufferedDefects
import AffineEuclideanLerayOrthogonal

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace SchwartzMap Topology

namespace NavierStokes
namespace RecurrentBlockBandExit.RegeneratedRetest

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3600000 in
/-- The seeded physical prefix absorbs the exact metric leakage of the
    fixed-width adjoint work balance. The state and the drift coefficients
    can use distinct profiles and widths. -/
theorem exists_abs_periodicTerminalAnnular_cutoff_metricLeakage_lt_of_maskPrefix_of_driftCutoff
    {T ν terminal : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    (hν : 0 ≤ ν) (hTerminal : 0 ≤ terminal)
    {K : Set V} (hK : IsCompact K) {rad gap W Wdrift Ohi E ratio M₁ Z H δ : ℝ}
    (hRad : 0 < rad) (hKrad : ∀ ξ ∈ K, rad ≤ ‖ξ‖) (hGap : 0 < gap)
    (hW : 0 < W) (hWdrift : 0 < Wdrift) (hOhi : 1 ≤ Ohi) (hE : 0 ≤ E) (hRatio : 0 ≤ ratio) (hM₁ : 0 ≤ M₁)
    (hZ : 0 ≤ Z) (hδ : 0 < δ)
    {χ₀ : Space → ℝ} (hχ₀ : ContDiff ℝ ∞ χ₀) (hχ₀c : HasCompactSupport χ₀)
    {ζ₀ : Space → ℝ} (hζ₀ : ContDiff ℝ ∞ ζ₀) (hζ₀c : HasCompactSupport ζ₀)
    (hζ₀one : ∀ x, |ζ₀ x| ≤ 1)
    (C : Packet →L[ℝ] Packet)
    (hC : ∀ v ∈ packetFourierBand K, RepresentsFourierSobolev 1 v (C v)) :
    ∃ Λ ≥ (1 : ℝ),
    ∀ {r s root B floor charge detector testConstant aboveTestConstant ledger payment : ℝ}
    {seeds : Finset WaveVector}
    {original : RecurrentBlockBandExit hu r s root B floor charge detector testConstant aboveTestConstant seeds}
    {regs : original.RegeneratedInputRegistries ledger payment} {basePoint : Space}
    {ret : RegeneratedRetest regs basePoint} {active : Finset FloorTaylorEvent},
    ret.SeedEnergyBound terminal → active ⊆ ret.events → 0 ≤ r → s < T →
    ∀ {q : ℝ}, q ∈ Ioo r s →
    (∀ t ∈ Icc r q, root * (ret.localizedMaskEnergy active t + ν * ret.localizedMaskDissipation active t) ≤ terminal / 4) →
    ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) → (scale : ℝ) ≤ ratio * root →
    ∀ {M : ℝ}, 1 ≤ M → M ≤ M₁ * (scale : ℝ) ^ (5 / 9 : ℝ) →
    ∀ (O : Finset WaveVector), O ⊆ seeds → (0 : WaveVector) ∉ O → (∀ n, -n ∈ O ↔ n ∈ O) →
    (∀ k ∈ O, frequencyMagnitude k ≤ Ohi * (scale : ℝ)) →
    ∀ {a b origin : ℝ},
    let J := Icc a b
    let clock := physicalTime scale origin
    MapsTo clock J (Icc r q) →
    ∀ (F : ℝ → Space ≃L[ℝ] Space) (center corner : ℝ → Space),
    (∀ t ∈ J, ‖(F t).toContinuousLinearMap‖ ≤ E ∧ ‖(F t).symm.toContinuousLinearMap‖ ≤ E) →
    (∀ t ∈ J, LinearMap.det (F t).toLinearEquiv.toLinearMap = 1) →
    (∀ t ∈ J, ∀ k ∈ O, ∀ ξ ∉ K, gap ≤ ‖ξ -
      (periodicAffineEuclideanLinearPart (scale : ℝ) (F t)).adjoint (euclideanWaveVector k)‖) →
    let χ := scaledCutoff ((scale : ℝ) / W) χ₀
    (∀ t ∈ J, tsupport χ ⊆ affinePosition (scale : ℝ) (center t) (F t) ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner t i) (corner t i + 1)}) →
    let χV : V → ℝ := χ ∘ chart
    let ζV : V → ℝ := scaledCutoff ((scale : ℝ) / Wdrift) ζ₀ ∘ chart
    ∀ (hζV : ContDiff ℝ ∞ ζV) (hζVc : HasCompactSupport ζV),
    ∀ (U z s₁ : ℝ → Packet),
    let B := parabolicFrame (fun _ => scale) F
    let v := affineOneForm clock center B (periodicTerminalAnnularForward O u)
    (∀ t ∈ J, ∀ᵐ y ∂(volume : Measure V), U t y = complexAffineVelocity (χV y • v (chart y, t))) →
    (∀ t ∈ J, z t ∈ packetFourierBand K ∧ ‖z t‖ ≤ Z) →
    (∀ t ∈ J, RepresentsFourierSobolev 1 (U t) (s₁ t)) →
    letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    let w (t : ℝ) := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) (z t)
    let G (t : ℝ) := affinePhysicalLeray (affineFrameInverseTranspose (F t))
    let ρ (t : ℝ) := periodicLowCutoffTaylorCoefficients ζV hζV hζVc scale M (F t) (center t)
      (fun x => u (x, clock t))
    let S (t : ℝ) := affineFramePacketStretch (F t) ((scale : ℝ)⁻¹ ^ 2 •
      (fderiv ℝ (periodicLowFrequencyVelocity M (fun x => u (x, clock t))) (center t)).comp (F t).toContinuousLinearMap)
    let D (t : ℝ) := affineCompactBandDrift hK C (ρ t)
    let leak := affineMetricLeakageFamilyTrace P C G S D U s₁ (fun (_ : Unit) => w) ρ ()
    ContinuousOn leak J → ∀ a₁ ∈ J, b - a₁ ≤ H → |∫ t in a₁..b, leak t| < δ := by
  obtain ⟨Co, hCo, Cl, hCl, hDef⟩ := exists_bufferedAnnularCutoff_defect_caps_of_maskPrefix (hu := hu)
    hν hTerminal hK hRad hKrad hGap hW hOhi hE hRatio hχ₀ hχ₀c
  obtain ⟨G₀, hG₀, S₀, hS₀, T₀, hT₀, M₀, hM₀, B₀, hB₀, hCoeff⟩ :=
    hu.exists_periodicAffine_heatFloor_cellWidth_metric_coefficients hν hE hM₁ hWdrift ζ₀ hζ₀ hζ₀c hζ₀one hK C
  obtain ⟨Λ, hΛ, hSmall⟩ := exists_affineMetricLeakageFamilyTrace_small_of_buffered_band (ι := Unit) (H := H)
    hK C hC hG₀ hS₀ hT₀ hM₀ hB₀ hCo hCl hZ hδ
  refine ⟨Λ, hΛ, ?_⟩
  intro r s root budget floor charge detector testConstant aboveTestConstant ledger payment seeds original regs basePoint
    ret active hSeed hActive hr hs q hq hPrefix scale hScale hCompare M hM hMScale O hSeedO hOzero hOsym hOCap
    a b origin J clock hClock F center corner hFrame hDet hGap' χ hCell χV ζV hζV hζVc
    U z s₁ B v hU hz hSob
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P w G ρ S D leak hLeak a₁ ha₁ hLen
  have hScale₁ : 1 ≤ (scale : ℝ) := hΛ.trans hScale
  have hPhys (t : ℝ) (ht : t ∈ J) : clock t ∈ Ico 0 T :=
    ⟨hr.trans (hClock ht).1, ((hClock ht).2.trans_lt hq.2).trans hs⟩
  have hU' (t : ℝ) (ht : t ∈ J) : ∀ᵐ y ∂(volume : Measure V), U t y =
      complexAffineVelocity (χ (chart y) • ((scale : ℝ)⁻¹ •
        spatialTranspose (F t).toContinuousLinearMap (periodicTerminalAnnularVelocity O
          (fun x => u (x, clock t)) (affinePosition (scale : ℝ) (center t) (F t) (chart y))))) := by
    filter_upwards [hU t ht] with y hy
    rw [hy]
    dsimp only [χV, Function.comp_apply, v, B]
    rw [parabolicOneForm_eq] <;> rfl
  have hDef' := hDef (ret := ret) (active := active) hSeed hActive hr hs hq hPrefix hScale₁ hCompare
    O hSeedO hOzero hOsym hOCap clock hClock F center corner hFrame hDet hGap' hCell U hU'
  have hCoeff' (t : ℝ) (ht : t ∈ J) := hCoeff (clock t) (hPhys t ht) scale hScale₁ M hM hMScale
    (F t) (hFrame t ht).1 (hFrame t ht).2 (center t) hζV hζVc
  have hw (t : ℝ) (ht : t ∈ J) : w t ∈ packetFourierBand K ∧ ‖w t‖ ≤ Z := by
    refine ⟨affinePhysicalLeray_mem_packetFourierBand _ K (hz t ht).1, ?_⟩
    have h := (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)).le_of_opNorm_le
      norm_affineEuclideanLeray_le_one (z t)
    exact (by simpa only [one_mul] using h : ‖w t‖ ≤ ‖z t‖).trans (hz t ht).2
  have hSub : Icc a₁ b ⊆ J := Icc_subset_Icc_left ha₁.1
  exact hSmall (scale : ℝ) hScale a₁ b ha₁.2 hLen G S D U s₁
    (fun _ => w) ρ (fun t ht => (hCoeff' t (hSub ht)).1)
    (fun t ht => (hCoeff' t (hSub ht)).2.1) (fun t ht => (hCoeff' t (hSub ht)).2.2.1)
    (fun t ht => (hCoeff' t (hSub ht)).2.2.2.1) (fun t ht => (hCoeff' t (hSub ht)).2.2.2.2)
    (fun t ht => hSob t (hSub ht)) (fun _ t ht => hw t (hSub ht))
    (fun t ht => (hDef' t (hSub ht)).1) (fun t ht => (hDef' t (hSub ht)).2)
    (fun _ => hLeak.mono hSub) ()

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3600000 in
/-- The seeded physical prefix absorbs the exact metric leakage of the
    cell-width adjoint work balance on every last-lower subinterval. -/
theorem exists_abs_periodicTerminalAnnular_cutoff_metricLeakage_lt_of_maskPrefix
    {T ν terminal : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    (hν : 0 ≤ ν) (hTerminal : 0 ≤ terminal)
    {K : Set V} (hK : IsCompact K) {rad gap W Ohi E ratio M₁ Z H δ : ℝ}
    (hRad : 0 < rad) (hKrad : ∀ ξ ∈ K, rad ≤ ‖ξ‖) (hGap : 0 < gap)
    (hW : 0 < W) (hOhi : 1 ≤ Ohi) (hE : 0 ≤ E) (hRatio : 0 ≤ ratio) (hM₁ : 0 ≤ M₁)
    (hZ : 0 ≤ Z) (hδ : 0 < δ)
    {χ₀ : Space → ℝ} (hχ₀ : ContDiff ℝ ∞ χ₀) (hχ₀c : HasCompactSupport χ₀)
    (hχ₀one : ∀ x, |χ₀ x| ≤ 1)
    (C : Packet →L[ℝ] Packet)
    (hC : ∀ v ∈ packetFourierBand K, RepresentsFourierSobolev 1 v (C v)) :
    ∃ Λ ≥ (1 : ℝ),
    ∀ {r s root B floor charge detector testConstant aboveTestConstant ledger payment : ℝ}
    {seeds : Finset WaveVector}
    {original : RecurrentBlockBandExit hu r s root B floor charge detector testConstant aboveTestConstant seeds}
    {regs : original.RegeneratedInputRegistries ledger payment} {basePoint : Space}
    {ret : RegeneratedRetest regs basePoint} {active : Finset FloorTaylorEvent},
    ret.SeedEnergyBound terminal → active ⊆ ret.events → 0 ≤ r → s < T →
    ∀ {q : ℝ}, q ∈ Ioo r s →
    (∀ t ∈ Icc r q, root * (ret.localizedMaskEnergy active t + ν * ret.localizedMaskDissipation active t) ≤ terminal / 4) →
    ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) → (scale : ℝ) ≤ ratio * root →
    ∀ {M : ℝ}, 1 ≤ M → M ≤ M₁ * (scale : ℝ) ^ (5 / 9 : ℝ) →
    ∀ (O : Finset WaveVector), O ⊆ seeds → (0 : WaveVector) ∉ O → (∀ n, -n ∈ O ↔ n ∈ O) →
    (∀ k ∈ O, frequencyMagnitude k ≤ Ohi * (scale : ℝ)) →
    ∀ {a b origin : ℝ},
    let J := Icc a b
    let clock := physicalTime scale origin
    MapsTo clock J (Icc r q) →
    ∀ (F : ℝ → Space ≃L[ℝ] Space) (center corner : ℝ → Space),
    (∀ t ∈ J, ‖(F t).toContinuousLinearMap‖ ≤ E ∧ ‖(F t).symm.toContinuousLinearMap‖ ≤ E) →
    (∀ t ∈ J, LinearMap.det (F t).toLinearEquiv.toLinearMap = 1) →
    (∀ t ∈ J, ∀ k ∈ O, ∀ ξ ∉ K, gap ≤ ‖ξ -
      (periodicAffineEuclideanLinearPart (scale : ℝ) (F t)).adjoint (euclideanWaveVector k)‖) →
    let χ := scaledCutoff ((scale : ℝ) / W) χ₀
    (∀ t ∈ J, tsupport χ ⊆ affinePosition (scale : ℝ) (center t) (F t) ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner t i) (corner t i + 1)}) →
    let χV : V → ℝ := χ ∘ chart
    ∀ (hχV : ContDiff ℝ ∞ χV) (hχVc : HasCompactSupport χV),
    ∀ (U z s₁ : ℝ → Packet),
    let B := parabolicFrame (fun _ => scale) F
    let v := affineOneForm clock center B (periodicTerminalAnnularForward O u)
    (∀ t ∈ J, ∀ᵐ y ∂(volume : Measure V), U t y = complexAffineVelocity (χV y • v (chart y, t))) →
    (∀ t ∈ J, z t ∈ packetFourierBand K ∧ ‖z t‖ ≤ Z) →
    (∀ t ∈ J, RepresentsFourierSobolev 1 (U t) (s₁ t)) →
    letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    let w (t : ℝ) := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) (z t)
    let G (t : ℝ) := affinePhysicalLeray (affineFrameInverseTranspose (F t))
    let ρ (t : ℝ) := periodicLowCutoffTaylorCoefficients χV hχV hχVc scale M (F t) (center t)
      (fun x => u (x, clock t))
    let S (t : ℝ) := affineFramePacketStretch (F t) ((scale : ℝ)⁻¹ ^ 2 •
      (fderiv ℝ (periodicLowFrequencyVelocity M (fun x => u (x, clock t))) (center t)).comp (F t).toContinuousLinearMap)
    let D (t : ℝ) := affineCompactBandDrift hK C (ρ t)
    let leak := affineMetricLeakageFamilyTrace P C G S D U s₁ (fun (_ : Unit) => w) ρ ()
    ContinuousOn leak J → ∀ a₁ ∈ J, b - a₁ ≤ H → |∫ t in a₁..b, leak t| < δ := by
  exact exists_abs_periodicTerminalAnnular_cutoff_metricLeakage_lt_of_maskPrefix_of_driftCutoff (hu := hu) (H := H)
    hν hTerminal hK hRad hKrad hGap hW hW hOhi hE hRatio hM₁ hZ hδ
    hχ₀ hχ₀c hχ₀ hχ₀c hχ₀one C hC

#print axioms exists_abs_periodicTerminalAnnular_cutoff_metricLeakage_lt_of_maskPrefix_of_driftCutoff
#print axioms exists_abs_periodicTerminalAnnular_cutoff_metricLeakage_lt_of_maskPrefix

end RecurrentBlockBandExit.RegeneratedRetest
end NavierStokes
