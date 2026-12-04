import AffineMetricLeakageScaleAbsorption
import PeriodicAffineHeatFloorMetricCoefficients
import PeriodicAffineCutoffCellState
import PeriodicRecurrentResetThreshold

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

/-- The cutoff at the top of the admissible absorption range is at
    least one and retains the heat-input floor with its buffer. -/
theorem heatFloor_absorption_cutoff_bounds {scale : ℝ} (hscale : 1 ≤ scale) :
    1 ≤ scale ^ (5 / 9 : ℝ) ∧
    4 * RecurrentBlockBandExit.heatInputFloor scale ≤ scale ^ (5 / 9 : ℝ) := by
  have hroot : Real.sqrt scale ≤ scale ^ (5 / 9 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hscale (by norm_num)
  refine ⟨Real.one_le_rpow hscale (by norm_num), ?_⟩
  apply le_trans _ hroot
  dsimp only [RecurrentBlockBandExit.heatInputFloor]
  linarith [Real.sqrt_nonneg scale]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 9000000 in
/-- On bounded normalized windows the physical metric leakage is below
    a fixed tolerance at large scale. The choice of scale precedes the
    chart, cell corner, time window, and bounded annular tests. -/
theorem SolvesOn.exists_periodicAffine_heatFloor_leakage_small
    {ι : Type*} {T ν E D R K₀ Z H δ : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hR : 0 ≤ R) (hK₀ : 0 ≤ K₀) (hZ : 0 ≤ Z) (hH : 0 ≤ H) (hδ : 0 < δ)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hχ₁ : ∀ x, |χ x| ≤ 1)
    (hχ' : ∀ i : Fin 3, ∀ x, |fderiv ℝ χ x (EuclideanSpace.basisFun (Fin 3) ℝ i)| ≤ K₀)
    (hsupp : tsupport χ ⊆ Metric.closedBall 0 R)
    {K : Set V} (hK : IsCompact K) (C : Packet →L[ℝ] Packet)
    (hC : ∀ v ∈ packetFourierBand K, RepresentsFourierSobolev 1 v (C v)) :
    ∃ Λ ≥ (1 : ℝ), ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) →
    ∀ M ≥ (1 : ℝ), M ≤ D * (scale : ℝ) ^ (5 / 9 : ℝ) →
    ∀ origin a b : ℝ, a ≤ b → b - a ≤ H →
    ∀ (F : ℝ → Space ≃L[ℝ] Space) (center corner : ℝ → Space),
      MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T) →
      (∀ t ∈ Icc a b, ‖(F t).toContinuousLinearMap‖ ≤ E ∧
        ‖(F t).symm.toContinuousLinearMap‖ ≤ E) →
      (∀ t ∈ Icc a b, LinearMap.det (F t).toLinearEquiv.toLinearMap = 1) →
      (∀ t ∈ Icc a b, tsupport (fun x : Space => χ (chart.symm x)) ⊆
        affinePosition (scale : ℝ) (center t) (F t) ⁻¹' periodicCell (corner t)) →
    ∀ (U s : ℝ → Packet) (w : ι → ℝ → Packet),
      (∀ t ∈ Icc a b, ∀ᵐ y ∂vol, U t y = complexAffineVelocity
        (χ y • affineOneForm (physicalTime scale origin) center (parabolicFrame (fun _ => scale) F)
          u (chart y, t))) →
      (∀ t ∈ Icc a b, RepresentsFourierSobolev 1 (U t) (s t)) →
      (∀ i t, t ∈ Icc a b → w i t ∈ packetFourierBand K ∧ ‖w i t‖ ≤ Z) →
    letI : CompleteSpace (packetFourierBand K) :=
      (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    let G (t : ℝ) := affinePhysicalLeray (affineFrameInverseTranspose (F t))
    let S (t : ℝ) := affineFramePacketStretch (F t) ((scale : ℝ)⁻¹ ^ 2 •
      (fderiv ℝ (periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
        (center t)).comp (F t).toContinuousLinearMap)
    let ρ (t : ℝ) := periodicLowCutoffTaylorCoefficients χ hχ hc scale M (F t) (center t)
      (fun x => u (x, physicalTime scale origin t))
    let drift (t : ℝ) := affineCompactBandDrift hK C (ρ t)
    let leak := affineMetricLeakageFamilyTrace P C G S drift U s w ρ
    (∀ i, ContinuousOn (leak i) (Icc a b)) →
    ∀ i, |∫ t in a..b, leak i t| < δ := by
  obtain ⟨G₀, hG₀, S₀, hS₀, T₀, hT₀, M₀, hM₀, B₀, hB₀, hcoeff⟩ :=
    hu.exists_periodicAffine_heatFloor_metric_coefficients hν hE hD hR hK₀ χ hχ hc hχ₁ hχ' hsupp hK C
  obtain ⟨A, hA, hstate⟩ := hu.exists_periodicAffine_cutoff_cell_sqrt_bound (E := E) hν χ hχ₁
  obtain ⟨Λ, hΛ, habsorb⟩ := exists_affineMetricLeakageFamilyTrace_small_above_scale (ι := ι) hK C hC
    hG₀ hS₀ hT₀ hM₀ hB₀ hA hZ hH hδ
  refine ⟨Λ, hΛ, ?_⟩
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro scale hscale M hM hcut origin a b hab hlen F center corner hclock hF hdet hcore U s w hU hs hw
    P G S ρ drift leak hcont i
  have hscale₁ : 1 ≤ (scale : ℝ) := hΛ.trans hscale
  have hscale₀ : 0 < (scale : ℝ) := zero_lt_one.trans_le hscale₁
  have hcoeff' (t : ℝ) (ht : t ∈ Icc a b) :
      ‖G t‖ ≤ G₀ ∧ ‖S t‖ ≤ S₀ * (scale : ℝ) ^ (-(11 / 18 : ℝ)) ∧
      ‖drift t‖ ≤ T₀ * (scale : ℝ) ^ (-(19 / 18 : ℝ)) ∧
      (∀ j y, |ρ t j y| ≤ M₀ * (scale : ℝ) ^ (-(19 / 18 : ℝ))) ∧
      (∀ y, |schwartzDriftDivergence (ρ t) y| ≤ B₀ * (scale : ℝ) ^ (-(19 / 18 : ℝ))) :=
    hcoeff (physicalTime scale origin t) (hclock ht) scale hscale₁ M hM hcut (F t) (hF t ht).1 (hF t ht).2 (center t)
  have hsize (t : ℝ) (ht : t ∈ Icc a b) : ‖U t‖ ≤ A * Real.sqrt (scale : ℝ) :=
    hstate scale hscale₀ origin t center F (corner t) (hclock ht) (hF t ht).1 (hF t ht).2
      (hdet t ht) (hcore t ht) (U t) (hU t ht)
  exact habsorb (scale : ℝ) hscale a b hab hlen G S drift U s w ρ
    (fun t ht => (hcoeff' t ht).1) (fun t ht => (hcoeff' t ht).2.1)
    (fun t ht => (hcoeff' t ht).2.2.1) (fun t ht => (hcoeff' t ht).2.2.2.1)
    (fun t ht => (hcoeff' t ht).2.2.2.2) hsize hs hw hcont i

end NavierStokes
