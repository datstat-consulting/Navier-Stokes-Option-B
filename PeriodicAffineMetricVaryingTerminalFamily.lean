import PeriodicAffineMetricAdmissibleFixedCoordinate
import AffineDualMetricClippedFamily
import AffineBandDriftCoordinateIndependent
import AffineDualMetricUniformDecay
import AffineDualMetricDecayNorm

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "MatrixMap" => (C³ →L[ℂ] C³)
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

noncomputable local instance : NormedSpace ℝ MatrixMap := NormedSpace.complexToReal
local instance : IsScalarTower ℝ ℂ MatrixMap := IsScalarTower.restrictScalars ℝ ℂ MatrixMap
local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxRecDepth 4096

set_option maxHeartbeats 15000000 in
/-- Choose one band coordinate before all terminal packets and terminal times.
    Each adjoint retains its local evolution and its clipped extension has a common bound. -/
theorem SolvesOn.exists_periodicLowFrequency_metricDrift_varyingTerminal_family
    {ι : Type*} {K : Set V} (hK : IsCompact K) {T ν origin M a b radius E κ H Rcut Kcut : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a < b)
    (hκ : 0 < κ) (scale : ℝˣ) (center : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hH : 0 ≤ H) (hRcut : 0 ≤ Rcut) (hKcut : 0 ≤ Kcut)
    (hχ₁ : ∀ y, |χ y| ≤ 1)
    (hχ' : ∀ i : Fin 3, ∀ y, |fderiv ℝ χ y (EuclideanSpace.basisFun (Fin 3) ℝ i)| ≤ Kcut)
    (hsupp : tsupport χ ⊆ Metric.closedBall 0 Rcut)
    (hessian : ∀ t ∈ Icc a b, ∀ y ∈ Metric.closedBall (0 : V) Rcut,
      ‖fderiv ℝ (fderiv ℝ (euclideanParabolicLowVelocity scale (F t)
        (periodicLowFrequencyVelocity M (fun z => u (z, physicalTime scale origin t)))
        (center t))) y‖ ≤ H)
    (hradius : 0 ≤ radius) (hE : 0 < E)
    (hframe : ∀ t ∈ Icc a b, ‖(euclideanPressureFrame (F t)).toContinuousLinearMap‖ ≤ E)
    (hbandRadius : ∀ ξ ∈ K, radius ≤ ‖ξ‖)
    (hgapBudget : (κ + 3 * ((H * Rcut ^ 2) * Kcut) / 2) * E ^ 2 ≤
      ν * ((2 * Real.pi) ^ 2 * radius ^ 2))
    {Eframe : ℝ} (hEframe : 0 ≤ Eframe)
    (hframes : ∀ t ∈ Icc a b, ‖(F t).toContinuousLinearMap‖ ≤ Eframe ∧
      ‖(F t).symm.toContinuousLinearMap‖ ≤ Eframe)
    (padding : ℝ) :
    ∃ C : Packet →L[ℝ] Packet,
      (∀ u ∈ packetFourierBand K, RepresentsFourierSobolev 1 u (C u)) ∧
      ∀ (τ : ι → ℝ) (φ : ι → Packet),
        (∀ i, τ i ∈ Ioc a b) →
        (∀ i, φ i ∈ annularEuclideanSolenoidalBand K) →
        (∀ i, ‖φ i‖ ≤ 1) →
      let ρ (t : ℝ) := periodicLowCutoffTaylorCoefficients χ hχ hc scale M (F t) (center t)
        (fun z => u (z, physicalTime scale origin t))
      let Fprime (t : ℝ) := (scale : ℝ)⁻¹ ^ 2 •
        (fderiv ℝ (periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
          (center t)).comp (F t).toContinuousLinearMap
      let A (t : ℝ) := euclideanPressureFrame (F t)
      letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
      let P := (packetFourierBand K).starProjection
      let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
      ∃ z : ι → ℝ → Packet,
        (∀ i, ∃ B D : ℝ → Packet →L[ℝ] Packet,
      (∀ t ∈ Icc a (τ i), ∀ u ∈ packetFourierBand K, ∀ᵐ ξ ∂vol,
        (𝓕 (D t u) : Packet) ξ =
          ((ν * (-affineMetricDiffusionSymbol (A t) ξ) : ℝ) : ℂ) • (𝓕 u : Packet) ξ) ∧
      (∀ t ∈ Icc a (τ i), (B t).adjoint (z i t) = D t (z i t) + P (L
        (-(affinePhysicalLeray (affineFrameInverseTranspose (F t))).adjoint
          ((affineFramePacketStretch (F t) (Fprime t)).adjoint (L (P (z i t)))) +
         (affinePhysicalLeray (affineFrameInverseTranspose (F t))).adjoint
          ((affineCompactBandDrift hK C (ρ t)).adjoint (L (P (z i t))))))) ∧
      ContinuousOn B (Icc a (τ i)) ∧ z i (τ i) = φ i ∧
      (∀ t ∈ Icc a (τ i), HasDerivWithinAt (z i) ((B t).adjoint (z i t)) (Icc a (τ i)) t) ∧
      (∀ t ∈ Icc a (τ i), z i t ∈ packetFourierBand K) ∧
      (∀ t ∈ Icc a (τ i), ‖affineFramePacketDualMetric (F t) (z i t)‖ ≤
        Real.exp (-κ * (τ i - t)) * ‖affineFramePacketDualMetric (F (τ i)) (φ i)‖)) ∧
        (∀ i, ContinuousOn (fun t => z i (min t (τ i))) (Icc a b)) ∧
        (∀ i t, t ∈ Icc a b → ‖z i (min t (τ i))‖ ≤
          1 + ((‖complexAffineOperator‖ * ‖spatialTranspose‖) * Eframe) ^ 2) := by
  classical
  obtain ⟨_, _, C, _, hC⟩ := exists_packetFourierBand_sobolevOperator hK 1
  refine ⟨C, hC, ?_⟩
  intro τ φ hτ hφ hφnorm ρ Fprime A P L
  have hfamily : ∀ i, ∃ z : ℝ → Packet, ∃ B D : ℝ → Packet →L[ℝ] Packet,
      (∀ t ∈ Icc a (τ i), ∀ u ∈ packetFourierBand K, ∀ᵐ ξ ∂vol,
        (𝓕 (D t u) : Packet) ξ =
          ((ν * (-affineMetricDiffusionSymbol (A t) ξ) : ℝ) : ℂ) • (𝓕 u : Packet) ξ) ∧
      (∀ t ∈ Icc a (τ i), (B t).adjoint (z t) = D t (z t) + P (L
        (-(affinePhysicalLeray (affineFrameInverseTranspose (F t))).adjoint
          ((affineFramePacketStretch (F t) (Fprime t)).adjoint (L (P (z t)))) +
         (affinePhysicalLeray (affineFrameInverseTranspose (F t))).adjoint
          ((affineCompactBandDrift hK C (ρ t)).adjoint (L (P (z t))))))) ∧
      ContinuousOn B (Icc a (τ i)) ∧ z (τ i) = φ i ∧
      (∀ t ∈ Icc a (τ i), HasDerivWithinAt z ((B t).adjoint (z t)) (Icc a (τ i)) t) ∧
      (∀ t ∈ Icc a (τ i), z t ∈ packetFourierBand K) ∧
      (∀ t ∈ Icc a (τ i), ‖affineFramePacketDualMetric (F t) (z t)‖ ≤
        Real.exp (-κ * (τ i - t)) * ‖affineFramePacketDualMetric (F (τ i)) (φ i)‖) := by
    intro i
    have hsub : Icc a (τ i) ⊆ Icc a b := fun _ ht => ⟨ht.1, ht.2.trans (hτ i).2⟩
    obtain ⟨B, D, z, hs, hf, hB, hterm, hevol, hband, hdecay⟩ :=
      hu.exists_periodicLowFrequency_metricDrift_admissible_adjoint_with_coordinate
        hK hν hM (hτ i).1 hκ scale center F (fun t ht => hclock (hsub ht)) (hchart.mono hsub)
        χ hχ hc hH hRcut hKcut hχ₁ hχ' hsupp (fun t ht y hy => hessian t (hsub ht) y hy)
        hradius hE (fun t ht => hframe t (hsub ht)) hbandRadius hgapBudget C hC padding (φ i) (hφ i)
    exact ⟨z, B, D, hs, hf, hB, hterm, hevol, hband, hdecay⟩
  choose z hz using hfamily
  have hzcont : ∀ i, ContinuousOn (z i) (Icc a (τ i)) := by
    intro i t ht
    obtain ⟨B, D, hs, hf, hB, hterm, hevol, hband, hdecay⟩ := hz i
    exact (hevol t ht).continuousWithinAt
  have hzdecay : ∀ i t, t ∈ Icc a (τ i) →
      ‖affineFramePacketDualMetric (F t) (z i t)‖ ≤
        Real.exp (-κ * (τ i - t)) * ‖affineFramePacketDualMetric (F (τ i)) (φ i)‖ := by
    intro i t ht
    obtain ⟨B, D, hs, hf, hB, hterm, hevol, hband, hdecay⟩ := hz i
    exact hdecay t ht
  have hc := affineDualMetric_clipped_family_uniform_bound hκ.le hEframe F τ z φ
    (fun i => ⟨(hτ i).1.le, (hτ i).2⟩) hφnorm hframes hzcont hzdecay
  exact ⟨z, hz, hc.2.1, hc.2.2⟩

end NavierStokes
