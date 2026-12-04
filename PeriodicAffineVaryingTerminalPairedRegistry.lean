import PeriodicAffineMetricVaryingTerminalFamily
import PeriodicAffinePairedClippedResidualEvents
import PeriodicLowCutoffUniformChartCoefficients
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
/-- The continuum adjoint family with varying terminals supplies one
    preselected physical shell/leakage registry with paired charges. -/
theorem SolvesOn.exists_periodicLowFrequency_metricDrift_varyingTerminal_pairedRegistry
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
    (U s : ℝ → Packet)
    (hU : ∀ t ∈ Icc a b, ∀ᵐ y ∂vol, U t y = complexAffineVelocity
      (χ y • affineOneForm (physicalTime scale origin) center
        (parabolicFrame (fun _ => scale) F) u (chart y, t)))
    (hs : ∀ t ∈ Icc a b, RepresentsFourierSobolev 1 (U t) (s t))
    {frontier : ℝ} (hfrontier : 0 < frontier) (parent : ι → ℝ → ℝ → Prop)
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
          1 + ((‖complexAffineOperator‖ * ‖spatialTranspose‖) * Eframe) ^ 2) ∧
      let G (t : ℝ) := affinePhysicalLeray (affineFrameInverseTranspose (F t))
      let S (t : ℝ) := affineFramePacketStretch (F t) (Fprime t)
      let drift (t : ℝ) := affineCompactBandDrift hK C (ρ t)
      let zclip (i : ι) (t : ℝ) := z i (min t (τ i))
      let w (i : ι) (t : ℝ) := L (zclip i t)
      let Ψ (i : ι) (v : V × ℝ) := (w i v.2 : V → C³) v.1
      let χS (x : Space) := χ (chart.symm x)
      let shell (i : ι) (t : ℝ) := ∫ y : V,
        dotVelocity (complexPacketRealVelocity (Ψ i (y, t)))
          (periodicAffineLowCutoffShellSource ν M scale origin F center χS u p (chart y, t))
      let leak := affineMetricLeakageFamilyTrace P C G S drift U s w ρ
      ∃ events : Finset (Bool × ι × ℝ × ℝ),
        ∀ j r t, r ∈ Icc a b → t ∈ Icc r b → r < t →
          (parent j r t ∨ frontier / 4 ≤ |∫ q in r..t, shell j q + leak j q|) →
          parent j r t ∨ ∃ e ∈ events, e.2.2.2 ∈ Ioo r t ∧
            ((e.1 = false ∧ frontier / 64 ≤ |∫ q in r..e.2.2.2, shell e.2.1 q| ∧
              frontier / 64 ≤ |∫ q in r..e.2.2.2, shell j q|) ∨
             (e.1 = true ∧ frontier / 64 ≤ |∫ q in r..e.2.2.2, leak e.2.1 q| ∧
              frontier / 64 ≤ |∫ q in r..e.2.2.2, leak j q|)) := by
  obtain ⟨C, hC, hfamily⟩ :=
    hu.exists_periodicLowFrequency_metricDrift_varyingTerminal_family (ι := ι)
      hK hν hM hab hκ scale center F hclock hchart χ hχ hc hH hRcut hKcut hχ₁ hχ' hsupp
      hessian hradius hE hframe hbandRadius hgapBudget hEframe hframes padding
  refine ⟨C, hC, ?_⟩
  intro τ φ hτ hφ hφnorm ρ Fprime A P L
  obtain ⟨z, hlocal, hclipcont, hclipbound⟩ := hfamily τ φ hτ hφ hφnorm
  have hzcont : ∀ i, ContinuousOn (z i) (Icc a (τ i)) := by
    intro i t ht
    obtain ⟨B, D, hs, hf, hB, hterm, hevol, hband, hdecay⟩ := hlocal i
    exact (hevol t ht).continuousWithinAt
  have hzdecay : ∀ i t, t ∈ Icc a (τ i) →
      ‖affineFramePacketDualMetric (F t) (z i t)‖ ≤
        Real.exp (-κ * (τ i - t)) * ‖affineFramePacketDualMetric (F (τ i)) (φ i)‖ := by
    intro i t ht
    obtain ⟨B, D, hs, hf, hB, hterm, hevol, hband, hdecay⟩ := hlocal i
    exact hdecay t ht
  have hcoeff := hu.periodicLowCutoff_coefficients_uniform_on_chart scale F center hclock
    χ hχ hc hH hRcut hKcut hχ₁ hχ' hsupp hessian
  have hreg := hu.exists_periodicAffine_pairedClippedWindow_residual_events hK hν hM hab hfrontier
    scale F center hclock hchart χ hχ hc C U s τ z hU hs hκ.le hEframe hcoeff hframes
    φ hφnorm (fun i => ⟨(hτ i).1.le, (hτ i).2⟩) hzcont hzdecay parent
  exact ⟨z, hlocal, hclipcont, hclipbound, hreg⟩

end NavierStokes
