import PeriodicAffineMetricUniformClassGenerator
import PeriodicAffineCompactClassForcedDetectorFamily
import PeriodicAffineMetricDriftContinuum
import AffineDualMetricUniformDecay
import AffineDualMetricDecayNorm

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "MatrixMap" => (C³ →L[ℂ] C³)
noncomputable local instance : NormedSpace ℝ MatrixMap := NormedSpace.complexToReal
local instance : IsScalarTower ℝ ℂ MatrixMap := IsScalarTower.restrictScalars ℝ ℂ MatrixMap
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxRecDepth 4096

set_option maxHeartbeats 15000000 in
/-- Common chart bounds select a metric generator and give every projected
    detector a forced adjoint with a uniform cap before terminal choices. -/
theorem SolvesOn.exists_periodicAffine_uniformClass_forcedStage
    {ι : Type*} {K : Set V} (hK : IsCompact K) {T ν origin M a b radius E κ H Rcut Kcut : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a ≤ b)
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
    (C : Packet →L[ℝ] Packet)
    (hC : ∀ u ∈ packetFourierBand K, RepresentsFourierSobolev 1 u (C u))
    {Ep Rout Ef Efi jet : ℝ} (hEp : 0 ≤ Ep) (hRout : 0 ≤ Rout)
    (hEf : 0 ≤ Ef) (hEfi : 0 ≤ Efi) (hjet : 0 ≤ jet)
    (hAinvBound : ∀ t ∈ Icc a b, ‖(euclideanPressureFrame (F t)).symm.toContinuousLinearMap‖ ≤ Ep)
    (hOuter : ∀ ξ ∈ K, ‖ξ‖ ≤ Rout)
    (hFbound : ∀ t ∈ Icc a b, ‖(F t).toContinuousLinearMap‖ ≤ Ef)
    (hFinvBound : ∀ t ∈ Icc a b, ‖(F t).symm.toContinuousLinearMap‖ ≤ Efi)
    (hFprimeBound : ∀ t ∈ Icc a b, ‖((scale : ℝ)⁻¹ ^ 2 •
      (fderiv ℝ (periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
        (center t)).comp (F t).toContinuousLinearMap)‖ ≤ jet) :
    let ρ (t : ℝ) := periodicLowCutoffTaylorCoefficients χ hχ hc scale M (F t) (center t)
      (fun z => u (z, physicalTime scale origin t))
    let Fprime (t : ℝ) := (scale : ℝ)⁻¹ ^ 2 •
      (fderiv ℝ (periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
        (center t)).comp (F t).toContinuousLinearMap
    let A (t : ℝ) := euclideanPressureFrame (F t)
    letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
    let Bcap := ν * (2 * Real.pi) ^ 2 * (Ep * Rout) ^ 2 +
      (((‖complexAffineOperator‖ * ‖spatialTranspose‖) * Ef) *
        ((‖complexAffineOperator‖ * ‖spatialTranspose‖) * Efi)) *
      (((9 * (2 * Real.pi) * (H * Rcut ^ 2)) * ‖C‖) +
        ‖complexAffineOperator‖ * ((‖spatialTranspose‖ * jet) * (‖spatialTranspose‖ * Efi)))
    ∃ (B D : ℝ → Packet →L[ℝ] Packet),
      (∀ t ∈ Icc a b, ‖B t‖ ≤ Bcap) ∧
      (∀ t ∈ Icc a b, ∀ v ∈ packetFourierBand K, ∀ᵐ ξ ∂vol,
        (𝓕 (D t v) : Packet) ξ =
          ((ν * (-affineMetricDiffusionSymbol (A t) ξ) : ℝ) : ℂ) • (𝓕 v : Packet) ξ) ∧
      (∀ t v, (B t).adjoint v = D t v + P (L
        ((affinePhysicalLeray (affineFrameInverseTranspose (F t))).adjoint
          ((affineCompactBandDrift hK C (ρ t)).adjoint (L (P v)) -
            (affineFramePacketStretch (F t) (Fprime t)).adjoint (L (P v)))))) ∧
      ContinuousOn B (Icc a b) ∧
      (∀ t ∈ Icc a b, ∀ v ∈ annularEuclideanSolenoidalBand K,
        (B t).adjoint v ∈ annularEuclideanSolenoidalBand K) ∧
      (∀ t ∈ Icc a b, ∀ v ∈ annularEuclideanSolenoidalBand K,
        κ * ‖affineFramePacketDualMetric (F t) v‖ ^ 2 ≤
          ⟪affineFramePacketDualMetric (F t) v,
            affineFramePacketDualMetric (F t) ((B t).adjoint v +
              (affineFramePacketStretch (F t) (Fprime t)).adjoint v)⟫_ℝ) ∧
      let Eframe := max Ef Efi
      let c := ‖complexAffineOperator‖ * ‖spatialTranspose‖
      let Z := 1 + (c * Eframe) ^ 2
      let η := ((‖complexAffineOperator‖ * ((‖spatialTranspose‖ * jet) * (‖spatialTranspose‖ * Eframe)) +
        (9 * (2 * Real.pi) * (H * Rcut ^ 2)) * ‖C‖) * (1 + (c * Eframe) * (c * Eframe))) * Z
      ∀ (τ : ι → ℝ) (z : ι → ℝ → Packet) (φ : ι → Packet),
        (∀ i, τ i ∈ Icc a b) → (∀ i, ‖φ i‖ ≤ 1) →
        (∀ i, ContinuousOn (z i) (Icc a (τ i))) →
        (∀ i t, t ∈ Icc a (τ i) → ‖affineFramePacketDualMetric (F t) (z i t)‖ ≤
          Real.exp (-κ * (τ i - t)) * ‖affineFramePacketDualMetric (F (τ i)) (φ i)‖) →
      let G (t : ℝ) := affinePhysicalLeray (affineFrameInverseTranspose (F t))
      let S (t : ℝ) := affineFramePacketStretch (F t) (Fprime t)
      let drift (t : ℝ) := affineCompactBandDrift hK C (ρ t)
      let w (i : ι) (t : ℝ) := L (z i (min t (τ i)))
      let g := affineMetricOrderZeroLeakageDetector P G S drift w
      (∀ i, ContinuousOn (g i) (Icc a b)) ∧
      (∀ i t, t ∈ Icc a b → ‖g i t‖ ≤ η) ∧
      ∀ (σ : ι → ℝ), (∀ i, σ i ∈ Icc a b) →
      let Cforce := 1 + Real.exp ((Bcap + 1) * (b - a)) * (η * Real.sqrt (b - a))
      letI : CompleteSpace (annularEuclideanSolenoidalBand K) :=
        (isClosed_annularEuclideanSolenoidalBand hK.isClosed.measurableSet).completeSpace_coe
      let Q := (annularEuclideanSolenoidalBand K).starProjection
      0 < Cforce ∧ ∃ v : ι → ℝ → Packet,
        (∀ i, v i (σ i) = 0) ∧
        (∀ i t, t ∈ Icc a (σ i) → HasDerivWithinAt (v i)
          ((B t).adjoint (v i t) - Q (g i t)) (Icc a (σ i)) t) ∧
        (∀ i t, t ∈ Icc a (σ i) → v i t ∈ annularEuclideanSolenoidalBand K) ∧
        ∀ i t, t ∈ Icc a (σ i) → ‖v i t‖ ≤ Cforce := by
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro ρ Fprime A P L Bcap
  obtain ⟨B, D, hBnorm, hsymbol, hformula, hBc, hW, hgap⟩ :=
    hu.exists_periodicLowFrequency_metricDrift_uniformClassGenerator hK hν hM hab hκ scale center F
      hclock hchart χ hχ hc hH hRcut hKcut hχ₁ hχ' hsupp hessian hradius hE hframe
      hbandRadius hgapBudget C hC hEp hRout hEf hEfi hjet hAinvBound hOuter hFbound hFinvBound hFprimeBound
  refine ⟨B, D, hBnorm, hsymbol, hformula, hBc, hW, hgap, ?_⟩
  intro Eframe c Z η
  have hEframe : 0 ≤ Eframe := hEf.trans (le_max_left _ _)
  have hframes : ∀ t ∈ Icc a b, ‖(F t).toContinuousLinearMap‖ ≤ Eframe ∧
      ‖(F t).symm.toContinuousLinearMap‖ ≤ Eframe := by
    intro t ht
    exact ⟨(hFbound t ht).trans (le_max_left _ _), (hFinvBound t ht).trans (le_max_right _ _)⟩
  have hρbound (t : ℝ) (ht : t ∈ Icc a b) :=
    (hu.periodicLowCutoffTaylorCoefficients_bounds_of_hessian (hclock ht) scale (F t) (center t)
      χ hχ hc hH hRcut hKcut hχ₁ hχ' hsupp (hessian t ht)).1
  have hBcap : 0 ≤ Bcap := by dsimp only [Bcap]; positivity
  exact hu.exists_periodicAffine_forcedOrderZeroDetector_uniformClass_family
    hK hν hM hab scale F center hclock hchart χ hχ hc C hκ.le hEframe hframes
    hjet (mul_nonneg hH (sq_nonneg _)) hFprimeBound hρbound B hBc hW hBcap hBnorm

end NavierStokes
