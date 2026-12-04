import RootCompactBandSpatialEvaluation
import AffineResidualBridge

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform NNReal Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
local notation "PressurePacket" => Lp ℂ 2 vol
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

noncomputable local instance : NormedSpace ℝ C³ := NormedSpace.complexToReal

private noncomputable def pressureCoordinateEmbedding : ℂ →L[ℂ] C³ :=
  ContinuousLinearMap.toSpanSingleton ℂ (EuclideanSpace.single 0 (1 : ℂ))

private theorem pressureCoordinateEmbedding_zero (p : ℂ) : pressureCoordinateEmbedding p 0 = p := by
  change p * (EuclideanSpace.single 0 (1 : ℂ) : C³) 0 = p
  simp [EuclideanSpace.single]

private noncomputable def pressureCoordinateReadout : C³ →L[ℝ] ℝ :=
  Complex.reCLM.comp ((ContinuousLinearMap.proj (0 : Fin 3)).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℂ)).toContinuousLinearMap)

private theorem pressureCoordinateReadout_embedding (p : ℂ) :
    pressureCoordinateReadout (pressureCoordinateEmbedding p) = p.re := by
  change (pressureCoordinateEmbedding p 0).re = p.re
  rw [pressureCoordinateEmbedding_zero]

private theorem pressureEmbedding_mem_band {K : Set V} (u : PressurePacket)
    (hu : ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 u : PressurePacket) ξ = 0) :
    pressureCoordinateEmbedding.compLpL 2 vol u ∈ packetFourierBand K := by
  change ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 (pressureCoordinateEmbedding.compLpL 2 vol u) : Packet) ξ = 0
  rw [fourier_compLpL pressureCoordinateEmbedding u]
  filter_upwards [hu, pressureCoordinateEmbedding.coeFn_compLpL (p := 2) (μ := vol) (𝓕 u : PressurePacket)]
    with ξ hs he hξ
  rw [he, hs hξ, map_zero]

private theorem continuous_pressureBandReadout {K : Set V} (hK : IsCompact K) :
    Continuous (fun q : Packet × V => pressureCoordinateReadout (bandSpatialValue K hK q.1 q.2)) := by
  let spectrum (q : Packet × V) : Packet × V := (𝓕 q.1, q.2)
  let reconstruction (q : Packet × V) : C³ := bandReconstruction K hK q.2 q.1
  have hSpectrum : Continuous spectrum :=
    ((Lp.fourierTransformₗᵢ V C³).continuous.comp continuous_fst).prodMk continuous_snd
  have hReconstruct : Continuous reconstruction := continuous_bandReconstruction_joint hK
  have h := (pressureCoordinateReadout.continuous.comp hReconstruct).comp hSpectrum
  exact h

set_option maxHeartbeats 650000 in
/-- A continuous compact-band scalar packet path has a real representative
    with continuous spatial derivative on the whole strip, including its
    endpoint slices. Compactness of the band is the only spatial restriction. -/
theorem exists_continuous_compactPressureRepresentative
    {K : Set V} (hK : IsCompact K) {J : Set ℝ} (hJ : MeasurableSet J)
    (P : ℝ → PressurePacket) (hP : ContinuousOn P J)
    (hBand : ∀ t ∈ J, ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 (P t) : PressurePacket) ξ = 0) :
    ∃ p : Pressure, ContinuousOn p (univ ×ˢ J) ∧
      ContinuousOn (spatialFDeriv p) (univ ×ˢ J) ∧
      ContinuousOn (spatialPressureGradient p) (univ ×ˢ J) ∧
      (∀ t ∈ J, ContDiff ℝ ∞ (fun x => p (x, t))) ∧
      (∀ t ∈ J, ∀ᵐ x ∂vol, p (chart x, t) = (P t x).re) ∧
      AEStronglyMeasurable p ((volume : Measure Space).prod ((volume : Measure ℝ).restrict J)) := by
  let E : PressurePacket →L[ℂ] Packet := pressureCoordinateEmbedding.compLpL 2 vol
  let Q (t : ℝ) := E (P t)
  let R := bandSpatialValue K hK
  let p (z : Spacetime) := pressureCoordinateReadout (R (Q z.2) (chart.symm z.1))
  have hQ : ContinuousOn Q J := E.continuous.comp_continuousOn hP
  have hQBand (t : ℝ) (ht : t ∈ J) : Q t ∈ packetFourierBand K := pressureEmbedding_mem_band (P t) (hBand t ht)
  let path (z : Spacetime) := (Q z.2, chart.symm z.1)
  have hPath : ContinuousOn path (univ ×ˢ J) :=
    (hQ.comp continuous_snd.continuousOn (fun _ hz => hz.2)).prodMk
      (chart.symm.continuous.comp continuous_fst).continuousOn
  have hPathBand : MapsTo path (univ ×ˢ J) ((packetFourierBand K : Set Packet) ×ˢ univ) :=
    fun z hz => ⟨hQBand z.2 hz.2, mem_univ _⟩
  let read (q : Packet × V) : ℝ := pressureCoordinateReadout (R q.1 q.2)
  have hRead : Continuous read := continuous_pressureBandReadout hK
  have hPCont : ContinuousOn p (univ ×ˢ J) := by
    change ContinuousOn (read ∘ path) (univ ×ˢ J)
    exact hRead.comp_continuousOn hPath
  have hD : ContinuousOn (spatialFDeriv p) (univ ×ˢ J) := by
    let derivative (q : Packet × V) : V →L[ℝ] C³ := fderiv ℝ (R q.1) q.2
    let D := derivative ∘ path
    let L (B : V →L[ℝ] C³) : Space →L[ℝ] ℝ :=
      pressureCoordinateReadout.comp (B.comp chart.symm.toContinuousLinearMap)
    have hDerivative : ContinuousOn derivative ((packetFourierBand K : Set Packet) ×ˢ univ) :=
      continuousOn_bandSpatialDerivative hK
    have hD₀ : ContinuousOn (derivative ∘ path) (univ ×ˢ J) := hDerivative.comp hPath hPathBand
    have hL : Continuous L := continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
    refine (hL.comp_continuousOn hD₀).congr fun z hz => ?_
    change fderiv ℝ (fun x : Space => pressureCoordinateReadout (R (Q z.2) (chart.symm x))) z.1 = L (D z)
    have hSpatial : HasFDerivAt (R (Q z.2)) (D z) (chart.symm z.1) :=
      ((contDiff_bandSpatialValue hK (hQBand z.2 hz.2)).differentiable (by simp)
        (chart.symm z.1)).hasFDerivAt
    exact (pressureCoordinateReadout.hasFDerivAt.comp z.1
      (hSpatial.comp z.1 chart.symm.hasFDerivAt)).fderiv
  refine ⟨p, hPCont, hD, ?_, ?_, ?_, ?_⟩
  · change ContinuousOn (fun z : Spacetime => fun i : Fin 3 => spatialFDeriv p z (basis i)) (univ ×ˢ J)
    exact continuousOn_pi.mpr (fun i => hD.clm_apply (continuousOn_const (c := basis i)))
  · intro t ht
    exact pressureCoordinateReadout.contDiff.comp ((contDiff_bandSpatialValue hK (hQBand t ht)).comp chart.symm.contDiff)
  · intro t ht
    filter_upwards [ae_bandReconstruction_fourier_eq hK (Q t) (hQBand t ht),
      pressureCoordinateEmbedding.coeFn_compLpL (p := 2) (μ := vol) (P t)] with x hQx hEx
    change pressureCoordinateReadout (R (Q t) (chart.symm (chart x))) = (P t x).re
    change R (Q t) x = Q t x at hQx
    change Q t x = pressureCoordinateEmbedding (P t x) at hEx
    rw [chart.symm_apply_apply, hQx, hEx, pressureCoordinateReadout_embedding]
  · have hμ : (volume : Measure Space).prod ((volume : Measure ℝ).restrict J) =
          ((volume : Measure Space).prod (volume : Measure ℝ)).restrict (univ ×ˢ J) := by
      simpa only [Measure.restrict_univ] using
        (Measure.prod_restrict (μ := (volume : Measure Space)) (ν := (volume : Measure ℝ)) univ J)
    rw [hμ]
    exact hPCont.aestronglyMeasurable (MeasurableSet.univ.prod hJ)

end NavierStokes
