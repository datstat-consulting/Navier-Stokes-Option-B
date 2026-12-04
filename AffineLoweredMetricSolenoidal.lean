import AffineMetricPacketTransport

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

private theorem raised_lowered_pointwise (D : C³ ≃L[ℂ] C³) (v : C³) :
    D.toContinuousLinearMap.adjoint (D (D.symm (D.symm.toContinuousLinearMap.adjoint v))) = v := by
  have hcomp : D.toContinuousLinearMap.adjoint.comp D.symm.toContinuousLinearMap.adjoint =
      ContinuousLinearMap.id ℂ C³ := by
    have h : D.symm.toContinuousLinearMap.comp D.toContinuousLinearMap = ContinuousLinearMap.id ℂ C³ := by
      apply ContinuousLinearMap.ext
      exact D.symm_apply_apply
    rw [← ContinuousLinearMap.adjoint_comp, h, ContinuousLinearMap.adjoint_id]
  calc
    _ = D.toContinuousLinearMap.adjoint (D.symm.toContinuousLinearMap.adjoint v) := by rw [D.apply_symm_apply]
    _ = v := by
      have h := congrArg (fun f : C³ →L[ℂ] C³ => f v) hcomp
      exact h

/-- Lowering an ordinarily solenoidal packet produces a packet in the
    corresponding metric Leray range. -/
theorem affineLoweredPacket_is_metric_solenoidal
    (D : C³ ≃L[ℂ] C³) (v : Packet)
    (hv : affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) v = v) :
    affinePhysicalLeray D (affineLoweredPacket D v) = affineLoweredPacket D v := by
  let L := D.symm.toContinuousLinearMap.comp D.symm.toContinuousLinearMap.adjoint
  let f : Packet := 𝓕 v
  have hvF : affineBesselLerayCoordinate (ContinuousLinearEquiv.refl ℂ C³) f = f := by
    have h := congrArg (fun z : Packet => (𝓕 z : Packet)) hv
    change (𝓕 (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) v) : Packet) = 𝓕 v at h
    rw [fourier_affinePhysicalLeray] at h
    exact h
  have hzero : ∀ᵐ ξ ∂(volume : Measure V), ⟪affineFrequencyCovector ξ, f ξ⟫_ℂ = 0 := by
    have h := coeFn_affineBesselLerayCoordinate (ContinuousLinearEquiv.refl ℂ C³) f
    rw [hvF] at h
    filter_upwards [h] with ξ hξ
    have hs := affineBesselLeraySymbol_solenoidal (ContinuousLinearEquiv.refl ℂ C³) ξ (f ξ)
    simp only [ContinuousLinearEquiv.refl_apply] at hs
    rw [← hξ] at hs
    exact hs
  have hF : (𝓕 (affineLoweredPacket D v) : Packet) = L.compLpL 2 volume f := by
    dsimp only [affineLoweredPacket, L, f]
    rw [fourier_compLpL]
  apply (Lp.fourierTransformₗᵢ V C³).injective
  change (𝓕 (affinePhysicalLeray D (affineLoweredPacket D v)) : Packet) =
    𝓕 (affineLoweredPacket D v)
  rw [fourier_affinePhysicalLeray, hF]
  apply Lp.ext
  filter_upwards [coeFn_affineBesselLerayCoordinate D (L.compLpL 2 volume f),
    L.coeFn_compLpL (p := 2) (μ := (volume : Measure V)) f, hzero] with ξ h₁ h₂ hξ
  rw [h₁, h₂, affineBesselLeraySymbol_apply]
  have hmetric : ⟪D (affineFrequencyCovector ξ), D (L (f ξ))⟫_ℂ = 0 := by
    change ⟪D.toContinuousLinearMap (affineFrequencyCovector ξ),
      D.toContinuousLinearMap (L (f ξ))⟫_ℂ = 0
    rw [← ContinuousLinearMap.adjoint_inner_right]
    change ⟪affineFrequencyCovector ξ,
      D.toContinuousLinearMap.adjoint (D (D.symm (D.symm.toContinuousLinearMap.adjoint (f ξ))))⟫_ℂ = 0
    rw [raised_lowered_pointwise, hξ]
  rw [hmetric, zero_div, zero_smul, sub_zero]

end NavierStokes
