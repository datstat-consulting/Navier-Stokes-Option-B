import RootCompactPressureGradient

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
local notation "Stress" => Lp ComplexPressureStress 2 vol
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

private theorem ae_negativeBesselSnapshot_of_rawStress
    {s : ℝ} (hs : 0 ≤ s) (S : Stress) (B : Packet)
    (hB : ∀ᵐ ξ ∂vol, (𝓕 B : Packet) ξ = rootStressDivergenceSymbol ξ ((𝓕 S : Stress) ξ)) :
    ∀ᵐ ξ ∂vol, negativeBesselSnapshot s hs B ξ =
      (annularSobolevWeight (-s) ξ : ℂ) • rootStressDivergenceSymbol ξ ((𝓕 S : Stress) ξ) := by
  filter_upwards [represents_negativeBesselSnapshot s hs B, hB] with ξ hWeight hRaw
  change negativeBesselSnapshot s hs B ξ = annularSobolevWeight (-s) ξ • (𝓕 B : Packet) ξ at hWeight
  rw [hWeight, hRaw]
  apply PiLp.ext
  intro i
  exact Complex.real_smul

set_option maxHeartbeats 1000000 in
/-- The unmasked affine-Leray stress force is the sum of the raw
    divergence and the gradient of the same pressure. The identity is
    exact in the negative Bessel coordinate on the full compact band. -/
theorem exists_compactProjectedStressPacket
    (F : Space ≃L[ℝ] Space) {c : ℝ} (hc : 0 < c)
    (hA : ∀ ξ : V, c * ‖ξ‖ ^ 2 ≤ ‖(affineEuclideanFrame F).symm.toContinuousLinearMap.adjoint ξ‖ ^ 2)
    {K : Set V} (hK : IsCompact K) (S : Stress)
    (hS : ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 S : Stress) ξ = 0)
    (p : Pressure) (t : ℝ) (hp : Continuous (fun x : Space => p (x, t)))
    (hRep : ∀ᵐ x ∂vol, p (chart x, t) = (rootRecoveredStressPressure F hc hA S x).re)
    {s : ℝ} (hs : 1 ≤ s) (B : Packet) (hBand : B ∈ packetFourierBand K)
    (hB : ∀ᵐ ξ ∂vol, (𝓕 B : Packet) ξ = rootStressDivergenceSymbol ξ ((𝓕 S : Stress) ξ)) :
    ∃ C ∈ packetFourierBand K,
      negativeBesselSnapshot s (zero_le_one.trans hs) C =
        affineBesselStressDivergence (affineFrameInverseTranspose F) s hs S ∧
      ∀ᵐ x ∂vol, rootPacketRealProjection C x = rootPacketRealProjection B x +
        complexAffineVelocity (spatialPressureGradient p (chart x, t)) := by
  let m : V → ℝ := fun _ => 1
  have hm : Measurable m := measurable_const
  have hb : ∀ ξ, |m ξ| ≤ 1 := fun _ => by simp [m]
  obtain ⟨G, hG, hGRep, hProjected⟩ :=
    exists_rootRecoveredPressureGradient_eq_projectedStress F hc hA hK S hS p t hp hRep hs m hm hb
  refine ⟨B + G, (packetFourierBand K).add_mem hBand hG, ?_, ?_⟩
  · have hAdd : negativeBesselSnapshot s (zero_le_one.trans hs) (B + G) =
        negativeBesselSnapshot s (zero_le_one.trans hs) B + negativeBesselSnapshot s (zero_le_one.trans hs) G := by
      change lowerFourierSobolev 0 s (zero_le_one.trans hs) ((Lp.fourierTransformₗᵢ V C³) (B + G)) = _
      rw [map_add, map_add]
      rfl
    rw [hAdd]
    apply Lp.ext
    filter_upwards [hProjected, ae_negativeBesselSnapshot_of_rawStress (zero_le_one.trans hs) S B hB,
      coeFn_rootVectorFrequencyMultiplier hm hb (affineBesselStressDivergence (affineFrameInverseTranspose F) s hs S),
      Lp.coeFn_add (negativeBesselSnapshot s (zero_le_one.trans hs) B)
        (negativeBesselSnapshot s (zero_le_one.trans hs) G)] with ξ hProj hRaw hMul hSum
    rw [hSum, Pi.add_apply, hRaw]
    rw [hMul] at hProj
    simpa only [m, Complex.ofReal_one, one_smul] using hProj.symm
  · rw [map_add]
    filter_upwards [Lp.coeFn_add (rootPacketRealProjection B) (rootPacketRealProjection G), hGRep] with x hx hpGrad
    rw [hx, Pi.add_apply, hpGrad]

end NavierStokes
