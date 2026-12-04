import AffineBandDiffusionUpper
import AffineBandDriftUpper
import AffineBandStretchUpper
import AffineBandlimitedHilbert

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

private theorem norm_le_of_realAdjoint_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (B : H →L[ℝ] H) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v, ‖B.adjoint v‖ ≤ C * ‖v‖) : ‖B‖ ≤ C := by
  have hnorm : ‖B.adjoint‖ ≤ C := ContinuousLinearMap.opNorm_le_bound _ hC h
  rw [ContinuousLinearMap.adjoint.norm_map] at hnorm
  exact hnorm

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 6000000 in
/-- The stopped annular generator has one bound in terms of the annulus,
    inverse diffusion frame, affine jet, cutoff drift, and the separately
    controlled remainder. The drift constant is chosen from the band. -/
theorem exists_uniform_affineBand_generator_norm {K : Set V} (hK : IsCompact K)
    {J : Set ℝ} {ν Epressure radius jet Einv M Crem : ℝ}
    (hν : 0 ≤ ν) (hEp : 0 ≤ Epressure) (hradius : 0 ≤ radius)
    (hjet : 0 ≤ jet) (hEinv : 0 ≤ Einv) (hM : 0 ≤ M) (hCrem : 0 ≤ Crem)
    (hKradius : ∀ ξ ∈ K, ‖ξ‖ ≤ radius) :
    ∃ Cdrift ≥ (0 : ℝ),
    ∀ (A : ℝ → V ≃L[ℝ] V) (F : ℝ → Space ≃L[ℝ] Space) (F' : ℝ → Space →L[ℝ] Space)
      (ρ : ℝ → Fin 3 → 𝓢(V, ℝ))
      (B D T R : ℝ → Packet →L[ℝ] Packet) (Ccoord : Packet →L[ℝ] Packet),
      (∀ t ∈ J, ‖(A t).symm.toContinuousLinearMap‖ ≤ Epressure) →
      (∀ t ∈ J, ‖F' t‖ ≤ jet) →
      (∀ t ∈ J, ‖(F t).symm.toContinuousLinearMap‖ ≤ Einv) →
      (∀ t ∈ J, ∀ i y, |ρ t i y| ≤ M) →
      (∀ t ∈ J, ‖R t‖ ≤ Crem) →
      (∀ u ∈ packetFourierBand K, RepresentsFourierSobolev 1 u (Ccoord u)) →
      (∀ t ∈ J, ∀ u ∈ packetFourierBand K, ∀ᵐ ξ ∂vol,
        (𝓕 (D t u) : Packet) ξ =
          ((ν * (-affineMetricDiffusionSymbol (A t) ξ) : ℝ) : ℂ) • (𝓕 u : Packet) ξ) →
      (∀ t u, T t u =
        affineMatrixLpLift (affineFrameInverseTranspose (F t)).symm.toContinuousLinearMap
          (physicalBesselSchwartzDrift 1 le_rfl (ρ t) (Ccoord (affineFramePacketMetric (F t) u)))) →
      letI : CompleteSpace (packetFourierBand K) :=
        (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
      let P := (packetFourierBand K).starProjection
      (∀ t u, (B t).adjoint u = P (D t (P u) +
        affineFramePacketStretch (F t) (F' t) (P u) + T t (P u) + R t (P u))) →
      ∀ t ∈ J, ‖B t‖ ≤
        ν * (2 * Real.pi) ^ 2 * (Epressure * radius) ^ 2 +
        ‖complexAffineOperator‖ * ((‖spatialTranspose‖ * jet) * (‖spatialTranspose‖ * Einv)) +
        Cdrift * M + Crem := by
  obtain ⟨Cdrift, hCdrift, hdrift⟩ := exists_uniform_affineBandDrift_upper hK
  refine ⟨Cdrift, hCdrift, ?_⟩
  intro A F F' ρ B D T R Ccoord hAinv hF' hFinv hρ hR hcoord hD hT
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P hformula t ht
  let d := ν * (2 * Real.pi) ^ 2 * (Epressure * radius) ^ 2
  let s := ‖complexAffineOperator‖ * ((‖spatialTranspose‖ * jet) * (‖spatialTranspose‖ * Einv))
  let c := d + s + Cdrift * M + Crem
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hs : 0 ≤ s := by dsimp only [s]; positivity
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  apply norm_le_of_realAdjoint_bound (B t) hc
  intro v
  have hp : ‖P v‖ ≤ ‖v‖ := (packetFourierBand K).norm_starProjection_apply_le v
  have hpb : P v ∈ packetFourierBand K := (packetFourierBand K).starProjection_apply_mem v
  have hdv : ‖D t (P v)‖ ≤ d * ‖P v‖ :=
    norm_affineBandDiffusion_le (A t) hν hEp hradius (hAinv t ht) hKradius (D t) (hD t ht) (P v) hpb
  have hsv : ‖affineFramePacketStretch (F t) (F' t) (P v)‖ ≤ s * ‖P v‖ :=
    (affineFramePacketStretch (F t) (F' t)).le_of_opNorm_le
      (norm_affineFramePacketStretch_le (F t) (F' t) hjet hEinv (hF' t ht) (hFinv t ht)) _
  have htv : ‖T t (P v)‖ ≤ (Cdrift * M) * ‖P v‖ := by
    rw [hT]
    exact hdrift Ccoord hcoord (F t) (ρ t) hM (hρ t ht) (P v) hpb
  have hrv : ‖R t (P v)‖ ≤ Crem * ‖P v‖ := (R t).le_of_opNorm_le (hR t ht) _
  have hsum : ‖D t (P v) + affineFramePacketStretch (F t) (F' t) (P v) + T t (P v) + R t (P v)‖ ≤
      c * ‖P v‖ := by
    calc
      _ ≤ ‖D t (P v)‖ + ‖affineFramePacketStretch (F t) (F' t) (P v)‖ + ‖T t (P v)‖ + ‖R t (P v)‖ := by
        have h₁ := norm_add_le (D t (P v)) (affineFramePacketStretch (F t) (F' t) (P v))
        have h₂ := norm_add_le (D t (P v) + affineFramePacketStretch (F t) (F' t) (P v)) (T t (P v))
        have h₃ := norm_add_le (D t (P v) + affineFramePacketStretch (F t) (F' t) (P v) + T t (P v)) (R t (P v))
        linarith
      _ ≤ d * ‖P v‖ + s * ‖P v‖ + (Cdrift * M) * ‖P v‖ + Crem * ‖P v‖ := by linarith
      _ = c * ‖P v‖ := by dsimp only [c]; ring
  rw [hformula]
  exact ((packetFourierBand K).norm_starProjection_apply_le _).trans
    (hsum.trans (mul_le_mul_of_nonneg_left hp hc))

end NavierStokes
