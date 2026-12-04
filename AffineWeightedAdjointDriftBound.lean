import AffineWeightedDriftReadout
import AffineDualDriftWork
import AffineSolenoidalGalerkinSections
import AffineEuclideanLerayOrthogonal

open MeasureTheory
open scoped ENNReal SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

private theorem realAdjoint_apply_norm_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : H →L[ℝ] H) (x : H) :
    ‖A.adjoint x‖ ≤ ‖A‖ * ‖x‖ := by
  have h := A.adjoint.le_opNorm x
  rw [ContinuousLinearMap.adjoint.norm_map] at h
  exact h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- The exact compact-band backward drift pays the weighted physical
    gradient and divergence norms of the reference receiver. -/
theorem norm_affineCompactBandDrift_adjoint_le_weighted
    {K : Set V} (hK : IsCompact K) (C : Packet →L[ℝ] Packet)
    (hC : ∀ v ∈ packetFourierBand K, RepresentsFourierSobolev 1 v (C v))
    (ρ : Fin 3 → 𝓢(V, ℝ)) {M₀ B₀ H B : ℝ} (hM₀ : 0 ≤ M₀) (hB₀ : 0 ≤ B₀)
    (hρ₀ : ∀ i y, |ρ i y| ≤ M₀) (hdiv₀ : ∀ y, |schwartzDriftDivergence ρ y| ≤ B₀)
    (hH : 0 ≤ H) (hB : 0 ≤ B) (W : V → ℝ) (hW : ∀ y, 0 ≤ W y)
    (hρ : ∀ i y, |ρ i y| ≤ H * W y) (hdiv : ∀ y, |schwartzDriftDivergence ρ y| ≤ B * W y)
    (v : Packet) (hv : v ∈ packetFourierBand K)
    (hvW : MemLp (fun y => W y • v y) 2 vol)
    (hGrad : ∀ i, MemLp (fun y => W y • physicalBesselPartialDerivative i (C v) y) 2 vol) :
    ‖(affineCompactBandDrift hK C ρ).adjoint v‖ ≤
      (∑ i : Fin 3, H * ‖(hGrad i).toLp (fun y => W y • physicalBesselPartialDerivative i (C v) y)‖) +
        B * ‖hvW.toLp (fun y => W y • v y)‖ := by
  letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  let P := (packetFourierBand K).starProjection
  let d := physicalBesselSchwartzDrift 1 le_rfl ρ (C v)
  let q := schwartzRealL2Multiplier (schwartzDriftDivergence ρ) v
  have hEval := affineCompactBandDrift_adjoint_apply hK C hC ρ hM₀ hB₀ hρ₀ hdiv₀ v
  have hPv : P v = v := (Submodule.starProjection_eq_self_iff).mpr hv
  change (affineCompactBandDrift hK C ρ).adjoint v =
    -P (physicalBesselSchwartzDrift 1 le_rfl ρ (C (P v))) -
      P (schwartzRealL2Multiplier (schwartzDriftDivergence ρ) (P v)) at hEval
  rw [hPv] at hEval
  change (affineCompactBandDrift hK C ρ).adjoint v = -P d - P q at hEval
  rw [hEval]
  calc
    _ ≤ ‖P d‖ + ‖P q‖ := by simpa only [norm_neg] using norm_sub_le (-(P d)) (P q)
    _ ≤ ‖d‖ + ‖q‖ := add_le_add ((packetFourierBand K).norm_starProjection_apply_le d)
      ((packetFourierBand K).norm_starProjection_apply_le q)
    _ ≤ _ := norm_weightedSchwartzDrift_readout_le ρ hH hB W hW hρ hdiv v (C v) hvW hGrad

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4500000 in
/-- On a reference packet in the solenoidal band, the actual signed
    affine adjoint differs from its diffusion by weighted drift and strain. -/
theorem norm_affineProjectedAdjoint_sub_diffusion_le_weighted
    {K : Set V} (hK : IsCompact K) (C : Packet →L[ℝ] Packet)
    (hC : ∀ v ∈ packetFourierBand K, RepresentsFourierSobolev 1 v (C v))
    (F : Space ≃L[ℝ] Space) (F' : Space →L[ℝ] Space)
    (ρ : Fin 3 → 𝓢(V, ℝ)) {M₀ B₀ H B : ℝ} (hM₀ : 0 ≤ M₀) (hB₀ : 0 ≤ B₀)
    (hρ₀ : ∀ i y, |ρ i y| ≤ M₀) (hdiv₀ : ∀ y, |schwartzDriftDivergence ρ y| ≤ B₀)
    (hH : 0 ≤ H) (hB : 0 ≤ B) (W : V → ℝ) (hW : ∀ y, 0 ≤ W y)
    (hρ : ∀ i y, |ρ i y| ≤ H * W y) (hdiv : ∀ y, |schwartzDriftDivergence ρ y| ≤ B * W y)
    (v : Packet) (hv : v ∈ annularEuclideanSolenoidalBand K)
    (hvW : MemLp (fun y => W y • v y) 2 vol)
    (hGrad : ∀ i, MemLp (fun y => W y • physicalBesselPartialDerivative i (C v) y) 2 vol)
    (A Diff : Packet →L[ℝ] Packet) :
    letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
    let G := affinePhysicalLeray (affineFrameInverseTranspose F)
    let S := affineFramePacketStretch F F'
    let R := affineCompactBandDrift hK C ρ
    A.adjoint v = Diff v + P (L (-G.adjoint (S.adjoint (L (P v))) + G.adjoint (R.adjoint (L (P v))))) →
    ‖A.adjoint v - Diff v‖ ≤ ‖G‖ *
      ((∑ i : Fin 3, H * ‖(hGrad i).toLp (fun y => W y • physicalBesselPartialDerivative i (C v) y)‖) +
        B * ‖hvW.toLp (fun y => W y • v y)‖ + ‖S‖ * ‖v‖) := by
  letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P L G S R hFormula
  obtain ⟨hband, hLv⟩ := mem_annularEuclideanSolenoidalBand.mp hv
  have hPv : P v = v := (Submodule.starProjection_eq_self_iff).mpr hband
  have hR := norm_affineCompactBandDrift_adjoint_le_weighted hK C hC ρ hM₀ hB₀ hρ₀ hdiv₀
    hH hB W hW hρ hdiv v hband hvW hGrad
  have hS : ‖S.adjoint v‖ ≤ ‖S‖ * ‖v‖ := realAdjoint_apply_norm_le S v
  let d := R.adjoint v - S.adjoint v
  have heq : A.adjoint v - Diff v = P (L (G.adjoint d)) := by
    rw [hFormula, hPv, hLv, add_sub_cancel_left]
    dsimp only [d]
    rw [map_sub, sub_eq_neg_add]
  rw [heq]
  calc
    _ ≤ ‖L (G.adjoint d)‖ := (packetFourierBand K).norm_starProjection_apply_le _
    _ ≤ ‖G.adjoint d‖ := by
      simpa only [one_mul] using L.le_of_opNorm_le norm_affineEuclideanLeray_le_one (G.adjoint d)
    _ ≤ ‖G‖ * ‖d‖ := realAdjoint_apply_norm_le G d
    _ ≤ _ := mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hR hS)) (norm_nonneg _)

#print axioms norm_affineCompactBandDrift_adjoint_le_weighted
#print axioms norm_affineProjectedAdjoint_sub_diffusion_le_weighted

end NavierStokes
