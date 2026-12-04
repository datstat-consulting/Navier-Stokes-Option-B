import AffineMetricOrderZeroDetector
import AffineDualDriftWork
import AffineSolenoidalComplementWork
import FourierBandComplementSupport

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxHeartbeats 120000 in
private theorem compressedAdjoint_mem_submodule
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (B : Submodule ℝ H) (P G S T R : H →L[ℝ] H)
    (hP : P.adjoint = P) (hRange : ∀ x, P x ∈ B) (hT : T = P.comp (R.comp P))
    (w : H) (hS : S.adjoint w ∈ B) :
    (((S - T).comp (ContinuousLinearMap.id ℝ H - G.comp P)).adjoint) w ∈ B := by
  have hTw : T.adjoint w ∈ B := by
    simp only [hT, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply, hP]
    exact hRange _
  have hout :
      (ContinuousLinearMap.id ℝ H - G.comp P).adjoint =
        ContinuousLinearMap.id ℝ H - P.comp G.adjoint := by
    simp only [map_sub, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.adjoint_comp, hP]
  have hin : (S - T).adjoint w = S.adjoint w - T.adjoint w := by
    rw [map_sub, ContinuousLinearMap.sub_apply]
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply, hin, hout]
  rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply]
  exact B.sub_mem (B.sub_mem hS hTw) (hRange _)

set_option maxRecDepth 1024 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 200000 in
/-- The order-zero metric detector preserves the input Fourier band.
    The adjoint of the transport term and the adjoint metric correction
    both receive a final band projection. -/
theorem affineMetricOrderZeroLeakageDetector_mem_packetFourierBand
    {K : Set V} (hK : IsCompact K) (C G : Packet →L[ℝ] Packet)
    (F : Space ≃L[ℝ] Space) (F' : Space →L[ℝ] Space)
    (ρ : Fin 3 → 𝓢(V, ℝ)) {w : Packet} (hw : w ∈ packetFourierBand K) :
    letI : CompleteSpace (packetFourierBand K) :=
      (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    affineMetricOrderZeroLeakageDetector P (fun _ => G) (fun _ => affineFramePacketStretch F F')
      (fun _ => affineCompactBandDrift hK C ρ) (fun (_ : Unit) _ => w) () 0
      ∈ packetFourierBand K := by
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P
  let B := packetFourierBand K
  let S : Packet →L[ℝ] Packet := affineFramePacketStretch F F'
  let T : Packet →L[ℝ] Packet := affineCompactBandDrift hK C ρ
  let R : Packet →L[ℝ] Packet := (physicalBesselSchwartzDrift 1 le_rfl ρ).comp C
  let M := complexAffineOperator ((spatialTranspose F').comp (spatialTranspose F.symm.toContinuousLinearMap))
  have hPadj : P.adjoint = P := B.starProjection_isSymmetric.clm_adjoint_eq
  have hRange (x : Packet) : P x ∈ B := B.starProjection_apply_mem x
  have hS : S.adjoint w ∈ B := by
    have hmatrix : S.adjoint = affineMatrixLpLift M.adjoint := affinePointwiseOperator_adjoint M
    rw [hmatrix]
    exact packetFourierBand_compLpL K _ hw
  have hT : T = P.comp (R.comp P) := by
    apply ContinuousLinearMap.ext
    intro x
    rfl
  exact compressedAdjoint_mem_submodule B P G S T R hPadj hRange hT w hS

set_option maxRecDepth 1024 in
set_option maxHeartbeats 200000 in
/-- For a band-limited order-zero detector, the complementary part tests
    only the band-projected non-solenoidal state. -/
theorem solenoidalComplement_bandDetector_pairing_eq
    {K : Set V} (hK : IsCompact K) (u g : Packet) (hg : g ∈ packetFourierBand K) :
    letI : CompleteSpace (packetFourierBand K) :=
      (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    letI : CompleteSpace (annularEuclideanSolenoidalBand K) :=
      (isClosed_annularEuclideanSolenoidalBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    let Q := (annularEuclideanSolenoidalBand K).starProjection
    let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
    ⟪u, g - Q g⟫_ℝ = ⟪P (u - L u), g⟫_ℝ := by
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  letI : CompleteSpace (annularEuclideanSolenoidalBand K) :=
    (isClosed_annularEuclideanSolenoidalBand hK.isClosed.measurableSet).completeSpace_coe
  intro P Q L
  have hcompl : u - P u ∈ packetFourierBand Kᶜ :=
    packetFourierBand_projection_complement_support hK u
  have hzero : ⟪u - P u, g⟫_ℝ = 0 := congrArg Complex.re
    (packetFourierBand_disjoint_inner_zero disjoint_compl_left hcompl hg)
  have hsplit : ⟪u, g - Q g⟫_ℝ =
      ⟪u - P u, g⟫_ℝ + ⟪P (u - L u), g⟫_ℝ :=
    solenoidalComplement_detector_pairing_split hK u g
  rw [hsplit, hzero, zero_add]

end NavierStokes
