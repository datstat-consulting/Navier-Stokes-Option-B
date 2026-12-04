import AffineBandDriftLeakage
import AffineSobolevDriftAdjoint
import AffineBandGeneratorBounds

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)
local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

private theorem representsFourierSobolev_sub {s : ℝ} {u v z w : Packet}
    (hu : RepresentsFourierSobolev s u z) (hv : RepresentsFourierSobolev s v w) :
    RepresentsFourierSobolev s (u - v) (z - w) := by
  let F := Lp.fourierTransformₗᵢ V C³
  have hF : (𝓕 (u - v) : Packet) = 𝓕 u - 𝓕 v := by
    change F (u - v) = F u - F v
    rw [map_sub]
  change ∀ᵐ ξ ∂vol, (z - w) ξ = annularSobolevWeight s ξ • (𝓕 (u - v) : Packet) ξ
  rw [hF]
  filter_upwards [hu, hv, Lp.coeFn_sub z w, Lp.coeFn_sub (𝓕 u : Packet) (𝓕 v : Packet)]
    with ξ huξ hvξ hzw hFuv
  change (z - w) ξ = z ξ - w ξ at hzw
  change ((𝓕 u : Packet) - 𝓕 v) ξ = (𝓕 u : Packet) ξ - (𝓕 v : Packet) ξ at hFuv
  rw [hzw, hFuv, huξ, hvξ]
  exact (smul_sub (annularSobolevWeight s ξ) ((𝓕 u : Packet) ξ) ((𝓕 v : Packet) ξ)).symm

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
/-- The order-one leakage commutator transposes its derivative to the
    annular test, leaving only the off-band velocity in the state slot. -/
theorem affineBand_commutator_eq_offBandDetector
    {K : Set V} (hK : IsCompact K) (C : Packet →L[ℝ] Packet)
    (hC : ∀ v ∈ packetFourierBand K, RepresentsFourierSobolev 1 v (C v))
    (ρ : Fin 3 → 𝓢(V, ℝ)) {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hρ : ∀ i x, |ρ i x| ≤ M) (hdiv : ∀ x, |schwartzDriftDivergence ρ x| ≤ B)
    (u s w : Packet) (hs : RepresentsFourierSobolev 1 u s) (hw : w ∈ packetFourierBand K) :
    letI : CompleteSpace (packetFourierBand K) :=
      (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    let detector := physicalBesselSchwartzDrift 1 le_rfl ρ (C w) +
      schwartzRealL2Multiplier (schwartzDriftDivergence ρ) w
    ⟪P (physicalBesselSchwartzDrift 1 le_rfl ρ (s - C (P u))), w⟫_ℝ =
      -⟪u - P u, detector⟫_ℝ := by
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P detector
  have hP : P.adjoint = P := (packetFourierBand K).starProjection_isSymmetric.clm_adjoint_eq
  have hPw : P w = w := (Submodule.starProjection_eq_self_iff).2 hw
  have hsub : RepresentsFourierSobolev 1 (u - P u) (s - C (P u)) :=
    representsFourierSobolev_sub hs (hC (P u) ((packetFourierBand K).starProjection_apply_mem u))
  have hpair (x : Packet) : ⟪P x, w⟫_ℝ = ⟪x, w⟫_ℝ := by
    have h := ContinuousLinearMap.adjoint_inner_right P x w
    rw [hP, hPw] at h
    exact h.symm
  rw [hpair]
  have h := real_inner_physicalBesselSchwartzDrift_adjoint ρ hM hB hρ hdiv hsub (hC w hw)
  dsimp only [detector]
  rw [inner_add_right]
  linarith only [h]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
/-- The transposed commutator is bounded by the off-band state norm and
    an explicit detector constant depending only on coefficient bounds. -/
theorem affineBand_commutator_le_offBand
    {K : Set V} (hK : IsCompact K) (C : Packet →L[ℝ] Packet)
    (hC : ∀ v ∈ packetFourierBand K, RepresentsFourierSobolev 1 v (C v))
    (ρ : Fin 3 → 𝓢(V, ℝ)) {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hρ : ∀ i x, |ρ i x| ≤ M) (hdiv : ∀ x, |schwartzDriftDivergence ρ x| ≤ B)
    (u s w : Packet) (hs : RepresentsFourierSobolev 1 u s) (hw : w ∈ packetFourierBand K) :
    letI : CompleteSpace (packetFourierBand K) :=
      (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    |⟪P (physicalBesselSchwartzDrift 1 le_rfl ρ (s - C (P u))), w⟫_ℝ| ≤
      ((9 * (2 * Real.pi) * M) * ‖C‖ + B) * ‖w‖ * ‖u - P u‖ := by
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P
  let d := physicalBesselSchwartzDrift 1 le_rfl ρ (C w) +
    schwartzRealL2Multiplier (schwartzDriftDivergence ρ) w
  have hd : ‖d‖ ≤ ((9 * (2 * Real.pi) * M) * ‖C‖ + B) * ‖w‖ := by
    calc
      _ ≤ ‖physicalBesselSchwartzDrift 1 le_rfl ρ (C w)‖ +
          ‖schwartzRealL2Multiplier (schwartzDriftDivergence ρ) w‖ := norm_add_le _ _
      _ ≤ (9 * (2 * Real.pi) * M) * ‖C w‖ + B * ‖w‖ :=
        add_le_add (norm_physicalBesselSchwartzDrift_le_of_bound ρ hM hρ _)
          (norm_schwartzRealL2Multiplier_le_of_bound _ hB hdiv _)
      _ ≤ (9 * (2 * Real.pi) * M) * (‖C‖ * ‖w‖) + B * ‖w‖ := by
        have hfactor : 0 ≤ 9 * (2 * Real.pi) * M := by positivity
        have hterm := mul_le_mul_of_nonneg_left (C.le_opNorm w) hfactor
        linarith only [hterm]
      _ = _ := by ring
  rw [affineBand_commutator_eq_offBandDetector hK C hC ρ hM hB hρ hdiv u s w hs hw, abs_neg]
  calc
    _ ≤ ‖u - P u‖ * ‖d‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖u - P u‖ * (((9 * (2 * Real.pi) * M) * ‖C‖ + B) * ‖w‖) :=
      mul_le_mul_of_nonneg_left hd (norm_nonneg _)
    _ = _ := by ring

end NavierStokes
