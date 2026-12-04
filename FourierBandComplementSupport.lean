import AffineBandlimitedHilbert
import PhaseSpaceCompactness

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

/-- Fourier-band packets with disjoint supports are orthogonal. -/
theorem packetFourierBand_disjoint_inner_zero
    {K J : Set V} (hdisj : Disjoint K J) {u v : Packet}
    (hu : u ∈ packetFourierBand K) (hv : v ∈ packetFourierBand J) : ⟪u, v⟫_ℂ = 0 := by
  rw [← Lp.inner_fourier_eq u v, L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [hu, hv] with ξ huξ hvξ
  by_cases hξ : ξ ∈ K
  · have hnot : ξ ∉ J := fun hj => Set.disjoint_left.mp hdisj hξ hj
    rw [hvξ hnot, inner_zero_right]
    rfl
  · rw [huξ hξ, inner_zero_left]
    rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
/-- The orthogonal complement of the Fourier-band projection is
    supported in the complementary Fourier set. -/
theorem packetFourierBand_projection_complement_support
    {K : Set V} (hK : IsCompact K) (u : Packet) :
    letI : CompleteSpace (packetFourierBand K) :=
      (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    u - P u ∈ packetFourierBand Kᶜ := by
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P
  let F := Lp.fourierTransformₗᵢ V C³
  let cut := cutoffL2 hK.isClosed.measurableSet (𝓕 u : Packet)
  let v : Packet := F.symm cut
  have hFv : (𝓕 v : Packet) = cut := F.apply_symm_apply _
  have hv : v ∈ packetFourierBand K := by
    change ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 v : Packet) ξ = 0
    rw [hFv]
    filter_upwards [ae_cutoffL2_eq hK.isClosed.measurableSet (𝓕 u : Packet)] with ξ hξ hout
    rw [show cut ξ = _ from hξ, indicator_of_notMem hout]
  have hFsub : (𝓕 (u - v) : Packet) = (𝓕 u : Packet) - cut := by
    change F (u - v) = F u - cut
    have hFv' : F v = cut := hFv
    rw [map_sub, hFv']
  have hcompl : u - v ∈ packetFourierBand Kᶜ := by
    change ∀ᵐ ξ ∂vol, ξ ∉ Kᶜ → (𝓕 (u - v) : Packet) ξ = 0
    rw [hFsub]
    filter_upwards [Lp.coeFn_sub (𝓕 u : Packet) cut,
      ae_cutoffL2_eq hK.isClosed.measurableSet (𝓕 u : Packet)] with ξ hsub hcut hout
    have hmem : ξ ∈ K := by simpa only [mem_compl_iff, not_not] using hout
    change ((𝓕 u : Packet) - cut) ξ = (𝓕 u : Packet) ξ - cut ξ at hsub
    rw [hsub, show cut ξ = _ from hcut, indicator_of_mem hmem, sub_self]
  have horthC : ⟪u - v, P (u - v)⟫_ℂ = 0 :=
    packetFourierBand_disjoint_inner_zero disjoint_compl_left hcompl ((packetFourierBand K).starProjection_apply_mem _)
  have horth : ⟪u - v, P (u - v)⟫_ℝ = 0 := congrArg Complex.re horthC
  have hPadj : P.adjoint = P := (packetFourierBand K).starProjection_isSymmetric.clm_adjoint_eq
  have hPidemp (x : Packet) : P (P x) = P x :=
    (Submodule.starProjection_eq_self_iff).2 ((packetFourierBand K).starProjection_apply_mem x)
  have hpair : ⟪u - v, P (u - v)⟫_ℝ = ‖P (u - v)‖ ^ 2 := by
    have h := ContinuousLinearMap.adjoint_inner_right P (u - v) (P (u - v))
    rw [hPadj, hPidemp, real_inner_self_eq_norm_sq] at h
    exact h
  have hzero : P (u - v) = 0 := by
    apply norm_eq_zero.mp
    have hsq : ‖P (u - v)‖ ^ 2 = 0 := hpair.symm.trans horth
    nlinarith [norm_nonneg (P (u - v))]
  have hPv : P v = v := (Submodule.starProjection_eq_self_iff).2 hv
  have hPu : P u = v := by
    rw [map_sub, hPv, sub_eq_zero] at hzero
    exact hzero
  rw [hPu]
  exact hcompl

end NavierStokes
