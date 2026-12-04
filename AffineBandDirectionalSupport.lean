import AffineBesselDirection
import FourierBandComplementSupport

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)
private theorem detectorScalarTower : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
/-- Reconstructing a directional derivative from a band-limited velocity
    preserves the velocity's Fourier band. -/
theorem physicalBesselDirectionalDerivative_mem_packetFourierBand
    {K : Set V} (hK : IsCompact K) (d : V) {w z : Packet}
    (hw : w ∈ packetFourierBand K) (hz : RepresentsFourierSobolev 1 w z) :
    @physicalBesselDirectionalDerivative C³ _ _ _ detectorScalarTower 1 le_rfl d z ∈ packetFourierBand K := by
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  let P := (packetFourierBand K).starProjection
  let T : Packet →L[ℝ] Packet := @besselDirectionalFlux C³ _ _ _ detectorScalarTower 1 le_rfl d
  let v : Packet := @physicalBesselDirectionalDerivative C³ _ _ _ detectorScalarTower 1 le_rfl d z
  let q := v - P v
  have hq : q ∈ packetFourierBand Kᶜ := packetFourierBand_projection_complement_support hK v
  let Q (i : Fin 3) : Packet := d i • q
  let F (i : Fin 3) : Packet := @besselFluxDerivative C³ _ _ _ detectorScalarTower 1 le_rfl i (Q i)
  have hQ (i : Fin 3) : Q i ∈ packetFourierBand Kᶜ :=
    (packetFourierBand Kᶜ).smul_mem _ hq
  have hF (i : Fin 3) : ∀ᵐ ξ ∂vol, ξ ∈ K → (F i) ξ = 0 := by
    filter_upwards [@coeFn_besselFluxDerivative C³ _ _ _ detectorScalarTower 1 le_rfl i (Q i), hQ i] with ξ hξ hsup hξK
    rw [show F i ξ = _ from hξ, hsup (fun h => h hξK), smul_zero]
  have hT : ∀ᵐ ξ ∂vol, ξ ∈ K → (T q) ξ = 0 := by
    have heq : T q = F 0 + F 1 + F 2 := by
      change @besselFluxDivergence C³ _ _ _ detectorScalarTower 1 le_rfl Q = _
      simp only [besselFluxDivergence, Fin.sum_univ_three, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, F]
    rw [heq]
    filter_upwards [Lp.coeFn_add (F 0 + F 1) (F 2), Lp.coeFn_add (F 0) (F 1),
      hF 0, hF 1, hF 2] with ξ hadd hadd' h₀ h₁ h₂ hξ
    rw [hadd]
    change (F 0 + F 1) ξ + F 2 ξ = 0
    rw [hadd']
    change F 0 ξ + F 1 ξ + F 2 ξ = 0
    simp only [h₀ hξ, h₁ hξ, h₂ hξ, add_zero]
  have hz₀ : ∀ᵐ ξ ∂vol, ξ ∉ K → z ξ = 0 := by
    filter_upwards [hz, hw] with ξ hξ hsup hξK
    rw [hξ, hsup hξK, smul_zero]
  have horth : ⟪T q, z⟫_ℂ = 0 := by
    rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [hT, hz₀] with ξ hTξ hzξ
    by_cases hξ : ξ ∈ K
    · rw [hTξ hξ, inner_zero_left]
      rfl
    · rw [hzξ hξ, inner_zero_right]
      rfl
  have hqv : ⟪q, v⟫_ℝ = 0 := by
    change ⟪q, (-T.adjoint) z⟫_ℝ = 0
    rw [ContinuousLinearMap.neg_apply, inner_neg_right, ContinuousLinearMap.adjoint_inner_right]
    change -(⟪T q, z⟫_ℂ).re = 0
    rw [horth, Complex.zero_re, neg_zero]
  have hqP : ⟪q, P v⟫_ℝ = 0 := by
    exact congrArg Complex.re
      (packetFourierBand_disjoint_inner_zero disjoint_compl_left hq
        ((packetFourierBand K).starProjection_apply_mem v))
  have hzero : q = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    change ⟪q, v - P v⟫_ℝ = 0
    rw [inner_sub_right, hqv, hqP, sub_zero]
  have hv : v = P v := sub_eq_zero.mp hzero
  rw [show @physicalBesselDirectionalDerivative C³ _ _ _ detectorScalarTower 1 le_rfl d z = v from rfl, hv]
  exact (packetFourierBand K).starProjection_apply_mem v

end NavierStokes
