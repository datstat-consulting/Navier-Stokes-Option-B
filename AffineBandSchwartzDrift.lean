import AffineSobolevDriftSkew
import AffineBandlimitedRegularity

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)
local notation "Field" => 𝓢(V, C³)

local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxHeartbeats 5000000 in
/-- One bounded Sobolev-coordinate operator realizes every Schwartz drift
    on a compact band. The realization is skew for divergence-free drifts
    and varies continuously with the drift coefficients. -/
theorem exists_compactBand_schwartzDriftOperator {K : Set V} (hK : IsCompact K) :
    ∃ B : Packet →L[ℝ] Packet,
      (∀ u ∈ packetFourierBand K, RepresentsFourierSobolev 1 u (B u)) ∧
      (∀ (ρ : Fin 3 → 𝓢(V, ℝ)) (f : Field), f.toLp 2 vol ∈ packetFourierBand K →
        (physicalBesselSchwartzDrift 1 le_rfl ρ).comp B (f.toLp 2 vol) =
          (schwartzDriftTransport ρ f).toLp 2 vol) ∧
      (∀ (ρ : Fin 3 → 𝓢(V, ℝ)), (∀ x, schwartzDriftDivergence ρ x = 0) →
        ∀ u ∈ packetFourierBand K,
          ⟪u, (physicalBesselSchwartzDrift 1 le_rfl ρ).comp B u⟫_ℝ = 0) ∧
      ∀ {J : Set ℝ} (ρ : ℝ → Fin 3 → 𝓢(V, ℝ)), ContinuousOn ρ J →
        ContinuousOn (fun t => (physicalBesselSchwartzDrift 1 le_rfl (ρ t)).comp B) J := by
  obtain ⟨C, hC, B, hB, hrep⟩ := exists_packetFourierBand_sobolevOperator hK 1
  refine ⟨B, hrep, ?_, ?_, ?_⟩
  · intro ρ f hf
    exact physicalBesselSchwartzDrift_apply_schwartz le_rfl ρ f (hrep _ hf)
  · intro ρ hdiv u hu
    let M := ∑ i : Fin 3, SchwartzMap.seminorm ℝ 0 0 (ρ i)
    have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => apply_nonneg _ _
    have hρ (i : Fin 3) (x : V) : |ρ i x| ≤ M := by
      rw [← Real.norm_eq_abs]
      exact (SchwartzMap.norm_le_seminorm ℝ (ρ i) x).trans
        (Finset.single_le_sum (fun j _ => apply_nonneg _ _) (Finset.mem_univ i))
    exact real_inner_physicalBesselSchwartzDrift_self ρ hM hρ hdiv (hrep u hu)
  · intro J ρ hρ
    have hmul : Continuous (fun a : 𝓢(V, ℝ) => schwartzRealL2Multiplier a) :=
      continuous_schwartzRealL2Multiplier continuous_id
    have hL : ContinuousOn (fun t => physicalBesselSchwartzDrift 1 le_rfl (ρ t)) J := by
      change ContinuousOn (fun t => ∑ i : Fin 3,
        (schwartzRealL2Multiplier (ρ t i)).comp
          (@physicalBesselDirectionalDerivative C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³)
            1 le_rfl (EuclideanSpace.basisFun (Fin 3) ℝ i))) J
      exact continuousOn_finset_sum _ fun i _ =>
        (hmul.comp_continuousOn ((continuous_apply i).comp_continuousOn hρ)).clm_comp continuousOn_const
    exact hL.clm_comp continuousOn_const

end NavierStokes
