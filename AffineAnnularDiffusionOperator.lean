import AffineFrameDiffusionGap
import AffineAnnularEnergyTest

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxHeartbeats 4000000 in
/-- A continuous scalar symbol has a bounded realization which agrees with
    the corresponding Fourier multiplier on a compact spectral band. -/
theorem exists_compactBand_scalarFourierOperator {K : Set V} (hK : IsCompact K)
    (m : V → ℝ) (hm : Continuous m) :
    ∃ D : Packet →L[ℝ] Packet, ∀ u ∈ packetFourierBand K,
      ∀ᵐ ξ ∂vol, (𝓕 (D u) : Packet) ξ = (m ξ : ℂ) • (𝓕 u : Packet) ξ := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hm.continuousOn
  let R := max 0 C
  have hR : 0 ≤ R := le_max_left _ _
  let p := K.indicator m
  let W (ξ : V) := p ξ • ContinuousLinearMap.id ℝ C³
  have hp : Measurable p := hm.measurable.indicator hK.isClosed.measurableSet
  have hW : AEStronglyMeasurable W vol := hp.aestronglyMeasurable.smul aestronglyMeasurable_const
  have hb : ∀ᵐ ξ ∂vol, ‖W ξ‖ ≤ R := by
    refine Eventually.of_forall fun ξ => ?_
    have hmul : ‖W ξ‖ ≤ ‖p ξ‖ := by
      rw [show W ξ = p ξ • ContinuousLinearMap.id ℝ C³ from rfl, norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le
    refine hmul.trans ?_
    by_cases hx : ξ ∈ K
    · rw [show p ξ = m ξ from indicator_of_mem hx _]
      exact (hC ξ hx).trans (le_max_right _ _)
    · rw [show p ξ = 0 from indicator_of_notMem hx _, norm_zero]
      exact hR
  let M := pointwiseL2Operator W hW hR hb
  let T := (Lp.fourierTransformₗᵢ V C³).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  let S := (Lp.fourierTransformₗᵢ V C³).symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  let D := S.comp (M.comp T)
  refine ⟨D, ?_⟩
  intro u hu
  have hFourier : (𝓕 (D u) : Packet) = M (𝓕 u) :=
    (Lp.fourierTransformₗᵢ V C³).apply_symm_apply _
  rw [hFourier]
  change ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 u : Packet) ξ = 0 at hu
  filter_upwards [coeFn_pointwiseL2Operator hW hR hb (𝓕 u), hu] with ξ hξ hzero
  rw [hξ]
  change p ξ • (𝓕 u : Packet) ξ = (m ξ : ℂ) • (𝓕 u : Packet) ξ
  by_cases hx : ξ ∈ K
  · rw [show p ξ = m ξ from indicator_of_mem hx _]
    rfl
  · rw [hzero hx]
    exact (smul_zero (p ξ) : (p ξ : ℝ) • (0 : C³) = 0).trans
      ((smul_zero (m ξ : ℂ) : (m ξ : ℂ) • (0 : C³) = 0).symm)

/-- The positive affine diffusion symbol therefore defines a bounded
    operator on a compact annulus, with no global diffusion boundedness
    assumption. -/
theorem exists_affineAnnularDiffusionOperator {K : Set V} (hK : IsCompact K)
    (A : V ≃L[ℝ] V) (ν : ℝ) :
    ∃ D : Packet →L[ℝ] Packet, ∀ u ∈ packetFourierBand K,
      ∀ᵐ ξ ∂vol, (𝓕 (D u) : Packet) ξ =
        ((ν * (-affineMetricDiffusionSymbol A ξ) : ℝ) : ℂ) • (𝓕 u : Packet) ξ := by
  apply exists_compactBand_scalarFourierOperator hK
  unfold affineMetricDiffusionSymbol
  fun_prop

set_option maxHeartbeats 4000000 in
/-- The constructed band diffusion operator satisfies the affine metric
    coercivity estimate on every packet in the annulus. -/
theorem exists_affineAnnularDiffusionOperator_metric_gap
    {K : Set V} (hK : IsCompact K) {r E ν κ : ℝ} (A : V ≃L[ℝ] V)
    (hr : 0 ≤ r) (hE : 0 < E) (hframe : ‖A.toContinuousLinearMap‖ ≤ E) (hν : 0 ≤ ν)
    (hbandRadius : ∀ ξ ∈ K, r ≤ ‖ξ‖)
    (hbudget : κ * E ^ 2 ≤ ν * ((2 * Real.pi) ^ 2 * r ^ 2)) :
    ∃ D : Packet →L[ℝ] Packet, ∀ (e : Space ≃L[ℝ] Space) (u : Packet),
      u ∈ packetFourierBand K →
      κ * ‖affineFramePacketMetric e u‖ ^ 2 ≤
        ⟪affineFramePacketMetric e u, affineFramePacketMetric e (D u)⟫_ℝ := by
  obtain ⟨D, hD⟩ := exists_affineAnnularDiffusionOperator hK A ν
  refine ⟨D, fun e u hu => ?_⟩
  exact affineFrame_metric_diffusion_gap A hr hE hframe hν hbandRadius hbudget e u (D u) hu (hD u hu)

end NavierStokes
