import AffineCompactBandSymbol

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)
local notation "Idx" => (Fin 3 × Fin 3)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

/-- The coefficients of the inverse-frame diffusion quadratic form. -/
noncomputable def affineBandDiffusionCoefficient (ν : ℝ) (B : V →L[ℝ] V) (q : Idx) : ℝ :=
  ν * (2 * Real.pi) ^ 2 * ∑ k : Fin 3,
    (B (EuclideanSpace.basisFun (Fin 3) ℝ k)) q.1 *
      (B (EuclideanSpace.basisFun (Fin 3) ℝ k)) q.2

/-- The finite coefficient expansion agrees with the affine diffusion
    symbol at every frequency. -/
theorem affineBandDiffusionCoefficient_expansion
    (ν : ℝ) (A : V ≃L[ℝ] V) (ξ : V) :
    (∑ q : Idx, affineBandDiffusionCoefficient ν A.symm.toContinuousLinearMap q *
      (ξ q.1 * ξ q.2)) = ν * (-affineMetricDiffusionSymbol A ξ) := by
  unfold affineBandDiffusionCoefficient
  simp only [affineMetricDiffusionSymbol, neg_neg]
  change (∑ q : Idx, (ν * (2 * Real.pi) ^ 2 * ∑ k : Fin 3,
      (A.symm (EuclideanSpace.basisFun (Fin 3) ℝ k)) q.1 *
        (A.symm (EuclideanSpace.basisFun (Fin 3) ℝ k)) q.2) * (ξ q.1 * ξ q.2)) =
    ν * ((2 * Real.pi) ^ 2 * ∑ k : Fin 3,
      ⟪ξ, A.symm (EuclideanSpace.basisFun (Fin 3) ℝ k)⟫_ℝ ^ 2)
  have hreal (a b : ℝ) : ⟪a, b⟫_ℝ = a * b := by
    simpa using (RCLike.inner_apply' a b)
  simp [Fintype.sum_prod_type, Fin.sum_univ_succ, PiLp.inner_apply, hreal]
  <;> ring

set_option maxHeartbeats 5000000 in
/-- A single family of bounded operators realizes the moving affine
    diffusion and varies continuously with the inverse frame. -/
theorem exists_continuousOn_affineBandDiffusion
    {K : Set V} (hK : IsCompact K) {J : Set ℝ} (ν : ℝ)
    (A : ℝ → V ≃L[ℝ] V)
    (hAinv : ContinuousOn (fun t => (A t).symm.toContinuousLinearMap) J) :
    ∃ D : ℝ → Packet →L[ℝ] Packet, ContinuousOn D J ∧
      ∀ t ∈ J, ∀ u ∈ packetFourierBand K, ∀ᵐ ξ ∂vol,
        (𝓕 (D t u) : Packet) ξ =
          ((ν * (-affineMetricDiffusionSymbol (A t) ξ) : ℝ) : ℂ) • (𝓕 u : Packet) ξ := by
  let m (q : Idx) (ξ : V) := ξ q.1 * ξ q.2
  have hm (q : Idx) : Continuous (m q) :=
    (EuclideanSpace.proj q.1 : V →L[ℝ] ℝ).continuous.mul
      (EuclideanSpace.proj q.2 : V →L[ℝ] ℝ).continuous
  obtain ⟨D, hD, hsum⟩ := exists_compactBand_finiteSymbol_family hK m hm
  let c (t : ℝ) (q : Idx) := affineBandDiffusionCoefficient ν (A t).symm.toContinuousLinearMap q
  let S (t : ℝ) := ∑ q : Idx, c t q • D q
  have hc (q : Idx) : ContinuousOn (fun t => c t q) J := by
    have hcoord (k i : Fin 3) : ContinuousOn
        (fun t => ((A t).symm.toContinuousLinearMap (EuclideanSpace.basisFun (Fin 3) ℝ k)) i) J :=
      (EuclideanSpace.proj i : V →L[ℝ] ℝ).continuous.comp_continuousOn
        (hAinv.clm_apply continuousOn_const)
    exact continuousOn_const.mul (continuousOn_finset_sum _ fun k _ => (hcoord k q.1).mul (hcoord k q.2))
  have hS : ContinuousOn S J :=
    continuousOn_finset_sum _ fun q _ => (hc q).smul continuousOn_const
  refine ⟨S, hS, ?_⟩
  intro t ht u hu
  have hs := hsum (c t) u hu
  filter_upwards [hs] with ξ hξ
  change (𝓕 (S t u) : Packet) ξ =
    ((ν * (-affineMetricDiffusionSymbol (A t) ξ) : ℝ) : ℂ) • (𝓕 u : Packet) ξ
  change (𝓕 (S t u) : Packet) ξ = (∑ q : Idx, c t q * m q ξ) • (𝓕 u : Packet) ξ at hξ
  rw [hξ, show (∑ q : Idx, c t q * m q ξ) = ν * (-affineMetricDiffusionSymbol (A t) ξ) from
    affineBandDiffusionCoefficient_expansion ν (A t) ξ]
  rfl

set_option maxHeartbeats 5000000 in
/-- The continuous moving-frame realization retains one uniform affine
    metric gap over the interval when the frame stays bounded. -/
theorem exists_continuousOn_affineBandDiffusion_metric_gap
    {K : Set V} (hK : IsCompact K) {J : Set ℝ} {r E ν κ : ℝ}
    (A : ℝ → V ≃L[ℝ] V)
    (hAinv : ContinuousOn (fun t => (A t).symm.toContinuousLinearMap) J)
    (hr : 0 ≤ r) (hE : 0 < E) (hν : 0 ≤ ν)
    (hframe : ∀ t ∈ J, ‖(A t).toContinuousLinearMap‖ ≤ E)
    (hbandRadius : ∀ ξ ∈ K, r ≤ ‖ξ‖)
    (hbudget : κ * E ^ 2 ≤ ν * ((2 * Real.pi) ^ 2 * r ^ 2)) :
    ∃ D : ℝ → Packet →L[ℝ] Packet, ContinuousOn D J ∧
      ∀ t ∈ J, ∀ (e : Space ≃L[ℝ] Space) (u : Packet), u ∈ packetFourierBand K →
        κ * ‖affineFramePacketMetric e u‖ ^ 2 ≤
          ⟪affineFramePacketMetric e u, affineFramePacketMetric e (D t u)⟫_ℝ := by
  obtain ⟨D, hD, hsymbol⟩ := exists_continuousOn_affineBandDiffusion hK ν A hAinv
  refine ⟨D, hD, ?_⟩
  intro t ht e u hu
  exact affineFrame_metric_diffusion_gap (A t) hr hE (hframe t ht) hν hbandRadius hbudget
    e u (D t u) hu (hsymbol t ht u hu)

end NavierStokes
