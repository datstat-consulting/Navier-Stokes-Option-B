import AffineBandGeneratorBounds

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet

private theorem affineDiffusion_directions_eq_norm (A : V ≃L[ℝ] V) (ξ : V) :
    (∑ i : Fin 3, ⟪ξ, A.symm (EuclideanSpace.basisFun (Fin 3) ℝ i)⟫_ℝ ^ 2) =
      ‖A.symm.toContinuousLinearMap.adjoint ξ‖ ^ 2 := by
  let D := A.symm.toContinuousLinearMap.adjoint
  have hcoord (i : Fin 3) :
      ⟪ξ, A.symm (EuclideanSpace.basisFun (Fin 3) ℝ i)⟫_ℝ = (D ξ) i := by
    have h := ContinuousLinearMap.adjoint_inner_right A.symm.toContinuousLinearMap
      (EuclideanSpace.basisFun (Fin 3) ℝ i) ξ
    calc
      _ = ⟪A.symm (EuclideanSpace.basisFun (Fin 3) ℝ i), ξ⟫_ℝ := real_inner_comm _ _
      _ = ⟪EuclideanSpace.basisFun (Fin 3) ℝ i, D ξ⟫_ℝ := h.symm
      _ = _ := by
        simpa only [EuclideanSpace.basisFun_apply, map_one, one_mul] using
          (EuclideanSpace.inner_single_left (𝕜 := ℝ) i 1 (D ξ))
  rw [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro i _
  rw [hcoord, Real.norm_eq_abs, sq_abs]

/-- The diffusion symbol is uniformly bounded on a bounded annulus when
    the inverse affine frame and the viscosity are bounded. -/
theorem norm_affineMetricDiffusionSymbol_upper
    (A : V ≃L[ℝ] V) (ξ : V) {ν E R : ℝ}
    (hν : 0 ≤ ν) (hE : 0 ≤ E) (hR : 0 ≤ R)
    (hframe : ‖A.symm.toContinuousLinearMap‖ ≤ E) (hξ : ‖ξ‖ ≤ R) :
    ‖((ν * (-affineMetricDiffusionSymbol A ξ) : ℝ) : ℂ)‖ ≤
      ν * (2 * Real.pi) ^ 2 * (E * R) ^ 2 := by
  have hD : ‖A.symm.toContinuousLinearMap.adjoint ξ‖ ≤ E * R := by
    have h := A.symm.toContinuousLinearMap.adjoint.le_opNorm ξ
    rw [ContinuousLinearMap.adjoint.norm_map] at h
    exact h.trans (mul_le_mul hframe hξ (norm_nonneg _) hE)
  have hsq : ‖A.symm.toContinuousLinearMap.adjoint ξ‖ ^ 2 ≤ (E * R) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hD 2
  have hnonneg : 0 ≤ ν * (-affineMetricDiffusionSymbol A ξ) := by
    simp only [affineMetricDiffusionSymbol, neg_neg, affineDiffusion_directions_eq_norm]
    positivity
  rw [Complex.norm_real, Real.norm_of_nonneg hnonneg]
  simp only [affineMetricDiffusionSymbol, neg_neg, affineDiffusion_directions_eq_norm]
  have h := mul_le_mul_of_nonneg_left hsq (mul_nonneg hν (sq_nonneg (2 * Real.pi)))
  simpa only [mul_assoc] using h

/-- Any realization of affine diffusion on a compact band obeys the
    uniform upper bound determined by its symbol. -/
theorem norm_affineBandDiffusion_le
    {K : Set V} (A : V ≃L[ℝ] V) {ν E R : ℝ}
    (hν : 0 ≤ ν) (hE : 0 ≤ E) (hR : 0 ≤ R)
    (hframe : ‖A.symm.toContinuousLinearMap‖ ≤ E) (hK : ∀ ξ ∈ K, ‖ξ‖ ≤ R)
    (D : Packet →L[ℝ] Packet)
    (hD : ∀ u ∈ packetFourierBand K, ∀ᵐ ξ ∂vol,
      (𝓕 (D u) : Packet) ξ = ((ν * (-affineMetricDiffusionSymbol A ξ) : ℝ) : ℂ) • (𝓕 u : Packet) ξ)
    (u : Packet) (hu : u ∈ packetFourierBand K) :
    ‖D u‖ ≤ (ν * (2 * Real.pi) ^ 2 * (E * R) ^ 2) * ‖u‖ := by
  apply norm_compactBand_symbol_le D (fun ξ => ((ν * (-affineMetricDiffusionSymbol A ξ) : ℝ) : ℂ))
    (by positivity) (fun ξ hξ => norm_affineMetricDiffusionSymbol_upper A ξ hν hE hR hframe (hK ξ hξ)) hD u hu

end NavierStokes
