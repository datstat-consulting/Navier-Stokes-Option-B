import PeriodicAffineFiniteRetainedSource
import PeriodicAffinePhysicalWorkIntervalTimeChange
import PeriodicAffinePhysicalLargeInputPayment

open Filter MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace Topology

namespace NavierStokes

local instance : IsScalarTower ℝ ℂ PhysicalPeriodicSource := IsScalarTower.restrictScalars ℝ ℂ _

set_option maxHeartbeats 6800000 in
/-- The finite retained source on the normalized window has the same
    signed work as the two cutoffs of the physically normalized source
    on the actual owned prefix. -/
theorem integral_physicalTime_twoSidedInput_finite_work
    {left right origin s t M R k : ℝ} (scale : ℝˣ) (hscale : 1 ≤ (scale : ℝ)) (hM : 0 ≤ M)
    (hs : s ∈ Icc left right) (ht : t ∈ Icc left right) (hst : s ≤ t)
    (e : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space) (θ : ℝ → Space → Space)
    (S : Set WaveVector) (g F : ℝ → PhysicalPeriodicSource)
    (hG : ∀ τ ∈ Icc left right, AffineHighDerivativeSourceBundle (scale : ℝ) (e τ) (center τ) (θ τ) S (g τ)) :
    let K := affineRetainedInputModes M R
    let N := K.filter (fun n => n ∈ S)
    let clock := physicalTime scale origin
    let G (x : ℝ) := k • ((((scale : ℝ) : ℂ) ^ 2) • g (normalizedTime scale origin x))
    let G₁ (x : ℝ) := G x - cutoffL2 (measurableSet_physicalLargeInputSet R) (G x)
    let G₂ (x : ℝ) := G₁ x - cutoffL2 (measurableSet_physicalSmallInputSet M) (G₁ x)
    (∫ x in Ioc (clock s) (clock t), (⟪G₂ x, F x⟫_ℂ).re) =
      k * ∫ τ in Ioc s t, (∑ ji : Fin 3 × Fin 3,
        ⟪finitePeriodicSourceTest 1 ((N.product {ji.1}).product (K.product {ji.2}))
          (affineHighDerivativeKernel (scale : ℝ) (e τ) (center τ) (θ τ) S ji.1 ji.2), F (clock τ)⟫_ℂ).re := by
  intro K N clock G G₁ G₂
  let A := measurableSet_physicalLargeInputSet R
  let B := measurableSet_physicalSmallInputSet M
  let g₁ (τ : ℝ) := g τ - cutoffL2 A (g τ)
  let g₂ (τ : ℝ) := g₁ τ - cutoffL2 B (g₁ τ)
  let W (τ : ℝ) := (∑ ji : Fin 3 × Fin 3,
    ⟪finitePeriodicSourceTest 1 ((N.product {ji.1}).product (K.product {ji.2}))
      (affineHighDerivativeKernel (scale : ℝ) (e τ) (center τ) (θ τ) S ji.1 ji.2), F (clock τ)⟫_ℂ).re
  have hWork (τ : ℝ) (hτ : τ ∈ Icc left right) : W τ = (⟪g₂ τ, F (clock τ)⟫_ℂ).re := by
    have hfinite := (hG τ hτ).twoSidedInput_remainder_eq_finite hM (R := R)
    change g₂ τ = _ at hfinite
    rw [hfinite, sum_inner]
  have hMask (x : ℝ) :
      G₂ x = k • ((((scale : ℝ) : ℂ) ^ 2) • g₂ (normalizedTime scale origin x)) := by
    simp only [G₂, G₁, G, g₂, g₁, RCLike.real_smul_eq_coe_smul (K := ℂ),
      cutoffL2_smul_physicalSource, ← smul_sub]
  have hscaleWork (x : ℝ) :
      (⟪G₂ x, F x⟫_ℂ).re =
        k * (⟪(((scale : ℝ) : ℂ) ^ 2) • g₂ (normalizedTime scale origin x), F x⟫_ℂ).re := by
    rw [hMask, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    change (⟪(k : ℂ) • _, F x⟫_ℂ).re = _
    rw [inner_smul_left, Complex.conj_ofReal, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  change (∫ x in Ioc (clock s) (clock t), (⟪G₂ x, F x⟫_ℂ).re) = k * ∫ τ in Ioc s t, W τ
  simp_rw [hscaleWork]
  rw [integral_const_mul]
  exact congrArg (k * ·) (integral_physicalTime_source_eq_work_on_interval scale hscale hs ht hst W g₂ F hWork)

#print axioms integral_physicalTime_twoSidedInput_finite_work

end NavierStokes
