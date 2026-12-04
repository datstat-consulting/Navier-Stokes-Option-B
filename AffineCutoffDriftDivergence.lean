import AffineDriftCommutator

open Filter MeasureTheory Set
open scoped ContDiff ENNReal SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "∂ₛ" => LineDeriv.lineDerivOp

/-- A cutoff of a divergence-free drift acquires exactly the boundary
    contribution from differentiating the cutoff. -/
theorem schwartzCutoffDrift_divergence_of_divergence_free
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (ρ : V → V) (hρ : ContDiff ℝ ∞ ρ)
    (hdiv : ∀ x, ∑ i : Fin 3,
      fderiv ℝ (fun y => ρ y i) x (EuclideanSpace.basisFun (Fin 3) ℝ i) = 0)
    (x : V) :
    schwartzDriftDivergence (schwartzCutoffDrift χ hχ hc ρ hρ) x =
      ∑ i : Fin 3, ρ x i * fderiv ℝ χ x (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
  have hder (i : Fin 3) :
      (∂ₛ (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (schwartzCutoffDrift χ hχ hc ρ hρ i)) x =
      χ x * fderiv ℝ (fun y => ρ y i) x (EuclideanSpace.basisFun (Fin 3) ℝ i) +
        ρ x i * fderiv ℝ χ x (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    change fderiv ℝ (fun y => χ y * ρ y i) x (EuclideanSpace.basisFun (Fin 3) ℝ i) = _
    have h := ((hχ.differentiable (by simp) x).hasFDerivAt).mul
      ((((EuclideanSpace.proj i).contDiff.comp hρ).differentiable (by simp) x).hasFDerivAt)
    exact congrArg (fun L : V →L[ℝ] ℝ => L (EuclideanSpace.basisFun (Fin 3) ℝ i)) h.fderiv
  rw [schwartzDriftDivergence, SchwartzMap.sum_apply]
  simp_rw [hder, Finset.sum_add_distrib, ← Finset.mul_sum, hdiv x, mul_zero, zero_add]

end NavierStokes
