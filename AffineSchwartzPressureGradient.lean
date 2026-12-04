import AffineLerayPressureGradient

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "∂ₛ" => LineDeriv.lineDerivOp
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- The complex vector gradient of a scalar Schwartz field. -/
noncomputable def schwartzPressureGradient (φ : 𝓢(V, ℂ)) : 𝓢(V, C³) :=
  ∑ i : Fin 3, SchwartzMap.postcompCLM
    (ContinuousLinearMap.toSpanSingleton ℂ (EuclideanSpace.single i (1 : ℂ))) (∂ₛ (e i) φ)

theorem schwartzPressureGradient_apply (φ : 𝓢(V, ℂ)) (y : V) (i : Fin 3) :
    schwartzPressureGradient φ y i = (∂ₛ (e i) φ) y := by
  classical
  unfold schwartzPressureGradient
  simp only [SchwartzMap.sum_apply]
  have h : ∀ j : Fin 3,
      (SchwartzMap.postcompCLM
        (ContinuousLinearMap.toSpanSingleton ℂ (EuclideanSpace.single j (1 : ℂ)))
        (∂ₛ (e j) φ)) y i = if i = j then (∂ₛ (e j) φ) y else 0 := by
    intro j
    rw [SchwartzMap.postcompCLM_apply]
    change ((∂ₛ (e j) φ) y • EuclideanSpace.single j (1 : ℂ)) i = _
    simp [EuclideanSpace.single, PiLp.single_apply]
  change (EuclideanSpace.proj i : C³ →L[ℂ] ℂ)
    (∑ j : Fin 3, (SchwartzMap.postcompCLM
      (ContinuousLinearMap.toSpanSingleton ℂ (EuclideanSpace.single j (1 : ℂ)))
      (∂ₛ (e j) φ)) y) = _
  rw [map_sum]
  change (∑ j : Fin 3, (SchwartzMap.postcompCLM
    (ContinuousLinearMap.toSpanSingleton ℂ (EuclideanSpace.single j (1 : ℂ)))
    (∂ₛ (e j) φ)) y i) = _
  simp [h, eq_comm]

/-- Affine solenoidal projection removes the full Schwartz pressure
    gradient for every nonsingular frame. -/
theorem affinePhysicalLeray_schwartzPressureGradient
    (D : C³ ≃L[ℂ] C³) (φ : 𝓢(V, ℂ)) :
    affinePhysicalLeray D ((schwartzPressureGradient φ).toLp 2 (volume : Measure V)) = 0 := by
  exact affinePhysicalLeray_schwartz_pressure_gradient D φ (schwartzPressureGradient φ)
    (fun i y => schwartzPressureGradient_apply φ y i)

end NavierStokes
