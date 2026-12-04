import AffineMetricLeakageFamilyTrace

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

/-- Equal cutoff states, coordinates, and packet tests give equal
    metric-leakage traces. -/
theorem affineMetricLeakageTrace_eq_of_equal_inputs {ι κ : Type*} {I : Set ℝ}
    (P C : Packet →L[ℝ] Packet) (G S T : ℝ → Packet →L[ℝ] Packet)
    (U U₂ s s₂ : ℝ → Packet) (w : ι → ℝ → Packet) (w₂ : κ → ℝ → Packet)
    (ρ : ℝ → Fin 3 → 𝓢(V, ℝ)) (i : ι) (j : κ)
    (hstate : ∀ t ∈ I, U t = U₂ t ∧ s t = s₂ t)
    (htest : ∀ t ∈ I, w i t = w₂ j t) :
    ∀ t ∈ I, affineMetricLeakageFamilyTrace P C G S T U s w ρ i t =
      affineMetricLeakageFamilyTrace P C G S T U₂ s₂ w₂ ρ j t := by
  intro t ht
  obtain ⟨hU, hs⟩ := hstate t ht
  simp only [affineMetricLeakageFamilyTrace, hU, hs, htest t ht]

/-- Equal physical leakage traces have equal accumulated work on any
    interval inside their common regular chart. -/
theorem affineMetricLeakageWork_eq_of_equal_inputs {ι κ : Type*} {a b : ℝ} (hab : a ≤ b)
    (P C : Packet →L[ℝ] Packet) (G S T : ℝ → Packet →L[ℝ] Packet)
    (U U₂ s s₂ : ℝ → Packet) (w : ι → ℝ → Packet) (w₂ : κ → ℝ → Packet)
    (ρ : ℝ → Fin 3 → 𝓢(V, ℝ)) (i : ι) (j : κ)
    (hstate : ∀ t ∈ Icc a b, U t = U₂ t ∧ s t = s₂ t)
    (htest : ∀ t ∈ Icc a b, w i t = w₂ j t) :
    (∫ t in a..b, affineMetricLeakageFamilyTrace P C G S T U s w ρ i t) =
      ∫ t in a..b, affineMetricLeakageFamilyTrace P C G S T U₂ s₂ w₂ ρ j t := by
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hab] at ht
  exact affineMetricLeakageTrace_eq_of_equal_inputs P C G S T U U₂ s s₂ w w₂ ρ i j hstate htest t ht

end NavierStokes
