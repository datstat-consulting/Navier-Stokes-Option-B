import RootCollarInsertionOverlap

open MeasureTheory Set
open scoped ENNReal SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Phase" => V × V
local notation "Packet" => AffinePacketVectorL2

/-- The actual root-channel velocity of the empty collar set vanishes on
    every slice. -/
theorem finiteRootVelocity_rootShellCollarMask_empty_eq_zero
    {ι κ : Type*} [DecidableEq ι] (I : Finset ι) (shell : κ → ι)
    (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hp₁ : ∀ j ξ, |p j ξ| ≤ 1)
    (hpartition : ∀ ξ, ∑ j ∈ I, p j ξ ^ 2 ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (profile : κ → Phase → ℝ) (u : Packet) :
    let mask := rootShellCollarMask (∅ : Finset κ) shell profile
    let hm := measurable_rootShellCollarMask (∅ : Finset κ) shell profile (by simp)
    let h₁ (j : ι) (z : Phase) : |mask j z| ≤ 1 := by simp [mask, rootShellCollarMask, rootCollarUnion]
    finiteRootVelocity I p hp hp₁ ψ hψ mask hm h₁ u = 0 := by
  intro mask hm h₁
  have hzero (j : ι) (z : Phase) : mask j z = 0 := by simp [mask, rootShellCollarMask, rootCollarUnion]
  have h₀ (j : ι) (z : Phase) : 0 ≤ mask j z := by rw [hzero]
  have hsq := norm_sq_finiteRootVelocity_le_maskMass I p hp hp₁ hpartition ψ hψ mask hm h₁ h₀ u
  simp only [hzero, zero_mul, integral_zero, Finset.sum_const_zero] at hsq
  apply norm_eq_zero.mp
  exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) le_rfl).mp (by simpa using hsq)) (norm_nonneg _)

end NavierStokes
