import RootTerminalMaskStress
import BranchLedger

/-!
# High-shell part of a finite root-mask update

The signed difference of two nested masks has its own added tube
cover. When those tubes belong to high relative shells, their actual
velocity increment inherits the geometric shell-occupation bound.
-/

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev phaseVolume := (volume : Measure V).prod (volume : Measure V)

/-- The full added velocity on high shells is small in L² even when
    the added mask covers several distinct active vertices. -/
theorem norm_sq_finiteRootVelocity_sub_le_highShellOccupation
    {ι : Type*} [DecidableEq ι] {scale : ℕ → ℝ} {R E : ℝ} {n M K C : ℕ}
    (hscale : Tendsto scale atTop atTop) (hR : 1 < R) (hpos : ∀ j, 0 < scale j)
    (hn : FutureMinimum scale n) (hM : ∀ k, shellOccupation scale R n k ≤ M) (hE : 0 ≤ E)
    (I : Finset ι) (J : Finset ℕ) (hJ : ∀ j ∈ J, n ≤ j) (hHigh : ∀ j ∈ J, R ^ K * scale n ≤ scale j)
    (shell : ℕ × Fin C → ι) (tube : ℕ × Fin C → Set (V × V))
    (hTube : ∀ i ∈ J ×ˢ Finset.univ, MeasurableSet (tube i))
    (hI : ∀ i ∈ J ×ˢ Finset.univ, shell i ∈ I)
    (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hp₁ : ∀ j ξ, |p j ξ| ≤ 1)
    (hpartition : ∀ ξ, ∑ j ∈ I, p j ξ ^ 2 ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (a b : ι → V × V → ℝ) (ha : ∀ j, Measurable (a j)) (ha₁ : ∀ j z, |a j z| ≤ 1)
    (hb : ∀ j, Measurable (b j)) (hb₁ : ∀ j z, |b j z| ≤ 1)
    (ha₀ : ∀ j z, 0 ≤ a j z) (hab : ∀ j z, a j z ≤ b j z)
    (hcover : ∀ j ∈ I, ∀ᵐ z ∂phaseVolume, b j z - a j z ≤
      ∑ i ∈ (J ×ˢ Finset.univ).filter (fun i => shell i = j), (tube i).indicator (fun _ => (1 : ℝ)) z)
    (u : AffinePacketVectorL2)
    (hbudget : ∀ i ∈ J ×ˢ Finset.univ,
      (∫ η in tube i, ‖rootVelocityPacketAnalysis (p (shell i)) (hp (shell i)) (hp₁ (shell i))
        (ψ (shell i)) (hψ (shell i)) u η‖ ^ 2 ∂phaseVolume) ≤ E * (scale n / scale i.1)) :
    let Z := finiteRootVelocity I p hp hp₁ ψ hψ b hb hb₁ u -
      finiteRootVelocity I p hp hp₁ ψ hψ a ha ha₁ u
    ‖Z‖ ^ 2 ≤ (C : ℝ) * E * (((M : ℝ) / (1 - R⁻¹)) * (R⁻¹) ^ K) := by
  intro Z
  let mass (i : ℕ × Fin C) := ∫ η in tube i,
    ‖rootVelocityPacketAnalysis (p (shell i)) (hp (shell i)) (hp₁ (shell i))
      (ψ (shell i)) (hψ (shell i)) u η‖ ^ 2 ∂phaseVolume
  have hadd : ‖Z‖ ^ 2 ≤ ∑ i ∈ J ×ˢ Finset.univ, mass i :=
    norm_sq_finiteRootVelocity_sub_le_addedTubes I (J ×ˢ Finset.univ) shell tube hTube hI
      p hp hp₁ hpartition ψ hψ a b ha ha₁ hb hb₁ ha₀ hab hcover u
  exact hadd.trans (root_collar_mass_le_of_shellOccupation hscale hR hpos hn hM hE J hJ hHigh mass hbudget)

end NavierStokes
