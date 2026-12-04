import RootChannelVelocity

/-!
# Additive masks for the finite root channel

The signed momentum ledger uses the same finite multiscale operator as
the root-channel energy and tail estimates.
-/

open MeasureTheory
open scoped ENNReal SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Signal" => Lp ℂ 2 (volume : Measure V)

private theorem finiteRootChannel_add {ι : Type*} (S : Finset ι)
    (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (a : ι → V × V → ℝ) (ha : ∀ j, Measurable (a j)) (hab : ∀ j z, |a j z| ≤ 1)
    (u v : Signal) :
    finiteRootChannel S p hp hb ψ hψ a ha hab (u + v) =
      finiteRootChannel S p hp hb ψ hψ a ha hab u +
        finiteRootChannel S p hp hb ψ hψ a ha hab v := by
  simp only [finiteRootChannel, map_add, Finset.sum_add_distrib]

/-- The additive operator used in the exact masked momentum equation is
    the finite root-channel velocity mask on each snapshot. -/
noncomputable def finiteRootVelocityAddHom {ι : Type*} (S : Finset ι)
    (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (a : ι → V × V → ℝ) (ha : ∀ j, Measurable (a j)) (hab : ∀ j z, |a j z| ≤ 1) :
    AffinePacketVectorL2 →+ AffinePacketVectorL2 where
  toFun := finiteRootVelocity S p hp hb ψ hψ a ha hab
  map_zero' := by
    unfold finiteRootVelocity
    simp [finiteRootChannel, Pi.zero_def]
  map_add' := by
    intro u v
    unfold finiteRootVelocity
    rw [← map_add]
    refine congrArg (fun w : Fin 3 → Signal =>
      (vectorL2Coordinates (volume : Measure V)).symm (WithLp.toLp 2 w)) ?_
    funext i
    change finiteRootChannel S p hp hb ψ hψ a ha hab ((vectorL2Coordinates volume) (u + v) i) =
      finiteRootChannel S p hp hb ψ hψ a ha hab ((vectorL2Coordinates volume) u i) +
        finiteRootChannel S p hp hb ψ hψ a ha hab ((vectorL2Coordinates volume) v i)
    rw [map_add]
    exact finiteRootChannel_add S p hp hb ψ hψ a ha hab _ _

end NavierStokes
