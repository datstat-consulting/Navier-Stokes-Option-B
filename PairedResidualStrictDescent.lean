import FamilyWindowPairedRegistryToEvents
import PeriodicStrictLabelDescent

open Filter MeasureTheory Set
open scoped Topology

namespace NavierStokes

/-- A recorded reduction retains the charge of both the original test and
    the finite detector labeling the earlier event. -/
def PairedResidualStep {ι : Type*} {a b frontier : ℝ}
    (parent : ι → ℝ → ℝ → Prop) (shell leak : ι → ℝ → ℝ)
    (events : Finset (Bool × ι × ℝ × ℝ))
    (x y : Bool × ι × ℝ × ℝ) : Prop :=
  y ∈ events ∧ y.2.2.2 < x.2.2.2 ∧
  ∃ j r, r ∈ Icc a b ∧ x.2.2.2 ∈ Icc r b ∧ r < x.2.2.2 ∧
    ¬ parent j r x.2.2.2 ∧ r < y.2.2.2 ∧
    ((y.1 = false ∧ frontier / 64 ≤ |∫ q in r..y.2.2.2, shell y.2.1 q| ∧
      frontier / 64 ≤ |∫ q in r..y.2.2.2, shell j q|) ∨
     (y.1 = true ∧ frontier / 64 ≤ |∫ q in r..y.2.2.2, leak y.2.1 q| ∧
      frontier / 64 ≤ |∫ q in r..y.2.2.2, leak j q|))

/-- A progressive paired detector registry terminates with the charge and
    chronological information retained on every reduction step. -/
theorem finite_pairedResidual_descent
    {ι : Type*} {a b frontier : ℝ} (parent : ι → ℝ → ℝ → Prop) (shell leak : ι → ℝ → ℝ)
    (events : Finset (Bool × ι × ℝ × ℝ))
    (hregistry : ∀ j r t, r ∈ Icc a b → t ∈ Icc r b → r < t →
      (parent j r t ∨ frontier / 4 ≤ |∫ q in r..t, shell j q + leak j q|) →
      parent j r t ∨ ∃ e ∈ events, e.2.2.2 ∈ Ioo r t ∧
        ((e.1 = false ∧ frontier / 64 ≤ |∫ q in r..e.2.2.2, shell e.2.1 q| ∧
          frontier / 64 ≤ |∫ q in r..e.2.2.2, shell j q|) ∨
         (e.1 = true ∧ frontier / 64 ≤ |∫ q in r..e.2.2.2, leak e.2.1 q| ∧
          frontier / 64 ≤ |∫ q in r..e.2.2.2, leak j q|)))
    (terminal : (Bool × ι × ℝ × ℝ) → Prop)
    (hprogress : ∀ x ∈ events, ¬ terminal x → ∃ j r,
      r ∈ Icc a b ∧ x.2.2.2 ∈ Icc r b ∧ r < x.2.2.2 ∧
      ¬ parent j r x.2.2.2 ∧
      frontier / 4 ≤ |∫ q in r..x.2.2.2, shell j q + leak j q|)
    {root : Bool × ι × ℝ × ℝ} (hroot : root ∈ events) :
    ∃ n ≤ events.card, StrictLabelReduction
      (PairedResidualStep (a := a) (b := b) (frontier := frontier) parent shell leak events) terminal n root := by
  apply finite_strictLabel_reduction events (fun x => x.2.2.2) (fun _ => 0)
    (PairedResidualStep (a := a) (b := b) (frontier := frontier) parent shell leak events) terminal
  · intro x y hxy
    exact Or.inl hxy.2.1
  · intro x hx hnot
    obtain ⟨j, r, hr, ht, hrt, hnoparent, hcharge⟩ := hprogress x hx hnot
    rcases hregistry j r x.2.2.2 hr ht hrt (Or.inr hcharge) with hp | ⟨y, hy, hwindow, hpaired⟩
    · exact (hnoparent hp).elim
    · exact ⟨y, hy, hy, hwindow.2, j, r, hr, ht, hrt, hnoparent, hwindow.1, hpaired⟩
  · exact hroot

end NavierStokes
