import Mathlib.MeasureTheory.Function.LpSpace.Basic

open Filter MeasureTheory Set
open scoped ENNReal

namespace NavierStokes

/-- The signed finite registry identity in `Lp` yields an almost-everywhere
    identity for the same physical row representatives on the root clock. -/
theorem ae_signedRootResidual_of_Lp_ledger
    {ι : Type*} {μ : Measure ℝ} (J : Finset ι)
    {H : Type*} [NormedAddCommGroup H]
    (residual start boundary tail : Lp H (4 / 3) μ)
    (row : ι → Lp H (4 / 3) μ)
    (r r₀ r₁ r₂ : ℝ → H) (f : ι → ℝ → H)
    (hResidual : (residual : ℝ → H) =ᵐ[μ] r)
    (hStart : (start : ℝ → H) =ᵐ[μ] r₀)
    (hBoundary : (boundary : ℝ → H) =ᵐ[μ] r₁)
    (hTail : (tail : ℝ → H) =ᵐ[μ] r₂)
    (hRow : ∀ j ∈ J, (row j : ℝ → H) =ᵐ[μ] f j)
    (hLedger : residual = start + (∑ j ∈ J, row j) + boundary + tail) :
    ∀ᵐ t ∂μ, r t = r₀ t + (∑ j ∈ J, f j t) + r₁ t + r₂ t := by
  classical
  have hSum (S : Finset ι) (hS : S ⊆ J) :
      ∀ᵐ t ∂μ, (∑ j ∈ S, row j : Lp H (4 / 3) μ) t = ∑ j ∈ S, f j t := by
    induction S using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty, Pi.zero_apply] using
        (Lp.coeFn_zero H (4 / 3) μ)
    | @insert j S hj ih =>
      simp only [Finset.sum_insert hj]
      have hOld := ih (Finset.subset_insert j S |>.trans hS)
      have hNew := hRow j (hS (Finset.mem_insert_self _ _))
      filter_upwards [Lp.coeFn_add (row j) (∑ i ∈ S, row i), hOld, hNew] with t ht hold hnew
      simpa only [Pi.add_apply, hold, hnew] using ht
  rw [hLedger] at hResidual
  let total := ∑ j ∈ J, row j
  have hTotal : ∀ᵐ t ∂μ, total t = ∑ j ∈ J, f j t := hSum J (fun _ ht => ht)
  filter_upwards [hResidual, hStart, hTotal, hBoundary, hTail,
    Lp.coeFn_add start total, Lp.coeFn_add (start + total) boundary,
    Lp.coeFn_add (start + total + boundary) tail] with t hr h₀ hsum h₁ h₂ hj hb ht
  exact hr.symm.trans (by simpa only [Pi.add_apply, hj, hb, h₀, hsum, h₁, h₂] using ht)

#print axioms ae_signedRootResidual_of_Lp_ledger

end NavierStokes
