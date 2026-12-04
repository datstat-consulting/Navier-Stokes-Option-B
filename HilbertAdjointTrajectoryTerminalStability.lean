import AnnularForcedAdjointTerminalEnergy
import HilbertAdjointCrossing

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 3000000 in
/-- The operator error along the limiting adjoint controls the difference
    of backward detectors with possibly different terminal values. -/
theorem hilbert_adjoint_trajectory_stability_with_terminal
    {a b κ δ : ℝ} (hab : a ≤ b) (hκ : 0 < κ) (hδ : 0 ≤ δ)
    (A B : ℝ → E →L[ℝ] E) (hA : ContinuousOn A (Icc a b))
    (hB : ContinuousOn B (Icc a b))
    (hcoercive : ∀ t ∈ Icc a b, ∀ x, κ * ‖x‖ ^ 2 ≤ ⟪x, B t x⟫_ℝ)
    (z w : ℝ → E) (φ ψ : E) (hzterm : z b = φ) (hwterm : w b = ψ)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t)) (Icc a b) t)
    (hw : ∀ t ∈ Icc a b, HasDerivWithinAt w ((B t).adjoint (w t)) (Icc a b) t)
    (htrajectory : ∀ t ∈ Icc a b, ‖(A t - B t).adjoint (z t)‖ ≤ δ) :
    ∀ s ∈ Icc a b, ‖w s - z s‖ ^ 2 + κ * (∫ t in s..b, ‖w t - z t‖ ^ 2) ≤
      ‖ψ - φ‖ ^ 2 + κ⁻¹ * (δ ^ 2 * (b - s)) := by
  let g (t : ℝ) := (A t - B t).adjoint (z t)
  have hzc : ContinuousOn z (Icc a b) := fun t ht => (hz t ht).continuousWithinAt
  have hg : ContinuousOn g (Icc a b) :=
    (ContinuousLinearMap.adjoint.continuous.comp_continuousOn (hA.sub hB)).clm_apply hzc
  have hgnorm (t : ℝ) (ht : t ∈ Icc a b) : ‖g t‖ ≤ δ := htrajectory t ht
  have hwd (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun r => w r - z r)
        ((B t).adjoint (w t - z t) - g t) (Icc a b) t := by
    have h := (hw t ht).sub (hz t ht)
    refine h.congr_deriv ?_
    dsimp only [g]
    simp only [map_sub, ContinuousLinearMap.sub_apply]
    abel
  intro s hs
  have hsub : Icc s b ⊆ Icc a b := Icc_subset_Icc_left hs.1
  have hsb : s ≤ b := hs.2
  have hforce : (∫ t in s..b, ‖g t‖ ^ 2) ≤ δ ^ 2 * (b - s) := by
    calc
      _ ≤ ∫ _t in s..b, δ ^ 2 := by
        apply intervalIntegral.integral_mono_on hsb
          (((hg.mono hsub).norm.pow 2).intervalIntegrable_of_Icc hsb)
          (intervalIntegrable_const)
        intro t ht
        exact pow_le_pow_left₀ (norm_nonneg _) (hgnorm t (hsub ht)) 2
      _ = δ ^ 2 * (b - s) := by simp [mul_comm]
  have henergy := annular_forced_adjoint_energy_with_terminal hsb hκ B g (fun t => w t - z t)
    (hB.mono hsub) (hg.mono hsub) (fun t ht => hcoercive t (hsub ht))
    (fun t ht => (hwd t (hsub ht)).mono hsub)
  simp only [hwterm, hzterm] at henergy
  exact henergy.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hforce (inv_nonneg.mpr hκ.le)))

end NavierStokes
