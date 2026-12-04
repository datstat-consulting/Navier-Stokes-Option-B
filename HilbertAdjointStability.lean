import AnnularForcedAdjointEnergy
import HilbertAdjointCrossing

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 3000000 in
/-- A uniform operator error controls the difference of two backward
    adjoint detectors with the same terminal value. -/
theorem hilbert_adjoint_stability_energy
    {a b κ δ : ℝ} (hab : a ≤ b) (hκ : 0 < κ) (hδ : 0 ≤ δ)
    (A B : ℝ → E →L[ℝ] E) (hA : ContinuousOn A (Icc a b))
    (hB : ContinuousOn B (Icc a b))
    (hcoercive : ∀ t ∈ Icc a b, ∀ x, κ * ‖x‖ ^ 2 ≤ ⟪x, B t x⟫_ℝ)
    (hclose : ∀ t ∈ Icc a b, ‖A t - B t‖ ≤ δ)
    (z w : ℝ → E) (φ : E) (hzterm : z b = φ) (hwterm : w b = φ)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t)) (Icc a b) t)
    (hw : ∀ t ∈ Icc a b, HasDerivWithinAt w ((B t).adjoint (w t)) (Icc a b) t)
    (hzbound : ∀ t ∈ Icc a b, ‖z t‖ ≤ 1) :
    ∀ s ∈ Icc a b, ‖w s - z s‖ ^ 2 + κ * (∫ t in s..b, ‖w t - z t‖ ^ 2) ≤
      κ⁻¹ * (δ ^ 2 * (b - s)) := by
  let g (t : ℝ) := (A t - B t).adjoint (z t)
  have hzc : ContinuousOn z (Icc a b) := fun t ht => (hz t ht).continuousWithinAt
  have hg : ContinuousOn g (Icc a b) :=
    (ContinuousLinearMap.adjoint.continuous.comp_continuousOn (hA.sub hB)).clm_apply hzc
  have hgnorm (t : ℝ) (ht : t ∈ Icc a b) : ‖g t‖ ≤ δ := by
    calc
      ‖g t‖ ≤ ‖(A t - B t).adjoint‖ * ‖z t‖ := ((A t - B t).adjoint).le_opNorm (z t)
      _ = ‖A t - B t‖ * ‖z t‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
      _ ≤ δ * 1 := mul_le_mul (hclose t ht) (hzbound t ht) (norm_nonneg _) hδ
      _ = δ := mul_one _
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
  have hterminal : w b - z b = 0 := by rw [hwterm, hzterm]; exact sub_self φ
  have henergy := annular_forced_adjoint_energy hsb hκ B g (fun t => w t - z t)
    (hB.mono hsub) (hg.mono hsub) (fun t ht => hcoercive t (hsub ht))
    (fun t ht => (hwd t (hsub ht)).mono hsub) hterminal
  exact henergy.trans (mul_le_mul_of_nonneg_left hforce (inv_nonneg.mpr hκ.le))

end NavierStokes
