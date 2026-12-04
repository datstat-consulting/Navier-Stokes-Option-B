import PeriodicAffineOwnedProjectedAdjointPressureTime
import PeriodicTransitionContinuity

open MeasureTheory Set
open scoped Classical

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- A jointly continuous compactly supported receiver has continuous
    Fourier samples along a continuous affine chart. -/
theorem continuousOn_affineHighOutputReceiver_of_compact_support
    {I : Set ℝ} (scale : ℝ) (e : ℝ → Space ≃L[ℝ] Space)
    (he : ContinuousOn (fun τ => (e τ).toContinuousLinearMap) I)
    (center : ℝ → Space) (hc : ContinuousOn center I)
    (θ : ℝ → Space → Space) (K : Set Space) (hK : IsCompact K)
    (hθ : ContinuousOn (fun p : ℝ × Space => θ p.1 p.2) (I ×ˢ univ))
    (hzero : ∀ τ ∈ I, ∀ y ∉ K, θ τ y = 0) (n : WaveVector) :
    ContinuousOn (fun τ => affineHighOutputReceiver scale (e τ) (center τ) (θ τ) n) I := by
  let B (τ : ℝ) : Space →L[ℝ] Space := scale⁻¹ • (e τ).toContinuousLinearMap
  let strip : Set (ℝ × Space) := I ×ˢ univ
  have hB : ContinuousOn (fun p : ℝ × Space => B p.1) strip :=
    (he.const_smul scale⁻¹).comp continuous_fst.continuousOn (fun _ hp => hp.1)
  have hX : ContinuousOn (fun p : ℝ × Space => B p.1 p.2 + center p.1) strip :=
    (hB.clm_apply continuous_snd.continuousOn).add
      (hc.comp continuous_fst.continuousOn (fun _ hp => hp.1))
  apply continuousOn_pi.mpr
  intro i
  let f (τ : ℝ) (y : Space) : ℂ := ((B τ (θ τ y) i : ℝ) : ℂ) * modeCharacter n (B τ y + center τ)
  have hcomp : ContinuousOn (fun p : ℝ × Space => B p.1 (θ p.1 p.2) i) strip :=
    (continuous_apply i).comp_continuousOn (hB.clm_apply hθ)
  have hf : ContinuousOn f.uncurry strip :=
    (Complex.continuous_ofReal.comp_continuousOn hcomp).mul
      ((smooth_modeCharacter n).continuous.comp_continuousOn hX)
  have hI : ContinuousOn (fun τ => ∫ y, f τ y) I :=
    continuousOn_integral_of_compact_support hK hf (fun τ y hτ hy => by simp [f, hzero τ hτ y hy])
  exact Complex.continuous_conj.comp_continuousOn (continuousOn_const.mul hI)

#print axioms continuousOn_affineHighOutputReceiver_of_compact_support

end NavierStokes
