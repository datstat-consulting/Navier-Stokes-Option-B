import RootForceAffineTimeLp
import RootForceTimeCoordinateBound
import Mathlib.MeasureTheory.Group.Measure

open Filter MeasureTheory
open scoped ENNReal FourierTransform SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol

/-- The annular force estimate in the child clock with its actual root
    time origin. Translating the clock preserves the mixed norm before
    applying the time-dependent relative frame. -/
theorem exists_rootForceAffine_clock_coordinate_timeLp_bound
    {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r)
    (q : ℝˣ) (hq : 0 < (q : ℝ)) (origin : ℝ)
    {A : ℝ → V ≃L[ℝ] V} (hdet : ∀ t, LinearMap.det (A t).toLinearEquiv.toLinearMap = 1)
    (hA : Continuous (fun t => (A t).toContinuousLinearMap))
    {G : ℝ → C³ ≃L[ℂ] C³} (hG : Continuous (fun t => (G t).symm.toContinuousLinearMap))
    {E L : ℝ} (hE : ∀ t, ‖(A t).symm.toContinuousLinearMap‖ ≤ E)
    (hL : 0 ≤ L) (hGbound : ∀ᵐ t ∂(volume : Measure ℝ), ‖(G t).symm.toContinuousLinearMap‖ ≤ L)
    {f : ℝ → 𝓢(V, C³)} (hf : Continuous f) (z : ℝ → Packet)
    (hz : ∀ t, RepresentsFourierSobolev (-s) ((f t).toLp 2 vol) (z t))
    (hband : ∀ t, ∀ᵐ ξ ∂vol, ‖ξ‖ < r → (𝓕 ((f t).toLp 2 vol) : Packet) ξ = 0)
    (hsm : ∀ t, AEStronglyMeasurable (rootForceSobolevDensity (-s) (f t : V → C³)) vol)
    (htm : AEStronglyMeasurable (rootForceTimeDensity (-s) (fun t => (f t : V → C³))) volume)
    (hzi : Integrable (fun t => ‖z t‖ ^ (4 / 3 : ℝ)) volume) :
    let scaled := fun t =>
      negativeBesselSnapshot s hs ((rootForceScaledSchwartz q origin f t).toLp 2 vol)
    let root := fun t => negativeBesselCovectorPullback s hs (A t) (hdet t) (G t) (scaled t)
    (∀ t, RepresentsFourierSobolev (-s)
      ((rootForceAffineSchwartz q origin (A t) (G t) f t).toLp 2 vol) (root t)) ∧
    ∃ hChild : MemLp z (4 / 3) volume, ∃ hRoot : MemLp root (4 / 3) volume,
      ‖hRoot.toLp root‖ ≤ (L * ((max 1 E ^ (2 : ℕ)) ^ (s / 2))) *
        ((q : ℝ) ^ (-s) * ((1 + (r ^ 2)⁻¹) ^ (s / 2) * ‖hChild.toLp z‖)) := by
  intro scaled root
  let centered (t : ℝ) := negativeBesselSnapshot s hs ((rootForceScaledSchwartz q 0 f t).toLp 2 vol)
  let τ (t : ℝ) := t - origin
  have hτ : MeasurePreserving τ (volume : Measure ℝ) volume := measurePreserving_sub_right volume origin
  have heq : scaled = centered ∘ τ := by
    funext t
    simp only [scaled, centered, τ, Function.comp_apply, rootForceScaledSchwartz, sub_zero]
  obtain ⟨hChild, hCentered, hscale⟩ :=
    exists_rootForceScaled_coordinate_timeLp_bound hs hr q hq hf z hz hband hsm htm hzi
  have hShifted : MemLp scaled (4 / 3) volume := heq.symm ▸ hCentered.comp_measurePreserving hτ
  have hNorm : ‖hShifted.toLp scaled‖ = ‖hCentered.toLp centered‖ := by
    simp only [Lp.norm_toLp]
    rw [heq, eLpNorm_comp_measurePreserving hCentered.aestronglyMeasurable hτ]
  have hc : Continuous scaled := continuous_rootForceScaledSchwartz_coordinate hs q origin hf
  obtain ⟨hRoot, hframe⟩ :=
    memLp_rootForceAffine_coordinate hs hdet hA hG hE hL hGbound hc hShifted
  refine ⟨?_, hChild, hRoot, hframe.trans ?_⟩
  · intro t
    exact (rootForceAffineSchwartz_represented hs q origin (A t) (hdet t) (G t) f t (scaled t)
      (represents_negativeBesselSnapshot s hs _) (hE t)).1
  · rw [hNorm]
    exact mul_le_mul_of_nonneg_left hscale (mul_nonneg hL (by positivity))

end NavierStokes
