import RootForceAffineTimeLp
import RootForceTimeCoordinateBound

open Filter MeasureTheory
open scoped ENNReal FourierTransform SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol

/-- An annular child force gives a represented negative Sobolev coordinate in
    centered root time. The affine pullback contributes the uniform inverse
    frame and covector bounds to the scalar parabolic decay factor. -/
theorem exists_rootForceAffine_coordinate_timeLp_bound
    {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r)
    (q : ℝˣ) (hq : 0 < (q : ℝ))
    {A : ℝ → V ≃L[ℝ] V} (hdet : ∀ t, LinearMap.det (A t).toLinearEquiv.toLinearMap = 1)
    (hA : Continuous (fun t => (A t).toContinuousLinearMap))
    {G : ℝ → C³ ≃L[ℂ] C³} (hG : Continuous (fun t => (G t).symm.toContinuousLinearMap))
    {E L : ℝ} (hE : ∀ t, ‖(A t).symm.toContinuousLinearMap‖ ≤ E)
    (hL : 0 ≤ L) (hGbound : ∀ᵐ t ∂(volume : Measure ℝ), ‖(G t).symm.toContinuousLinearMap‖ ≤ L)
    {f : ℝ → 𝓢(V, C³)} (hf : Continuous f) (z : ℝ → Packet)
    (hz : ∀ t, RepresentsFourierSobolev (-s) ((f t).toLp 2 vol) (z t))
    (hband : ∀ t, ∀ᵐ ξ ∂vol, ‖ξ‖ < r → (𝓕 ((f t).toLp 2 vol) : Packet) ξ = 0)
    (hsm : ∀ t, AEStronglyMeasurable (rootForceSobolevDensity (-s) (f t : V → C³)) vol)
    (htm : AEStronglyMeasurable
      (rootForceTimeDensity (-s) (fun t => (f t : V → C³))) volume)
    (hzi : Integrable (fun t => ‖z t‖ ^ (4 / 3 : ℝ)) volume) :
    let scaled := fun t =>
      negativeBesselSnapshot s hs ((rootForceScaledSchwartz q 0 f t).toLp 2 vol)
    let root := fun t => negativeBesselCovectorPullback s hs (A t) (hdet t) (G t) (scaled t)
    (∀ t, RepresentsFourierSobolev (-s)
      ((rootForceAffineSchwartz q 0 (A t) (G t) f t).toLp 2 vol) (root t)) ∧
    ∃ hChild : MemLp z (4 / 3) volume, ∃ hRoot : MemLp root (4 / 3) volume,
      ‖hRoot.toLp root‖ ≤ (L * ((max 1 E ^ (2 : ℕ)) ^ (s / 2))) *
        ((q : ℝ) ^ (-s) * ((1 + (r ^ 2)⁻¹) ^ (s / 2) * ‖hChild.toLp z‖)) := by
  intro scaled root
  have hscaled : Continuous scaled := continuous_rootForceScaledSchwartz_coordinate hs q 0 hf
  obtain ⟨hChild, hScaled, hscale⟩ :=
    exists_rootForceScaled_coordinate_timeLp_bound hs hr q hq hf z hz hband hsm htm hzi
  obtain ⟨hRoot, hframe⟩ :=
    memLp_rootForceAffine_coordinate hs hdet hA hG hE hL hGbound hscaled hScaled
  refine ⟨?_, hChild, hRoot, hframe.trans (mul_le_mul_of_nonneg_left hscale ?_)⟩
  · intro t
    exact (rootForceAffineSchwartz_represented hs q 0 (A t) (hdet t) (G t) f t (scaled t)
      (represents_negativeBesselSnapshot s hs _) (hE t)).1
  · exact mul_nonneg hL (by positivity)

end NavierStokes
