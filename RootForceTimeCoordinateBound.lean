import RootForceAffineCoordinate
import RootForceCoordinateScaling
import RootForceBesselOutput
import RootResidualTimeLp
import AffineAnnularEnergyTest

/-!
# Annular force dilation in the root time norm

The child residual is measured in the time norm of its represented
Bessel coordinate. A fixed lower frequency bound yields the parabolic
decay factor in the same time norm at the root.
-/

open Filter MeasureTheory
open scoped ENNReal FourierTransform SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol

/-- The outer annular multiplier in a child residual supplies the lower
    frequency bound used for parabolic force scaling. -/
theorem ae_fourier_annularResidual_zero_below
    {r : ℝ} (p : 𝓢(V, ℂ)) (hp : ∀ ξ : V, ‖ξ‖ < r → p ξ = 0) (u : Packet) :
    ∀ᵐ ξ ∂vol, ‖ξ‖ < r → (𝓕 (affineAnnularVelocity p u) : Packet) ξ = 0 := by
  have h := ae_fourier_affineAnnularVelocity_zero_off
    (K := {ξ : V | r ≤ ‖ξ‖}) p (fun ξ hξ => hp ξ (lt_of_not_ge hξ)) u
  filter_upwards [h] with ξ hξ hlow
  exact hξ (not_le_of_gt hlow)

theorem exists_rootForceScaled_coordinate_timeLp_bound
    {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r)
    (q : ℝˣ) (hq : 0 < (q : ℝ))
    {f : ℝ → 𝓢(V, C³)} (hf : Continuous f)
    (z : ℝ → Packet)
    (hz : ∀ t, RepresentsFourierSobolev (-s) ((f t).toLp 2 vol) (z t))
    (hband : ∀ t, ∀ᵐ ξ ∂vol,
      ‖ξ‖ < r → (𝓕 ((f t).toLp 2 vol) : Packet) ξ = 0)
    (hsm : ∀ t, AEStronglyMeasurable (rootForceSobolevDensity (-s) (f t : V → C³)) vol)
    (htm : AEStronglyMeasurable
      (rootForceTimeDensity (-s) (fun t => (f t : V → C³))) volume)
    (hzi : Integrable (fun t => ‖z t‖ ^ (4 / 3 : ℝ)) volume) :
    let zRoot := fun t =>
      negativeBesselSnapshot s hs ((rootForceScaledSchwartz q 0 f t).toLp 2 vol)
    ∃ hChild : MemLp z (4 / 3) volume, ∃ hRoot : MemLp zRoot (4 / 3) volume,
      ‖hRoot.toLp zRoot‖ ≤ (q : ℝ) ^ (-s) *
        ((1 + (r ^ 2)⁻¹) ^ (s / 2) * ‖hChild.toLp z‖) := by
  let F := rootForceScaledSchwartz q 0 f
  let Z := fun t => negativeBesselSnapshot s hs ((F t).toLp 2 vol)
  let R := fun t => (F t : V → C³)
  have hR : R = rootForceParabolicScale (q : ℝ) (fun t => (f t : V → C³)) :=
    funext (rootForceScaledSchwartz_eq_parabolicScale q f)
  have hChildZ : z = fun t => negativeBesselSnapshot s hs ((f t).toLp 2 vol) :=
    funext fun t => (hz t).unique (represents_negativeBesselSnapshot s hs _)
  have hChildM : AEStronglyMeasurable z volume := by
    rw [hChildZ]
    exact ((continuous_negativeBesselSnapshot s hs).comp
      ((SchwartzMap.toLpCLM ℂ C³ 2 vol).continuous.comp hf)).aestronglyMeasurable
  obtain ⟨hChild, hChildNorm⟩ := exists_memLp_fourThirds_norm_eq_integral_rpow z hChildM hzi
  have hZ : Continuous Z := continuous_rootForceScaledSchwartz_coordinate hs q 0 hf
  have hD (t : ℝ) :
      rootForceBesselDensity (-s) (R t) =ᵐ[vol] fun ξ => ‖Z t ξ‖ ^ 2 :=
    rootForceBesselDensity_ae_eq_coordinate (-s) (F t) (Z t)
      (represents_negativeBesselSnapshot s hs _)
  have hTrace : rootForceBesselTimeDensity (-s) R = fun t => ‖Z t‖ ^ (4 / 3 : ℝ) := by
    funext t
    unfold rootForceBesselTimeDensity
    rw [integral_congr_ae (hD t), integral_sq_norm_lp_eq, ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨hspace, htime, hscale⟩ := rootForceMixedSize_scale_le_coordinate_of_frequencyFloor
    hq (neg_nonpos.mpr hs) hr f z hz hband hsm htm hzi
  rw [← hR] at hspace htime hscale
  have hSpaceMeas (t : ℝ) : AEStronglyMeasurable (rootForceBesselDensity (-s) (R t)) vol :=
    ((Lp.aestronglyMeasurable (Z t)).norm.pow 2).congr (hD t).symm
  have hTimeMeas : AEStronglyMeasurable (rootForceBesselTimeDensity (-s) R) volume := by
    rw [hTrace]
    exact (hZ.norm.rpow_const fun _ => Or.inr (by norm_num : (0 : ℝ) ≤ 4 / 3)).aestronglyMeasurable
  obtain ⟨_, hBesselTime, hBessel⟩ := rootForceBesselMixedSize_le_homogeneous
    (neg_nonpos.mpr hs) R hSpaceMeas hspace hTimeMeas htime
  rw [hTrace] at hBesselTime
  obtain ⟨hRoot, hRootNorm⟩ :=
    exists_memLp_fourThirds_norm_eq_integral_rpow Z hZ.aestronglyMeasurable hBesselTime
  refine ⟨hChild, hRoot, ?_⟩
  rw [hChildNorm, hRootNorm]
  have hEq : rootForceBesselMixedSize (-s) R =
      (∫ t : ℝ, ‖Z t‖ ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) := by
    unfold rootForceBesselMixedSize
    rw [hTrace]
  rw [← hEq]
  simpa only [neg_neg] using hBessel.trans hscale

end NavierStokes
