import RootForceAnnularScaling
import AffineSobolevEnergyTest

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "L²" F:max => Lp F 2 vol

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The inhomogeneous Fourier integral density agrees with the squared
    norm density of the represented Bessel coordinate. -/
theorem rootForceBesselDensity_ae_eq_coordinate
    (s : ℝ) (f : 𝓢(V, F)) (z : L² F)
    (hz : RepresentsFourierSobolev s (f.toLp 2 vol) z) :
    rootForceBesselDensity s (f : V → F) =ᵐ[vol] fun ξ => ‖z ξ‖ ^ 2 := by
  have hF : (𝓕 (f.toLp 2 vol) : L² F) = (𝓕 f : 𝓢(V, F)).toLp 2 vol := by
    rw [SchwartzMap.toLp_fourier_eq]
  change ∀ᵐ ξ ∂vol, z ξ = annularSobolevWeight s ξ • (𝓕 (f.toLp 2 vol) : L² F) ξ at hz
  rw [hF] at hz
  filter_upwards [hz, (𝓕 f : 𝓢(V, F)).coeFn_toLp 2 vol] with ξ hξ hfξ
  have hsq : annularSobolevWeight s ξ ^ 2 = (1 + ‖ξ‖ ^ 2) ^ s := by
    unfold annularSobolevWeight
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  rw [hξ, hfξ, norm_smul, Real.norm_of_nonneg (annularSobolevWeight_pos _ _).le, mul_pow, hsq]
  unfold rootForceBesselDensity
  rw [SchwartzMap.fourier_coe]

/-- The same child-normalized Bessel coordinate norm used in the residual
    estimates is the input to the annular force scaling bound. -/
theorem rootForceMixedSize_scale_le_coordinate_of_frequencyFloor
    {q s r : ℝ} (hq : 0 < q) (hs : s ≤ 0) (hr : 0 < r)
    (f : ℝ → 𝓢(V, F)) (z : ℝ → L² F)
    (hz : ∀ t, RepresentsFourierSobolev s ((f t).toLp 2 vol) (z t))
    (hband : ∀ t, ∀ᵐ ξ ∂vol, ‖ξ‖ < r → (𝓕 ((f t).toLp 2 vol) : L² F) ξ = 0)
    (hsm : ∀ t, AEStronglyMeasurable (rootForceSobolevDensity s (f t : V → F)) vol)
    (htm : AEStronglyMeasurable (rootForceTimeDensity s (fun t => (f t : V → F))) volume)
    (hti : Integrable (fun t => ‖z t‖ ^ (4 / 3 : ℝ)) volume) :
    let R := rootForceParabolicScale q (fun t => (f t : V → F))
    (∀ t, Integrable (rootForceSobolevDensity s (R t)) vol) ∧
    Integrable (rootForceTimeDensity s R) volume ∧
      rootForceMixedSize s R ≤ q ^ s *
        ((1 + (r ^ 2)⁻¹) ^ (-s / 2) * ((∫ t : ℝ, ‖z t‖ ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ))) := by
  let v := fun t => (f t : V → F)
  have hsupp (t : ℝ) : ∀ᵐ ξ ∂vol, ‖ξ‖ < r → 𝓕 (v t) ξ = 0 := by
    have hF : (𝓕 ((f t).toLp 2 vol) : L² F) = (𝓕 (f t) : 𝓢(V, F)).toLp 2 vol := by
      rw [SchwartzMap.toLp_fourier_eq]
    have h := hband t
    rw [hF] at h
    filter_upwards [h, (𝓕 (f t) : 𝓢(V, F)).coeFn_toLp 2 vol] with ξ hξ hfξ hlow
    rw [show v t = (f t : V → F) from rfl, ← SchwartzMap.fourier_coe, ← hfξ]
    exact hξ hlow
  have heq (t : ℝ) : rootForceBesselDensity s (v t) =ᵐ[vol] fun ξ => ‖z t ξ‖ ^ 2 :=
    rootForceBesselDensity_ae_eq_coordinate s (f t) (z t) (hz t)
  have hsi (t : ℝ) : Integrable (rootForceBesselDensity s (v t)) vol :=
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (z t))).mp (Lp.memLp (z t))).congr (heq t).symm
  have htrace : rootForceBesselTimeDensity s v = fun t => ‖z t‖ ^ (4 / 3 : ℝ) := by
    funext t
    unfold rootForceBesselTimeDensity
    rw [integral_congr_ae (heq t), integral_sq_norm_lp_eq,
      ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
  have hti' : Integrable (rootForceBesselTimeDensity s v) volume := by
    rw [htrace]
    exact hti
  have hbound := rootForceMixedSize_scale_le_bessel_of_frequencyFloor
    hq hs hr v hsupp hsm hsi htm hti'
  simpa only [rootForceBesselMixedSize, htrace] using hbound

end NavierStokes
