import RootForceBesselContraction
import RootForceTimeCoordinateBound

open Filter MeasureTheory
open scoped ENNReal SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol

private theorem rootForce_coordinate_density
    (s : ℝ) (f : ℝ → 𝓢(V, C³)) (z : ℝ → Packet)
    (hz : ∀ t, RepresentsFourierSobolev s ((f t).toLp 2 vol) (z t)) :
    (∀ t, Integrable (rootForceBesselDensity s (f t : V → C³)) vol) ∧
      rootForceBesselTimeDensity s (fun t => (f t : V → C³)) =
        fun t => ‖z t‖ ^ (4 / 3 : ℝ) := by
  have hD (t : ℝ) := rootForceBesselDensity_ae_eq_coordinate s (f t) (z t) (hz t)
  constructor
  · intro t
    exact ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (z t))).mp
      (Lp.memLp (z t))).congr (hD t).symm
  · funext t
    unfold rootForceBesselTimeDensity
    rw [integral_congr_ae (hD t), integral_sq_norm_lp_eq, ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (norm_nonneg _)]

/-- The (L^{4/3}) Bessel coordinate of a child force is contractive
    under scalar parabolic dilation to a future-minimum root. -/
theorem exists_rootForceScaled_coordinate_timeLp_le
    {s : ℝ} (hs : 0 ≤ s) (q : ℝˣ) (hq : 1 ≤ (q : ℝ))
    {f : ℝ → 𝓢(V, C³)} (hf : Continuous f)
    (z : ℝ → Packet)
    (hz : ∀ t, RepresentsFourierSobolev (-s) ((f t).toLp 2 vol) (z t))
    (hzi : Integrable (fun t => ‖z t‖ ^ (4 / 3 : ℝ)) volume) :
    let zRoot := fun t =>
      negativeBesselSnapshot s hs ((rootForceScaledSchwartz q 0 f t).toLp 2 vol)
    ∃ hChild : MemLp z (4 / 3) volume, ∃ hRoot : MemLp zRoot (4 / 3) volume,
      ‖hRoot.toLp zRoot‖ ≤ ‖hChild.toLp z‖ := by
  let F := rootForceScaledSchwartz q 0 f
  let Z := fun t => negativeBesselSnapshot s hs ((F t).toLp 2 vol)
  let R := fun t => (F t : V → C³)
  have hR : R = rootForceParabolicScale (q : ℝ) (fun t => (f t : V → C³)) :=
    funext (rootForceScaledSchwartz_eq_parabolicScale q f)
  have hZ : Continuous Z := continuous_rootForceScaledSchwartz_coordinate hs q 0 hf
  have hz' : Continuous z := by
    have heq : z = fun t => negativeBesselSnapshot s hs ((f t).toLp 2 vol) :=
      funext fun t => (hz t).unique (represents_negativeBesselSnapshot s hs _)
    rw [heq]
    exact (continuous_negativeBesselSnapshot s hs).comp
      ((SchwartzMap.toLpCLM ℂ C³ 2 vol).continuous.comp hf)
  have hZRep (t : ℝ) : RepresentsFourierSobolev (-s) ((F t).toLp 2 vol) (Z t) :=
    represents_negativeBesselSnapshot s hs _
  obtain ⟨hsi, hChildTrace⟩ := rootForce_coordinate_density (-s) f z hz
  obtain ⟨hRootSpace, hRootTrace⟩ := rootForce_coordinate_density (-s) F Z hZRep
  change rootForceBesselTimeDensity (-s) R = _ at hRootTrace
  have hti : Integrable (rootForceBesselTimeDensity (-s) (fun t => (f t : V → C³))) volume := by
    rwa [hChildTrace]
  have htm : AEStronglyMeasurable (rootForceBesselTimeDensity (-s) R) volume := by
    rw [hRootTrace]
    exact (hZ.norm.rpow_const fun _ => Or.inr (by norm_num : (0 : ℝ) ≤ 4 / 3)).aestronglyMeasurable
  have hsm : ∀ t, AEStronglyMeasurable (rootForceBesselDensity (-s) (R t)) vol :=
    fun t => (hRootSpace t).aestronglyMeasurable
  rw [hR] at hsm htm
  obtain ⟨_, hRootInt, hbound⟩ := rootForceBesselMixedSize_scale_le_of_one_le
    hq (neg_nonpos.mpr hs) (fun t => (f t : V → C³)) hsi hsm hti htm
  rw [← hR, hRootTrace] at hRootInt
  obtain ⟨hChild, hChildNorm⟩ :=
    exists_memLp_fourThirds_norm_eq_integral_rpow z hz'.aestronglyMeasurable hzi
  obtain ⟨hRoot, hRootNorm⟩ :=
    exists_memLp_fourThirds_norm_eq_integral_rpow Z hZ.aestronglyMeasurable hRootInt
  refine ⟨hChild, hRoot, ?_⟩
  change ‖hRoot.toLp Z‖ ≤ ‖hChild.toLp z‖
  rw [← hR, rootForceBesselMixedSize, rootForceBesselMixedSize, hRootTrace, hChildTrace] at hbound
  simpa only [hRootNorm, hChildNorm] using hbound

end NavierStokes
