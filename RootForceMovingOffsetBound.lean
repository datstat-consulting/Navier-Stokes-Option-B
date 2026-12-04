import RootForceAffineSpatialOffset

open Filter MeasureTheory
open scoped ENNReal FourierTransform SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol

private theorem rootSchwartzTranslation_toPacket (c : V) (f : 𝓢(V, C³)) :
    (rootSchwartzTranslation c f).toLp 2 vol =
      Lp.compMeasurePreserving (fun x : V => x + c) (measurePreserving_add_right vol c) (f.toLp 2 vol) := by
  apply Lp.ext
  have h := (f.coeFn_toLp 2 vol).comp_tendsto (measurePreserving_add_right vol c).quasiMeasurePreserving.tendsto_ae
  filter_upwards [(rootSchwartzTranslation c f).coeFn_toLp 2 vol,
    Lp.coeFn_compMeasurePreserving (f.toLp 2 vol) (measurePreserving_add_right vol c), h] with x h₁ h₂ h₃
  change f.toLp 2 vol (x + c) = f (x + c) at h₃
  rw [h₁, h₂, Function.comp_apply, h₃, rootSchwartzTranslation_apply]

private theorem negativeBesselSnapshot_zero_fourier (u : Packet) :
    negativeBesselSnapshot 0 le_rfl u = (𝓕 u : Packet) := by
  apply Lp.ext
  filter_upwards [represents_negativeBesselSnapshot 0 le_rfl u] with ξ hξ
  rw [hξ, neg_zero, annularSobolevWeight_zero, one_smul]

/-- Continuous frames and displacement give a continuous translated
    negative Sobolev coordinate for the exact affine force. -/
theorem continuous_rootForceAffineOffset_coordinate
    {s : ℝ} (hs : 0 ≤ s) (q : ℝˣ) (origin : ℝ)
    {A : ℝ → V ≃L[ℝ] V} (hdet : ∀ t, LinearMap.det (A t).toLinearEquiv.toLinearMap = 1)
    (hA : Continuous (fun t => (A t).toContinuousLinearMap))
    (hAi : Continuous (fun t => (A t).symm.toContinuousLinearMap))
    {G : ℝ → C³ ≃L[ℂ] C³} (hG : Continuous (fun t => (G t).symm.toContinuousLinearMap))
    {E : ℝ} (hE : ∀ t, ‖(A t).symm.toContinuousLinearMap‖ ≤ E)
    {offset : ℝ → V} (ho : Continuous offset) {f : ℝ → 𝓢(V, C³)} (hf : Continuous f) :
    Continuous (fun t => negativeBesselSnapshot s hs
      ((rootForceAffineOffsetSchwartz q origin (A t) (G t) (offset t) f t).toLp 2 vol)) := by
  let u (t : ℝ) := (rootForceAffineSchwartz q origin (A t) (G t) f t).toLp 2 vol
  let z (t : ℝ) := negativeBesselSnapshot 0 le_rfl ((rootForceScaledSchwartz q origin f t).toLp 2 vol)
  have hz : Continuous z := continuous_rootForceScaledSchwartz_coordinate le_rfl q origin hf
  have huF : Continuous (fun t => (𝓕 (u t) : Packet)) := by
    apply (continuous_rootForceAffine_coordinate le_rfl hdet hA hG hE hz).congr
    intro t
    have h := (rootForceAffineSchwartz_represented le_rfl q origin (A t) (hdet t) (G t) f t (z t)
      (represents_negativeBesselSnapshot 0 le_rfl _) (hE t)).1
    exact (h.unique (represents_negativeBesselSnapshot 0 le_rfl (u t))).trans
      (negativeBesselSnapshot_zero_fourier (u t))
  have hu : Continuous u := by
    apply ((Lp.fourierTransformₗᵢ V C³).symm.continuous.comp huF).congr
    intro t
    exact (Lp.fourierTransformₗᵢ V C³).symm_apply_apply (u t)
  let c (t : ℝ) : V := (q : ℝ)⁻¹ • (A t).symm (offset t)
  have hc : Continuous c := (hAi.clm_apply ho).const_smul _
  let g (t : ℝ) : C(V, V) := ⟨fun x => x + c t, continuous_id.add continuous_const⟩
  have hg : Continuous g :=
    ContinuousMap.continuous_of_continuous_uncurry g (continuous_snd.add (hc.comp continuous_fst))
  refine (continuous_negativeBesselSnapshot s hs).comp ?_
  exact (hu.compMeasurePreservingLp hg (fun t => measurePreserving_add_right vol (c t))
    ENNReal.ofNat_ne_top).congr fun t =>
      (rootSchwartzTranslation_toPacket (c t) (rootForceAffineSchwartz q origin (A t) (G t) f t)).symm

/-- The annular force estimate includes the shifted child clock and both
    moving chart centers. -/
theorem exists_rootForceAffineOffset_clock_coordinate_timeLp_bound
    {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r)
    (q : ℝˣ) (hq : 0 < (q : ℝ)) (origin : ℝ)
    {A : ℝ → V ≃L[ℝ] V} (hdet : ∀ t, LinearMap.det (A t).toLinearEquiv.toLinearMap = 1)
    (hA : Continuous (fun t => (A t).toContinuousLinearMap))
    (hAi : Continuous (fun t => (A t).symm.toContinuousLinearMap))
    {G : ℝ → C³ ≃L[ℂ] C³} (hG : Continuous (fun t => (G t).symm.toContinuousLinearMap))
    {E L : ℝ} (hE : ∀ t, ‖(A t).symm.toContinuousLinearMap‖ ≤ E)
    (hL : 0 ≤ L) (hGbound : ∀ᵐ t ∂(volume : Measure ℝ), ‖(G t).symm.toContinuousLinearMap‖ ≤ L)
    {offset : ℝ → V} (ho : Continuous offset) {f : ℝ → 𝓢(V, C³)} (hf : Continuous f) (z : ℝ → Packet)
    (hz : ∀ t, RepresentsFourierSobolev (-s) ((f t).toLp 2 vol) (z t))
    (hband : ∀ t, ∀ᵐ ξ ∂vol, ‖ξ‖ < r → (𝓕 ((f t).toLp 2 vol) : Packet) ξ = 0)
    (hsm : ∀ t, AEStronglyMeasurable (rootForceSobolevDensity (-s) (f t : V → C³)) vol)
    (htm : AEStronglyMeasurable (rootForceTimeDensity (-s) (fun t => (f t : V → C³))) volume)
    (hzi : Integrable (fun t => ‖z t‖ ^ (4 / 3 : ℝ)) volume) :
    let w := fun t => negativeBesselSnapshot s hs
      ((rootForceAffineOffsetSchwartz q origin (A t) (G t) (offset t) f t).toLp 2 vol)
    ∃ hChild : MemLp z (4 / 3) volume, ∃ hRoot : MemLp w (4 / 3) volume,
      ‖hRoot.toLp w‖ ≤ (L * ((max 1 E ^ (2 : ℕ)) ^ (s / 2))) *
        ((q : ℝ) ^ (-s) * ((1 + (r ^ 2)⁻¹) ^ (s / 2) * ‖hChild.toLp z‖)) := by
  intro w
  let v (t : ℝ) := negativeBesselSnapshot s hs ((rootForceAffineSchwartz q origin (A t) (G t) f t).toLp 2 vol)
  obtain ⟨hrep, hChild, hBase, hbound⟩ := exists_rootForceAffine_clock_coordinate_timeLp_bound
    hs hr q hq origin hdet hA hG hE hL hGbound hf z hz hband hsm htm hzi
  let vBase (t : ℝ) := negativeBesselCovectorPullback s hs (A t) (hdet t) (G t)
    (negativeBesselSnapshot s hs ((rootForceScaledSchwartz q origin f t).toLp 2 vol))
  have heq : vBase = v := funext fun t => (hrep t).unique (represents_negativeBesselSnapshot s hs _)
  have hv : MemLp v (4 / 3) volume := heq ▸ hBase
  obtain ⟨hw, hnorm⟩ := exists_memLp_rootForceAffineOffset_coordinate_norm_eq s hs q origin A G offset f id
    hv (continuous_rootForceAffineOffset_coordinate hs q origin hdet hA hAi hG hE ho hf).aestronglyMeasurable
  refine ⟨hChild, hw, hnorm.le.trans ?_⟩
  change ‖hv.toLp v‖ ≤ _
  rw [Lp.norm_toLp, ← heq]
  simpa only [Lp.norm_toLp] using hbound

end NavierStokes
