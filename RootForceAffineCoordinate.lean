import RootForceHomogeneousScaling
import AffineLerayTransport

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol

/-- The scalar parabolic force pullback as a Schwartz field. -/
noncomputable def rootForceScaledSchwartz
    (q : ℝˣ) (origin : ℝ) (f : ℝ → 𝓢(V, C³)) (t : ℝ) : 𝓢(V, C³) :=
  (((q : ℝ) ^ 3 : ℝ) : ℂ) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (q • ContinuousLinearEquiv.refl ℝ V)
      (f ((q : ℝ) ^ 2 * (t - origin)))

theorem rootForceScaledSchwartz_apply
    (q : ℝˣ) (origin : ℝ) (f : ℝ → 𝓢(V, C³)) (t : ℝ) (x : V) :
    rootForceScaledSchwartz q origin f t x =
      (((q : ℝ) ^ 3 : ℝ) : ℂ) • f ((q : ℝ) ^ 2 * (t - origin)) ((q : ℝ) • x) := by
  simp only [rootForceScaledSchwartz, SchwartzMap.smul_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    ContinuousLinearEquiv.smul_apply, ContinuousLinearEquiv.refl_apply]

/-- On centered time coordinates, the Schwartz field is exactly the
    force used in the scalar integration and scaling estimate. -/
theorem rootForceScaledSchwartz_eq_parabolicScale (q : ℝˣ)
    (f : ℝ → 𝓢(V, C³)) (t : ℝ) :
    (rootForceScaledSchwartz q 0 f t : V → C³) =
      rootForceParabolicScale q (fun t => (f t : V → C³)) t := by
  funext x
  rw [rootForceScaledSchwartz_apply, sub_zero]
  rfl

/-- The force in a centered affine chart, including the constant
    covector action on its vector values. -/
noncomputable def rootForceAffineSchwartz
    (q : ℝˣ) (origin : ℝ) (A : V ≃L[ℝ] V) (G : C³ ≃L[ℂ] C³)
    (f : ℝ → 𝓢(V, C³)) (t : ℝ) : 𝓢(V, C³) :=
  SchwartzMap.postcompCLM G.symm.toContinuousLinearMap
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A (rootForceScaledSchwartz q origin f t))

theorem rootForceAffineSchwartz_apply
    (q : ℝˣ) (origin : ℝ) (A : V ≃L[ℝ] V) (G : C³ ≃L[ℂ] C³)
    (f : ℝ → 𝓢(V, C³)) (t : ℝ) (x : V) :
    rootForceAffineSchwartz q origin A G f t x =
      G.symm ((((q : ℝ) ^ 3 : ℝ) : ℂ) • f ((q : ℝ) ^ 2 * (t - origin)) ((q : ℝ) • A x)) := by
  simp only [rootForceAffineSchwartz, SchwartzMap.postcompCLM_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    ContinuousLinearEquiv.coe_coe, rootForceScaledSchwartz_apply]

/-- The Schwartz realization agrees with the existing physical covector
    pullback in the determinant-one charts where that operator is defined. -/
theorem rootForceAffineSchwartz_toLp
    (q : ℝˣ) (origin : ℝ) (A : V ≃L[ℝ] V)
    (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) (G : C³ ≃L[ℂ] C³)
    (f : ℝ → 𝓢(V, C³)) (t : ℝ) :
    (rootForceAffineSchwartz q origin A G f t).toLp 2 vol =
      affinePacketCovectorPullback A hdet G ((rootForceScaledSchwartz q origin f t).toLp 2 vol) := by
  let g := rootForceScaledSchwartz q origin f t
  let hA := affine_measurePreserving_of_det_one A hdet
  have hcoeff := (g.coeFn_toLp 2 vol).comp_tendsto hA.quasiMeasurePreserving.tendsto_ae
  apply Lp.ext
  filter_upwards [(rootForceAffineSchwartz q origin A G f t).coeFn_toLp 2 vol,
    coeFn_affinePacketCovectorPullback A hdet G (g.toLp 2 vol), hcoeff] with x hleft hright hscale
  change g.toLp 2 vol (A x) = g (A x) at hscale
  rw [hleft, hright, hscale, rootForceAffineSchwartz_apply]
  exact congrArg G.symm (rootForceScaledSchwartz_apply q origin f t (A x)).symm

set_option maxHeartbeats 800000 in
/-- The affine image of a scalar-dilated Schwartz force has the expected
    negative Sobolev coordinate, with the uniform frame norm factor. -/
theorem rootForceAffineSchwartz_represented
    {s : ℝ} (hs : 0 ≤ s) (q : ℝˣ) (origin : ℝ)
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    (G : C³ ≃L[ℂ] C³) (f : ℝ → 𝓢(V, C³)) (t : ℝ) (z : Packet)
    (hz : RepresentsFourierSobolev (-s) ((rootForceScaledSchwartz q origin f t).toLp 2 vol) z)
    {E : ℝ} (hE : ‖A.symm.toContinuousLinearMap‖ ≤ E) :
    let zRoot := negativeBesselCovectorPullback s hs A hdet G z
    RepresentsFourierSobolev (-s) ((rootForceAffineSchwartz q origin A G f t).toLp 2 vol) zRoot ∧
      ‖zRoot‖ ≤ ‖G.symm.toContinuousLinearMap‖ * ((max 1 E ^ (2 : ℕ)) ^ (s / 2)) * ‖z‖ := by
  intro zRoot
  let u := (rootForceScaledSchwartz q origin f t).toLp 2 vol
  have hcoord : negativeBesselSnapshot s hs u = z :=
    (represents_negativeBesselSnapshot s hs u).unique hz
  have hRoot : zRoot =
      negativeBesselSnapshot s hs ((rootForceAffineSchwartz q origin A G f t).toLp 2 vol) := by
    change negativeBesselCovectorPullback s hs A hdet G z = _
    rw [← hcoord, negativeBesselCovectorPullback_snapshot, ← rootForceAffineSchwartz_toLp]
  refine ⟨hRoot.symm ▸ represents_negativeBesselSnapshot s hs _, ?_⟩
  let M := G.symm.toContinuousLinearMap
  let P : Packet →L[ℝ] Packet := negativeBesselAffinePullback s hs A hdet
  let D := (max 1 E ^ (2 : ℕ)) ^ (s / 2)
  have hP : ‖P‖ ≤ D := norm_negativeBesselAffinePullback_le_of_inverse_norm_le s hs A hdet hE
  change ‖M.compLpL 2 vol (P z)‖ ≤ ‖M‖ * D * ‖z‖
  calc
    _ ≤ ‖M‖ * ‖P z‖ := (M.compLpL 2 vol).le_of_opNorm_le M.norm_compLpL_le (P z)
    _ ≤ ‖M‖ * (D * ‖z‖) := mul_le_mul_of_nonneg_left (P.le_of_opNorm_le hP z) (norm_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm


/-- A continuous Schwartz force gives a continuous negative Sobolev
    coordinate after scalar parabolic dilation. -/
theorem continuous_rootForceScaledSchwartz_coordinate
    {s : ℝ} (hs : 0 ≤ s) (q : ℝˣ) (origin : ℝ)
    {f : ℝ → 𝓢(V, C³)} (hf : Continuous f) :
    Continuous (fun t => negativeBesselSnapshot s hs ((rootForceScaledSchwartz q origin f t).toLp 2 vol)) := by
  let D : 𝓢(V, C³) →L[ℂ] 𝓢(V, C³) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (q • ContinuousLinearEquiv.refl ℝ V)
  have hclock : Continuous (fun t : ℝ => (q : ℝ) ^ 2 * (t - origin)) :=
    continuous_const.mul (continuous_id.sub continuous_const)
  have hscaled : Continuous (rootForceScaledSchwartz q origin f) :=
    (D.continuous.comp (hf.comp hclock)).const_smul (((q : ℝ) ^ 3 : ℝ) : ℂ)
  exact (continuous_negativeBesselSnapshot s hs).comp
    ((SchwartzMap.toLpCLM ℂ C³ 2 vol).continuous.comp hscaled)

/-- Continuous determinant-one frames and covector maps transport a
    continuous Bessel coordinate to a continuous root coordinate. -/
theorem continuous_rootForceAffine_coordinate
    {s : ℝ} (hs : 0 ≤ s) {A : ℝ → V ≃L[ℝ] V}
    (hdet : ∀ t, LinearMap.det (A t).toLinearEquiv.toLinearMap = 1)
    (hA : Continuous (fun t => (A t).toContinuousLinearMap))
    {G : ℝ → C³ ≃L[ℂ] C³} (hG : Continuous (fun t => (G t).symm.toContinuousLinearMap))
    {E : ℝ} (hE : ∀ t, ‖(A t).symm.toContinuousLinearMap‖ ≤ E)
    {z : ℝ → Packet} (hz : Continuous z) :
    Continuous (fun t => negativeBesselCovectorPullback s hs (A t) (hdet t) (G t) (z t)) := by
  have hP : Continuous (fun t => negativeBesselAffinePullback s hs (A t) (hdet t) (z t)) :=
    continuous_negativeBesselAffinePullback s hs hdet hA hE hz
  have hC : Continuous (fun t => (G t).symm.toContinuousLinearMap.compLpL 2 vol) :=
    continuous_affineCoefficientLpLift.comp hG
  exact hC.clm_apply hP

end NavierStokes
