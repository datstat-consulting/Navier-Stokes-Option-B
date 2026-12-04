import AffineAnnularPacketDensity
import AffineLerayTransport

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet

set_option maxHeartbeats 650000 in
set_option maxRecDepth 2400 in
/-- The scalar annular multiplier intertwines with the covector pullback
    when its reference symbol is composed with the adjoint of the frame. -/
theorem affineAnnularVelocity_covectorPullback
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    (D : C³ ≃L[ℂ] C³) (p q : 𝓢(V, ℂ))
    (hq : ∀ ξ, q (A.symm.toContinuousLinearMap.adjoint ξ) = p ξ) (u : Packet) :
    affineAnnularVelocity p (affinePacketCovectorPullback A hdet D u) =
      affinePacketCovectorPullback A hdet D (affineAnnularVelocity q u) := by
  let F := Lp.fourierTransformₗᵢ V C³
  let B := A.symm.toContinuousLinearMap.adjoint
  let v := affinePacketCovectorPullback A hdet D u
  have hF (r : 𝓢(V, ℂ)) (z : Packet) :
      F (affineAnnularVelocity r z) = schwartzCutoffL2 r (F z) := F.apply_symm_apply _
  have hRight := (coeFn_schwartzCutoffL2 q (F u)).comp_tendsto
    (affine_inverse_adjoint_measurePreserving_of_det_one A hdet).quasiMeasurePreserving.tendsto_ae
  apply F.injective
  change F (affineAnnularVelocity p v) =
    F (affinePacketCovectorPullback A hdet D (affineAnnularVelocity q u))
  rw [hF]
  apply Lp.ext
  filter_upwards [coeFn_schwartzCutoffL2 p (F v), coeFn_fourier_affinePacketCovectorPullback A hdet D u,
    coeFn_fourier_affinePacketCovectorPullback A hdet D (affineAnnularVelocity q u), hRight]
    with ξ hCut hPull hPullCut hCutRef
  change F v ξ = D.symm (F u (B ξ)) at hPull
  change F (affinePacketCovectorPullback A hdet D (affineAnnularVelocity q u)) ξ =
    D.symm (F (affineAnnularVelocity q u) (B ξ)) at hPullCut
  change schwartzCutoffL2 q (F u) (B ξ) = q (B ξ) • F u (B ξ) at hCutRef
  rw [hCut, hPull, hPullCut, hF, hCutRef, hq, map_smul]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 2500 in
private theorem affineAnnularVelocityRealCLM_remainder (p q r : 𝓢(V, ℂ)) (c : ℝ) :
    affineAnnularVelocityRealCLM p - affineAnnularVelocityRealCLM q - c • affineAnnularVelocityRealCLM r =
      affineAnnularVelocityRealCLM (p - q - c • r) := by
  apply ContinuousLinearMap.ext
  intro u
  let F := (Lp.fourierTransformₗᵢ V C³).restrictScalars ℝ
  let P (χ : 𝓢(V, ℂ)) := schwartzCutoffL2 χ (F u)
  have hF (χ : 𝓢(V, ℂ)) : F (affineAnnularVelocityRealCLM χ u) = P χ :=
    (Lp.fourierTransformₗᵢ V C³).apply_symm_apply _
  apply F.injective
  change F (affineAnnularVelocityRealCLM p u - affineAnnularVelocityRealCLM q u -
      c • affineAnnularVelocityRealCLM r u) = F (affineAnnularVelocityRealCLM (p - q - c • r) u)
  rw [map_sub F, map_sub F, map_smul F, hF, hF, hF, hF]
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (P p - P q) (c • P r), Lp.coeFn_sub (P p) (P q), Lp.coeFn_smul c (P r),
    coeFn_schwartzCutoffL2 p (F u), coeFn_schwartzCutoffL2 q (F u), coeFn_schwartzCutoffL2 r (F u),
    coeFn_schwartzCutoffL2 (p - q - c • r) (F u)] with ξ h₁ h₂ h₃ hp hq hr h₄
  change (P p - P q - c • P r) ξ = (P p - P q) ξ - (c • P r) ξ at h₁
  change (P p - P q) ξ = P p ξ - P q ξ at h₂
  change (c • P r) ξ = c • P r ξ at h₃
  change P p ξ = p ξ • F u ξ at hp
  change P q ξ = q ξ • F u ξ at hq
  change P r ξ = r ξ • F u ξ at hr
  change P (p - q - c • r) ξ = (p - q - c • r) ξ • F u ξ at h₄
  have hAssoc : (c • r ξ) • F u ξ = c • (r ξ • F u ξ) := by
    apply PiLp.ext
    intro i
    change (c • r ξ) * F u ξ i = c • (r ξ * F u ξ i)
    simp only [Complex.real_smul, mul_assoc]
  rw [h₁, h₂, h₃, hp, hq, hr, h₄, SchwartzMap.sub_apply, SchwartzMap.sub_apply, SchwartzMap.smul_apply,
    sub_smul, sub_smul]
  exact congrArg (fun z : C³ => p ξ • F u ξ - q ξ • F u ξ - z) hAssoc.symm

set_option maxHeartbeats 750000 in
/-- A uniform scalar Taylor estimate differentiates the annular multiplier in
    operator norm on the chart interval. -/
theorem hasDerivWithinAt_affineAnnularVelocityRealCLM_of_uniformTaylor
    {J : Set ℝ} {τ : ℝ} (q : ℝ → 𝓢(V, ℂ)) (q' : 𝓢(V, ℂ))
    (hTaylor : ∀ ε > (0 : ℝ), ∀ᶠ t in 𝓝[J] τ,
      ∀ ξ, ‖q t ξ - q τ ξ - (t - τ) • q' ξ‖ ≤ ε * ‖t - τ‖) :
    HasDerivWithinAt (fun t => affineAnnularVelocityRealCLM (q t))
      (affineAnnularVelocityRealCLM q') J τ := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [hTaylor ε hε] with t ht
  let r := q t - q τ - (t - τ) • q'
  let b := ε * ‖t - τ‖
  have hb : 0 ≤ b := mul_nonneg hε.le (norm_nonneg _)
  have hr : SchwartzMap.seminorm ℂ 0 0 r ≤ b := by
    apply SchwartzMap.seminorm_le_bound ℂ 0 0 r hb
    intro ξ
    simpa only [r, pow_zero, one_mul, norm_iteratedFDeriv_zero, SchwartzMap.sub_apply,
      SchwartzMap.smul_apply] using ht ξ
  change ‖affineAnnularVelocityRealCLM (q t) - affineAnnularVelocityRealCLM (q τ) -
    (t - τ) • affineAnnularVelocityRealCLM q'‖ ≤ b
  rw [affineAnnularVelocityRealCLM_remainder]
  apply ContinuousLinearMap.opNorm_le_bound _ hb
  intro u
  exact (norm_affineAnnularVelocity_le r u).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg u))

set_option maxHeartbeats 780000 in
set_option maxRecDepth 2600 in
/-- Differentiate the complementary annular packet in the reference frame.
    The rate of the pulled-back symbol contributes with a minus sign. -/
theorem hasDerivWithinAt_annularComplement_in_reference_of_multiplier
    {A : ℝ → V ≃L[ℝ] V} {D : ℝ → C³ ≃L[ℂ] C³}
    (hdet : ∀ t, LinearMap.det (A t).toLinearEquiv.toLinearMap = 1)
    (p : 𝓢(V, ℂ)) (q : ℝ → 𝓢(V, ℂ)) (q' : 𝓢(V, ℂ))
    {J : Set ℝ} {τ : ℝ} {w : ℝ → Packet} {w' : Packet}
    (hq : ∀ t ∈ J, ∀ ξ, q t ((A t).symm.toContinuousLinearMap.adjoint ξ) = p ξ)
    (hτ : τ ∈ J)
    (hMultiplier : HasDerivWithinAt (fun t => affineAnnularVelocityRealCLM (q t))
      (affineAnnularVelocityRealCLM q') J τ) :
    let pull (t : ℝ) := affinePacketCovectorPullback (A t).symm
      (affine_frame_det_symm_eq_one _ (hdet t)) (D t).symm
    let ref (t : ℝ) := pull t (w t)
    HasDerivWithinAt ref w' J τ →
    HasDerivWithinAt (fun t => pull t (w t - affineAnnularVelocity p (w t)))
      (w' - affineAnnularVelocity (q τ) w' - affineAnnularVelocity q' (ref τ)) J τ := by
  intro pull ref hw
  have hCut (t : ℝ) (ht : t ∈ J) :
      pull t (affineAnnularVelocity p (w t)) = affineAnnularVelocity (q t) (ref t) := by
    have hPush : affinePacketCovectorPullback (A t) (hdet t) (D t) (pull t (w t)) = w t := by
      exact affinePacketCovectorPullback_inverse_apply (A t).symm
        (affine_frame_det_symm_eq_one _ (hdet t)) (D t).symm (w t)
    have h := affineAnnularVelocity_covectorPullback (A t) (hdet t) (D t) p (q t) (hq t ht) (ref t)
    change affineAnnularVelocity p (affinePacketCovectorPullback (A t) (hdet t) (D t) (pull t (w t))) =
      affinePacketCovectorPullback (A t) (hdet t) (D t) (affineAnnularVelocity (q t) (ref t)) at h
    rw [hPush] at h
    simpa only [pull, affinePacketCovectorPullback_inverse_apply] using congrArg (pull t) h
  have hSub (t : ℝ) (v z : Packet) :
      pull t (v - z) = pull t v - pull t z := by
    change (D t).toContinuousLinearMap.compLpL 2 vol
      (Lp.compMeasurePreserving (A t).symm _ (v - z)) = _
    simp only [pull, affinePacketCovectorPullback, ContinuousLinearEquiv.symm_symm, map_sub]
  have hDerivative := hw.sub (hMultiplier.clm_apply hw)
  change HasDerivWithinAt (fun t => ref t - affineAnnularVelocity (q t) (ref t))
    (w' - (affineAnnularVelocity q' (ref τ) + affineAnnularVelocity (q τ) w')) J τ at hDerivative
  rw [sub_add_eq_sub_sub, sub_right_comm] at hDerivative
  refine hDerivative.congr (fun t ht => ?_) ?_
  · rw [hSub, hCut t ht]
  · rw [hSub, hCut τ hτ]

#print axioms affineAnnularVelocity_covectorPullback
#print axioms hasDerivWithinAt_affineAnnularVelocityRealCLM_of_uniformTaylor
#print axioms hasDerivWithinAt_annularComplement_in_reference_of_multiplier

end NavierStokes
