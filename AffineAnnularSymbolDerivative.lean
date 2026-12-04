import AffineAnnularCutoffTransport

open Filter MeasureTheory Set
open scoped ContDiff ENNReal SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "End" => (V →L[ℝ] V)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2

private theorem adjointFrame_inverse_comp (A : V ≃L[ℝ] V) :
    A.toContinuousLinearMap.adjoint.comp A.symm.toContinuousLinearMap.adjoint =
      ContinuousLinearMap.id ℝ V := by
  have h : A.symm.toContinuousLinearMap.comp A.toContinuousLinearMap = ContinuousLinearMap.id ℝ V :=
    ContinuousLinearMap.ext A.symm_apply_apply
  rw [← ContinuousLinearMap.adjoint_comp, h, ContinuousLinearMap.adjoint_id]

/-- The adjoint of the spatial frame acting on reference frequencies. -/
noncomputable def affineAnnularAdjointFrame (A : V ≃L[ℝ] V) : V ≃L[ℝ] V where
  toLinearEquiv :=
    { toLinearMap := A.toContinuousLinearMap.adjoint.toLinearMap
      invFun := A.symm.toContinuousLinearMap.adjoint
      left_inv := fun ξ => congrArg (fun L : End => L ξ) (adjointFrame_inverse_comp A.symm)
      right_inv := fun ξ => congrArg (fun L : End => L ξ) (adjointFrame_inverse_comp A) }
  continuous_toFun := A.toContinuousLinearMap.adjoint.continuous
  continuous_invFun := A.symm.toContinuousLinearMap.adjoint.continuous

/-- A fixed restarted-chart symbol expressed in reference frequencies. -/
noncomputable def affineAnnularReferenceSymbol (A : V ≃L[ℝ] V) (p : 𝓢(V, ℂ)) : 𝓢(V, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (affineAnnularAdjointFrame A) p

theorem affineAnnularReferenceSymbol_apply (A : V ≃L[ℝ] V) (p : 𝓢(V, ℂ)) (ξ : V) :
    affineAnnularReferenceSymbol A p ξ = p (A.toContinuousLinearMap.adjoint ξ) := rfl

theorem affineAnnularReferenceSymbol_apply_inverse (A : V ≃L[ℝ] V) (p : 𝓢(V, ℂ)) (ξ : V) :
    affineAnnularReferenceSymbol A p (A.symm.toContinuousLinearMap.adjoint ξ) = p ξ := by
  change p ((affineAnnularAdjointFrame A) ((affineAnnularAdjointFrame A).symm ξ)) = p ξ
  rw [ContinuousLinearEquiv.apply_symm_apply]

/-- The derivative symbol in the reference chart is the affine transport
    symbol evaluated at the pulled-back frequency. -/
theorem affineAnnularReferenceSymbol_transport_apply
    (A : V ≃L[ℝ] V) (A' : End) (p : 𝓢(V, ℂ)) (ξ : V) :
    affineAnnularReferenceSymbol A
        (schwartzAffineAnnularTransportSymbol (A.symm.toContinuousLinearMap.comp A') p) ξ =
      fderiv ℝ (⇑p) (A.toContinuousLinearMap.adjoint ξ) (A'.adjoint ξ) := by
  rw [affineAnnularReferenceSymbol_apply, schwartzAffineAnnularTransportSymbol_apply,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply]
  change fderiv ℝ (⇑p) (A.toContinuousLinearMap.adjoint ξ)
    (A'.adjoint ((affineAnnularAdjointFrame A).symm (affineAnnularAdjointFrame A ξ))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

set_option maxHeartbeats 800000 in
private theorem norm_schwartz_symbol_taylor_remainder (p : 𝓢(V, ℂ)) (x y : V) :
    ‖p y - p x - fderiv ℝ (⇑p) x (y - x)‖ ≤
      SchwartzMap.seminorm ℂ 0 2 p * ‖y - x‖ ^ 2 := by
  let H := SchwartzMap.seminorm ℂ 0 2 p
  have hH : 0 ≤ H := apply_nonneg _ _
  have hsmooth : ContDiff ℝ ∞ (⇑p) := p.smooth ⊤
  have hp : Differentiable ℝ (⇑p) := hsmooth.differentiable (by simp)
  have hp'smooth : ContDiff ℝ 1 (fderiv ℝ (⇑p)) :=
    (show ContDiff ℝ 2 (⇑p) from p.smooth 2).fderiv_right (by norm_num)
  have hp' : Differentiable ℝ (fderiv ℝ (⇑p)) := hp'smooth.differentiable (by simp)
  have hHessian (z : V) : ‖fderiv ℝ (fderiv ℝ (⇑p)) z‖ ≤ H := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    simpa only [pow_zero, one_mul] using SchwartzMap.le_seminorm ℂ 0 2 p z
  have hDifference (z : V) : ‖fderiv ℝ (⇑p) z - fderiv ℝ (⇑p) x‖ ≤ H * ‖z - x‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun v _ => hp' v) (fun v _ => hHessian v)
      (mem_univ x) (mem_univ z)
  let r (z : V) := p z - p x - fderiv ℝ (⇑p) x (z - x)
  have hr (z : V) : HasFDerivAt r (fderiv ℝ (⇑p) z - fderiv ℝ (⇑p) x) z :=
    ((hp z).hasFDerivAt.sub_const (p x)).sub ((fderiv ℝ (⇑p) x).hasFDerivAt.comp z
      ((hasFDerivAt_id z).sub_const x))
  let R := ‖y - x‖
  have hBound (z : V) (hz : z ∈ Metric.closedBall x R) : ‖fderiv ℝ r z‖ ≤ H * R := by
    rw [(hr z).fderiv]
    exact (hDifference z).trans (mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hz) hH)
  have h := (convex_closedBall x R).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hr z).differentiableAt) hBound (Metric.mem_closedBall_self (norm_nonneg _))
    (show y ∈ Metric.closedBall x R by rw [Metric.mem_closedBall, dist_eq_norm])
  have hzero : r x = 0 := by simp [r]
  rw [hzero, sub_zero] at h
  simpa only [r, R, pow_two, mul_assoc] using h

private theorem mul_le_half_of_le_div_twice {C ε a : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a)
    (h : a ≤ ε / (2 * (C + 1))) : C * a ≤ ε / 2 := by
  have h' := (le_div_iff₀ (by positivity : 0 < 2 * (C + 1))).mp h
  nlinarith [h']

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 3000 in
/-- A compactly supported annular symbol has a uniform Taylor remainder
    along a differentiable frequency map that is invertible at the base time. -/
theorem uniform_schwartz_symbol_taylor_along_frame
    (p : 𝓢(V, ℂ)) (hp : HasCompactSupport (⇑p)) {J : Set ℝ} {τ : ℝ}
    {B : ℝ → End} {B' : End} (hB : HasDerivWithinAt B B' J τ)
    {K : ℝ} (hK : 0 < K) (hInv : ∀ ξ, ‖ξ‖ ≤ K * ‖B τ ξ‖) :
    ∀ ε > (0 : ℝ), ∀ᶠ t in 𝓝[J] τ, ∀ ξ,
      ‖p (B t ξ) - p (B τ ξ) - (t - τ) • fderiv ℝ (⇑p) (B τ ξ) (B' ξ)‖ ≤ ε * ‖t - τ‖ := by
  obtain ⟨r, hr⟩ := hp.isBounded.subset_closedBall (0 : V)
  let R := 2 * K * max r 1
  let H := SchwartzMap.seminorm ℂ 0 2 p
  let D := SchwartzMap.seminorm ℂ 0 1 p
  let M := ‖B'‖ + 1
  let c₁ := D * R
  let c₂ := H * (M * R) ^ 2
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hH : 0 ≤ H := apply_nonneg _ _
  have hD : 0 ≤ D := apply_nonneg _ _
  have hc₁ : 0 ≤ c₁ := mul_nonneg hD hR
  have hc₂ : 0 ≤ c₂ := mul_nonneg hH (sq_nonneg _)
  have hNear : ∀ᶠ t in 𝓝[J] τ, ‖B t - B τ‖ ≤ (2 * K)⁻¹ := by
    have hconst : ContinuousWithinAt (fun _ : ℝ => B τ) J τ := continuousWithinAt_const
    have hC : Tendsto (fun t => B t - B τ) (𝓝[J] τ) (𝓝 (0 : End)) := by
      simpa only [ContinuousWithinAt, sub_self] using hB.continuousWithinAt.sub hconst
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      hC.eventually (Metric.closedBall_mem_nhds (0 : End) (by positivity : 0 < (2 * K)⁻¹))
  have hOutside (t : ℝ) (ht : ‖B t - B τ‖ ≤ (2 * K)⁻¹) (ξ : V) (hξ : R < ‖ξ‖) :
      B t ξ ∉ tsupport (⇑p) := by
    intro hSupp
    have hCut : ‖B t ξ‖ ≤ max r 1 :=
      (show ‖B t ξ‖ ≤ r by simpa only [Metric.mem_closedBall, dist_zero_right] using hr hSupp).trans
        (le_max_left _ _)
    have hDelta : ‖B τ ξ - B t ξ‖ ≤ (2 * K)⁻¹ * ‖ξ‖ := by
      rw [norm_sub_rev]
      exact (ContinuousLinearMap.le_opNorm (B t - B τ) ξ).trans
        (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
    have hPlus : ‖B τ ξ‖ ≤ ‖B τ ξ - B t ξ‖ + ‖B t ξ‖ := by
      simpa only [sub_add_cancel] using norm_add_le (B τ ξ - B t ξ) (B t ξ)
    have hBound := (hInv ξ).trans (mul_le_mul_of_nonneg_left hPlus hK.le)
    have hSum := hBound.trans (mul_le_mul_of_nonneg_left (add_le_add hDelta hCut) hK.le)
    have hInvK : K * (2 * K)⁻¹ = 1 / 2 := by field_simp [hK.ne'] <;> ring
    rw [mul_add, ← mul_assoc K, hInvK] at hSum
    dsimp only [R] at hξ
    linarith
  intro ε hε
  have hSmall : ∀ᶠ t in 𝓝[J] τ, ‖t - τ‖ ≤ ε / (2 * (c₂ + 1)) := by
    have hBall := Metric.closedBall_mem_nhds τ (by positivity : 0 < ε / (2 * (c₂ + 1)))
    exact (nhdsWithin_le_nhds (show ∀ᶠ t in 𝓝 τ, ‖t - τ‖ ≤ ε / (2 * (c₂ + 1)) by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hBall))
  have hLittle := Asymptotics.isLittleO_iff.mp hB.isLittleO
  have hBasic := hLittle (show (0 : ℝ) < 1 by norm_num)
  have hFine := hLittle (show 0 < ε / (2 * (c₁ + 1)) by positivity)
  filter_upwards [hNear, hSmall, hBasic, hFine] with t htNear htSmall htBasic htFine ξ
  by_cases hξ : ‖ξ‖ ≤ R
  · let Δ := B t - B τ
    let e := Δ - (t - τ) • B'
    let a := ‖t - τ‖
    have hΔ : ‖Δ‖ ≤ M * a := by
      calc
        ‖Δ‖ = ‖e + (t - τ) • B'‖ := by rw [show e + (t - τ) • B' = Δ from sub_add_cancel _ _]
        _ ≤ ‖e‖ + ‖(t - τ) • B'‖ := norm_add_le _ _
        _ ≤ a + a * ‖B'‖ := by
          rw [norm_smul]
          exact add_le_add (by simpa only [e, Δ, a, one_mul] using htBasic) le_rfl
        _ = M * a := by dsimp only [M]; ring
    have hDiff : ‖B t ξ - B τ ξ‖ ≤ M * R * a := by
      calc
        _ ≤ ‖Δ‖ * ‖ξ‖ := Δ.le_opNorm ξ
        _ ≤ (M * a) * R := mul_le_mul hΔ hξ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))
        _ = _ := by ring
    have hRemainder := norm_schwartz_symbol_taylor_remainder p (B τ ξ) (B t ξ)
    have hFirst : ‖p (B t ξ) - p (B τ ξ) - fderiv ℝ (⇑p) (B τ ξ) (B t ξ - B τ ξ)‖ ≤
        (ε / 2) * a := by
      calc
        _ ≤ H * (M * R * a) ^ 2 := hRemainder.trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hDiff 2) hH)
        _ = (c₂ * a) * a := by dsimp only [c₂]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_half_of_le_div_twice hc₂ (norm_nonneg _) htSmall) (norm_nonneg _)
    have hGradient : ‖fderiv ℝ (⇑p) (B τ ξ)‖ ≤ D := by
      simpa only [pow_zero, one_mul, norm_iteratedFDeriv_one] using SchwartzMap.le_seminorm ℂ 0 1 p (B τ ξ)
    have hSecond : ‖fderiv ℝ (⇑p) (B τ ξ) (e ξ)‖ ≤ (ε / 2) * a := by
      calc
        _ ≤ D * (‖e‖ * ‖ξ‖) := ((fderiv ℝ (⇑p) (B τ ξ)).le_of_opNorm_le hGradient _).trans
          (mul_le_mul_of_nonneg_left (e.le_opNorm ξ) hD)
        _ ≤ c₁ * ((ε / (2 * (c₁ + 1))) * a) := by
          calc
            _ ≤ D * (((ε / (2 * (c₁ + 1))) * a) * R) :=
              mul_le_mul_of_nonneg_left (mul_le_mul htFine hξ (norm_nonneg _) (by positivity)) hD
            _ = _ := by dsimp only [c₁]; ring
        _ ≤ _ := by
          rw [← mul_assoc]
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact mul_le_half_of_le_div_twice hc₁ (by positivity) le_rfl
    have heq : p (B t ξ) - p (B τ ξ) - (t - τ) • fderiv ℝ (⇑p) (B τ ξ) (B' ξ) =
        (p (B t ξ) - p (B τ ξ) - fderiv ℝ (⇑p) (B τ ξ) (B t ξ - B τ ξ)) +
          fderiv ℝ (⇑p) (B τ ξ) (e ξ) := by
      simp only [e, Δ, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, map_sub, map_smul]
      abel
    rw [heq]
    exact (norm_add_le _ _).trans ((add_le_add hFirst hSecond).trans_eq (by dsimp only [a]; ring))
  · have ht := hOutside t htNear ξ (lt_of_not_ge hξ)
    have hτ := hOutside τ (by simpa only [sub_self, norm_zero] using (show 0 ≤ (2 * K)⁻¹ by positivity))
      ξ (lt_of_not_ge hξ)
    rw [image_eq_zero_of_notMem_tsupport ht, image_eq_zero_of_notMem_tsupport hτ,
      fderiv_of_notMem_tsupport ℝ hτ]
    simpa only [ContinuousLinearMap.zero_apply, Complex.real_smul, mul_zero, sub_zero, norm_zero] using
      mul_nonneg hε.le (norm_nonneg (t - τ))

set_option maxHeartbeats 950000 in
/-- The adjoint transport of a compactly supported Fourier cutoff is
    differentiable in operator norm. -/
theorem hasDerivWithinAt_affineAnnularReferenceMultiplier
    (p : 𝓢(V, ℂ)) (hp : HasCompactSupport (⇑p)) {J : Set ℝ} {τ : ℝ}
    {A : ℝ → V ≃L[ℝ] V} {A' : End}
    (hA : HasDerivWithinAt (fun t => (A t).toContinuousLinearMap) A' J τ) :
    HasDerivWithinAt (fun t => affineAnnularVelocityRealCLM (affineAnnularReferenceSymbol (A t) p))
      (affineAnnularVelocityRealCLM (affineAnnularReferenceSymbol (A τ)
        (schwartzAffineAnnularTransportSymbol ((A τ).symm.toContinuousLinearMap.comp A') p))) J τ := by
  let B (t : ℝ) := (A t).toContinuousLinearMap.adjoint
  let adj : End →L[ℝ] End := ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  have hB : HasDerivWithinAt B A'.adjoint J τ := adj.hasFDerivAt.comp_hasDerivWithinAt τ hA
  let K := max 1 ‖(A τ).symm.toContinuousLinearMap.adjoint‖
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have hInv (ξ : V) : ‖ξ‖ ≤ K * ‖B τ ξ‖ := by
    have h := ((A τ).symm.toContinuousLinearMap.adjoint).le_opNorm (B τ ξ)
    change ‖(affineAnnularAdjointFrame (A τ)).symm (affineAnnularAdjointFrame (A τ) ξ)‖ ≤ _ at h
    rw [ContinuousLinearEquiv.symm_apply_apply] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  refine hasDerivWithinAt_affineAnnularVelocityRealCLM_of_uniformTaylor _ _ (fun ε hε => ?_)
  filter_upwards [uniform_schwartz_symbol_taylor_along_frame p hp hB hK hInv ε hε] with t ht ξ
  rw [affineAnnularReferenceSymbol_transport_apply]
  simpa only [affineAnnularReferenceSymbol_apply, B] using ht ξ

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 3000 in
/-- The material derivative of the complementary annular packet, pushed
    back to the restarted chart, subtracts the affine symbol rate. -/
theorem hasDerivWithinAt_affineAnnularComplement_in_reference
    {A : ℝ → V ≃L[ℝ] V} {D : ℝ → C³ ≃L[ℂ] C³}
    (hdet : ∀ t, LinearMap.det (A t).toLinearEquiv.toLinearMap = 1)
    (p : 𝓢(V, ℂ)) (hp : HasCompactSupport (⇑p))
    {J : Set ℝ} {τ : ℝ} {A' : End} {w : ℝ → Packet} {w' : Packet}
    (hτ : τ ∈ J)
    (hA : HasDerivWithinAt (fun t => (A t).toContinuousLinearMap) A' J τ) :
    let pull (t : ℝ) := affinePacketCovectorPullback (A t).symm
      (affine_frame_det_symm_eq_one _ (hdet t)) (D t).symm
    let push := affinePacketCovectorPullback (A τ) (hdet τ) (D τ)
    let rate := schwartzAffineAnnularTransportSymbol ((A τ).symm.toContinuousLinearMap.comp A') p
    HasDerivWithinAt (fun t => pull t (w t)) w' J τ →
    HasDerivWithinAt (fun t => pull t (w t - affineAnnularVelocity p (w t)))
      (pull τ (push w' - affineAnnularVelocity p (push w') - affineAnnularVelocity rate (w τ))) J τ := by
  intro pull push rate hw
  let q (t : ℝ) := affineAnnularReferenceSymbol (A t) p
  let dq := affineAnnularReferenceSymbol (A τ) rate
  have hq := hasDerivWithinAt_affineAnnularReferenceMultiplier p hp hA
  have hRef := hasDerivWithinAt_annularComplement_in_reference_of_multiplier
    hdet p q dq (fun t _ => affineAnnularReferenceSymbol_apply_inverse (A t) p) hτ hq hw
  have hPullPush (v : Packet) : pull τ (push v) = v :=
    affinePacketCovectorPullback_inverse_apply (A τ) (hdet τ) (D τ) v
  have hPushPull : push (pull τ (w τ)) = w τ :=
    affinePacketCovectorPullback_inverse_apply (A τ).symm
      (affine_frame_det_symm_eq_one _ (hdet τ)) (D τ).symm (w τ)
  have hP : pull τ (affineAnnularVelocity p (push w')) = affineAnnularVelocity (q τ) w' := by
    have h := affineAnnularVelocity_covectorPullback (A τ) (hdet τ) (D τ) p (q τ)
      (affineAnnularReferenceSymbol_apply_inverse (A τ) p) w'
    change affineAnnularVelocity p (push w') = push (affineAnnularVelocity (q τ) w') at h
    rw [h, hPullPush]
  have hRate : pull τ (affineAnnularVelocity rate (w τ)) = affineAnnularVelocity dq (pull τ (w τ)) := by
    have h := affineAnnularVelocity_covectorPullback (A τ) (hdet τ) (D τ) rate dq
      (affineAnnularReferenceSymbol_apply_inverse (A τ) rate) (pull τ (w τ))
    change affineAnnularVelocity rate (push (pull τ (w τ))) =
      push (affineAnnularVelocity dq (pull τ (w τ))) at h
    rw [hPushPull] at h
    rw [h, hPullPush]
  have hSub (v z : Packet) : pull τ (v - z) = pull τ v - pull τ z := by
    simp only [pull, affinePacketCovectorPullback, ContinuousLinearEquiv.symm_symm, map_sub]
  have hRateEq : pull τ (push w' - affineAnnularVelocity p (push w') - affineAnnularVelocity rate (w τ)) =
      w' - affineAnnularVelocity (q τ) w' - affineAnnularVelocity dq (pull τ (w τ)) := by
    rw [hSub, hSub, hPullPush, hP, hRate]
  rw [hRateEq]
  exact hRef

#print axioms hasDerivWithinAt_affineAnnularReferenceMultiplier
#print axioms hasDerivWithinAt_affineAnnularComplement_in_reference

end NavierStokes
