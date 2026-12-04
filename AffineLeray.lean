import AffineOneForm

/-!
# Leray projection in the affine one-form convention

The pressure direction is the transformed covector. The divergence
symbol pairs that covector with the velocity after raising its index.
This gives a projection conjugate to the physical Leray projection.
-/

open Set

namespace NavierStokes

private noncomputable def dotVelocityMap (ξ : Space) : Space →L[ℝ] ℝ :=
  ∑ i : Fin 3, ξ i • ContinuousLinearMap.proj i

private theorem dotVelocityMap_apply (ξ v : Space) : dotVelocityMap ξ v = dotVelocity ξ v := by
  simp only [dotVelocityMap, dotVelocity, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]

noncomputable def spatialLeray (ξ : Space) : Space →L[ℝ] Space :=
  ContinuousLinearMap.id ℝ Space -
    (dotVelocityMap ξ).smulRight ((dotVelocity ξ ξ)⁻¹ • ξ)

theorem spatialLeray_apply (ξ v : Space) :
    spatialLeray ξ v = v - (dotVelocity ξ v / dotVelocity ξ ξ) • ξ := by
  simp only [spatialLeray, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, dotVelocityMap_apply, smul_smul, div_eq_mul_inv]

noncomputable def affineCovectorLeray (e : Space ≃L[ℝ] Space) (ξ : Space) : Space →L[ℝ] Space :=
  ContinuousLinearMap.id ℝ Space -
    ((dotVelocityMap ξ).comp (affineSharp e)).smulRight
      ((dotVelocity ξ (affineSharp e ξ))⁻¹ • ξ)

theorem affineCovectorLeray_apply (e : Space ≃L[ℝ] Space) (ξ v : Space) :
    affineCovectorLeray e ξ v = v -
      (dotVelocity ξ (affineSharp e v) / dotVelocity ξ (affineSharp e ξ)) • ξ := by
  simp only [affineCovectorLeray, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, dotVelocityMap_apply,
    smul_smul, div_eq_mul_inv]

private theorem dotVelocity_affineSharp_eq (e : Space ≃L[ℝ] Space) (ξ v : Space) :
    dotVelocity ξ (affineSharp e v) =
      dotVelocity (spatialTranspose e.symm.toContinuousLinearMap ξ) (spatialTranspose e.symm.toContinuousLinearMap v) := by
  rw [dotVelocity_spatialTranspose, affineSharp, ContinuousLinearMap.comp_apply]

private theorem dotVelocity_affineSharp_self_pos {e : Space ≃L[ℝ] Space} {ξ : Space} (hξ : ξ ≠ 0) :
    0 < dotVelocity ξ (affineSharp e ξ) := by
  rw [dotVelocity_affineSharp_eq]
  let v := spatialTranspose e.symm.toContinuousLinearMap ξ
  change 0 < dotVelocity v v
  have hd : dotVelocity v v = squaredSpeed v := by simp only [dotVelocity, squaredSpeed, pow_two]
  rw [hd]
  apply lt_of_le_of_ne (squaredSpeed_nonneg v)
  intro hz
  have hv := eq_zero_of_squaredSpeed_zero hz.symm
  have h := spatialTranspose_symm_apply e.symm ξ
  change spatialTranspose e.toContinuousLinearMap v = ξ at h
  rw [hv, map_zero] at h
  exact hξ h.symm

theorem affineCovectorLeray_kills_pressure (e : Space ≃L[ℝ] Space) (ξ : Space) :
    affineCovectorLeray e ξ ξ = 0 := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · exact map_zero _
  · rw [affineCovectorLeray_apply, div_self (dotVelocity_affineSharp_self_pos (e := e) hξ).ne', one_smul, sub_self]

theorem affineCovectorLeray_metric_solenoidal (e : Space ≃L[ℝ] Space) (ξ w : Space) :
    dotVelocity ξ (affineSharp e (affineCovectorLeray e ξ w)) = 0 := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [dotVelocity]
  · rw [affineCovectorLeray_apply, ← dotVelocityMap_apply, map_sub, map_smul, map_sub, map_smul]
    simp only [dotVelocityMap_apply, smul_eq_mul]
    field_simp [(dotVelocity_affineSharp_self_pos (e := e) hξ).ne']
    ring

theorem affineCovectorLeray_intertwines (e : Space ≃L[ℝ] Space) (ξ v : Space) :
    affineCovectorLeray e (spatialTranspose e.toContinuousLinearMap ξ)
        (spatialTranspose e.toContinuousLinearMap v) =
      spatialTranspose e.toContinuousLinearMap (spatialLeray ξ v) := by
  rw [affineCovectorLeray_apply, spatialLeray_apply, map_sub, map_smul]
  simp only [dotVelocity_affineSharp_eq, spatialTranspose_symm_apply]

/-- Differentiation of a projected physical mode in the moving frame
    adds precisely the stretching derivative of its pullback. -/
theorem affineCovectorLeray_hasDerivWithinAt {τ : ℝ} {J : Set ℝ}
    {F : ℝ → Space ≃L[ℝ] Space} {F' : Space →L[ℝ] Space}
    {v : ℝ → Space} {v' : Space}
    (hF : HasDerivWithinAt (fun s => (F s).toContinuousLinearMap) F' J τ)
    (hv : HasDerivWithinAt v v' J τ) (ξ : Space) :
    HasDerivWithinAt (fun s => affineCovectorLeray (F s) (spatialTranspose (F s).toContinuousLinearMap ξ)
      (spatialTranspose (F s).toContinuousLinearMap (v s)))
      (spatialTranspose F' (spatialLeray ξ (v τ)) +
        spatialTranspose (F τ).toContinuousLinearMap (spatialLeray ξ v')) J τ := by
  simp_rw [affineCovectorLeray_intertwines]
  exact (spatialTranspose.hasFDerivAt.comp_hasDerivWithinAt τ hF).clm_apply
    ((spatialLeray ξ).hasFDerivAt.comp_hasDerivWithinAt τ hv)

end NavierStokes
