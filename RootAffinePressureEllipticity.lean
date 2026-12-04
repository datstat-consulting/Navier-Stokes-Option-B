import AffineLerayTransport

open Set
open scoped InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- A forward frame bound gives the coercivity constant for its pressure symbol. -/
theorem affinePressureEllipticity_of_frame_bound (A : V ≃L[ℝ] V) {M : ℝ}
    (hM : 0 < M) (hA : ‖A.toContinuousLinearMap‖ ≤ M) (ξ : V) :
    (M ^ 2)⁻¹ * ‖ξ‖ ^ 2 ≤ ‖A.symm.toContinuousLinearMap.adjoint ξ‖ ^ 2 := by
  let η := A.symm.toContinuousLinearMap.adjoint ξ
  have hcomp : A.symm.toContinuousLinearMap.comp A.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ V := ContinuousLinearMap.ext A.symm_apply_apply
  have hξ : A.toContinuousLinearMap.adjoint η = ξ := by
    simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, η] using
      congrArg (fun L : V →L[ℝ] V => L.adjoint ξ) hcomp
  have hNorm : ‖ξ‖ ≤ M * ‖η‖ := by
    have h := A.toContinuousLinearMap.adjoint.le_opNorm η
    rw [hξ, ContinuousLinearMap.adjoint.norm_map] at h
    exact h.trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  calc
    (M ^ 2)⁻¹ * ‖ξ‖ ^ 2 = ‖ξ‖ ^ 2 / M ^ 2 := by rw [div_eq_mul_inv, mul_comm]
    _ ≤ ‖η‖ ^ 2 := (div_le_iff₀ (pow_pos hM 2)).2 (by
      simpa only [mul_pow, mul_comm] using pow_le_pow_left₀ (norm_nonneg ξ) hNorm 2)

/-- A common forward frame bound fixes the same pressure ellipticity
    constant for an entire family of root strips. -/
theorem exists_uniform_affinePressureEllipticity_of_frame_bound (M : ℝ) :
    ∃ c > (0 : ℝ), ∀ (F : Space ≃L[ℝ] Space), ‖F.toContinuousLinearMap‖ ≤ M → ∀ ξ : V,
      c * ‖ξ‖ ^ 2 ≤ ‖(affineEuclideanFrame F).symm.toContinuousLinearMap.adjoint ξ‖ ^ 2 := by
  let chart := EuclideanSpace.equiv (Fin 3) ℝ
  let N := max 1 (‖chart.symm.toContinuousLinearMap‖ * (M * ‖chart.toContinuousLinearMap‖))
  have hN : 0 < N := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨(N ^ 2)⁻¹, inv_pos.mpr (pow_pos hN 2), fun F hF ξ => ?_⟩
  apply affinePressureEllipticity_of_frame_bound (affineEuclideanFrame F) hN _ ξ
  change ‖chart.symm.toContinuousLinearMap.comp (F.toContinuousLinearMap.comp chart.toContinuousLinearMap)‖ ≤ N
  have hCore := (F.toContinuousLinearMap.opNorm_comp_le chart.toContinuousLinearMap).trans
    (mul_le_mul_of_nonneg_right hF (norm_nonneg _))
  exact ((chart.symm.toContinuousLinearMap.opNorm_comp_le _).trans
    (mul_le_mul_of_nonneg_left hCore (norm_nonneg _))).trans (le_max_right _ _)

/-- On a compact time set, a continuous affine frame supplies one positive
    pressure ellipticity constant for every frequency and time. -/
theorem exists_affinePressureEllipticity_of_continuousOn {J : Set ℝ} (hJ : IsCompact J)
    (F : ℝ → Space ≃L[ℝ] Space)
    (hF : ContinuousOn (fun t => (F t).toContinuousLinearMap) J) :
    ∃ c > (0 : ℝ), ∀ t ∈ J, ∀ ξ : V,
      c * ‖ξ‖ ^ 2 ≤ ‖(affineEuclideanFrame (F t)).symm.toContinuousLinearMap.adjoint ξ‖ ^ 2 := by
  let chart := EuclideanSpace.equiv (Fin 3) ℝ
  have hFrame : ContinuousOn (fun t => (affineEuclideanFrame (F t)).toContinuousLinearMap) J := by
    change ContinuousOn (fun t => chart.symm.toContinuousLinearMap.comp
      ((F t).toContinuousLinearMap.comp chart.toContinuousLinearMap)) J
    exact continuousOn_const.clm_comp (hF.clm_comp continuousOn_const)
  obtain ⟨B, hB⟩ := hJ.exists_bound_of_continuousOn hFrame
  let M := max 1 B
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨(M ^ 2)⁻¹, inv_pos.mpr (pow_pos hM 2), fun t ht ξ => ?_⟩
  exact affinePressureEllipticity_of_frame_bound (affineEuclideanFrame (F t)) hM
    ((hB t ht).trans (le_max_right _ _)) ξ

end NavierStokes
