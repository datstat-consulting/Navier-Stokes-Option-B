import AffineBesselLeray

open scoped InnerProductSpace

namespace NavierStokes

local notation "C³" => EuclideanSpace ℂ (Fin 3)

private theorem inner_complexAffineVelocity_dot (a b : Space) :
    ⟪complexAffineVelocity a, complexAffineVelocity b⟫_ℂ = (dotVelocity a b : ℂ) := by
  rw [PiLp.inner_apply, dotVelocity, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  change ⟪(a i : ℂ), (b i : ℂ)⟫_ℂ = (↑(a i * b i) : ℂ)
  rw [RCLike.inner_apply', Complex.conj_ofReal, Complex.ofReal_mul, mul_comm]

private theorem inner_complexAffineBasis (i : Fin 3) (v : C³) :
    ⟪complexAffineVelocity (basis i), v⟫_ℂ = v i := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · change ⟪(basis i i : ℂ), (v i : ℂ)⟫_ℂ = v i
    simp [basis]
  · intro j _ hj
    change ⟪(basis i j : ℂ), (v j : ℂ)⟫_ℂ = 0
    simp [basis, hj]
  · simp

private theorem adjoint_affineFrameInverseTranspose_apply_real (F : Space ≃L[ℝ] Space) (v : Space) :
    (affineFrameInverseTranspose F).toContinuousLinearMap.adjoint (complexAffineVelocity v) =
      complexAffineVelocity (F.symm v) := by
  apply PiLp.ext
  intro i
  rw [← inner_complexAffineBasis i, ContinuousLinearMap.adjoint_inner_right]
  rw [show (affineFrameInverseTranspose F).toContinuousLinearMap (complexAffineVelocity (basis i)) =
    complexAffineVelocity (spatialTranspose F.symm.toContinuousLinearMap (basis i)) from
    affineFrameInverseTranspose_apply_real F (basis i)]
  rw [← inner_complexAffineBasis i (complexAffineVelocity (F.symm v)),
    inner_complexAffineVelocity_dot, inner_complexAffineVelocity_dot, dotVelocity_spatialTranspose]
  rfl

/-- The pressure metric `D*D` raises exactly the same covector index as the
    real physical transport in the cutoff energy equation. -/
theorem affineFramePressureMetric_apply_real (F : Space ≃L[ℝ] Space) (v : Space) :
    let D := (affineFrameInverseTranspose F).toContinuousLinearMap
    (D.adjoint.comp D) (complexAffineVelocity v) = complexAffineVelocity (affineSharp F v) := by
  intro D
  change D.adjoint (affineFrameInverseTranspose F (complexAffineVelocity v)) = _
  rw [affineFrameInverseTranspose_apply_real, adjoint_affineFrameInverseTranspose_apply_real]
  rfl

theorem affineFramePressureMetric_eq_complexAffineOperator (F : Space ≃L[ℝ] Space) :
    let D := (affineFrameInverseTranspose F).toContinuousLinearMap
    D.adjoint.comp D = complexAffineOperator (affineSharp F) := by
  intro D
  ext1 v
  have hv : v = complexAffineVelocity (fun i => (v i).re) +
      Complex.I • complexAffineVelocity (fun i => (v i).im) := by
    apply PiLp.ext
    intro i
    change v i = ((v i).re : ℂ) + Complex.I * ((v i).im : ℂ)
    rw [mul_comm Complex.I, Complex.re_add_im]
  rw [hv, map_add, map_add, map_smul, map_smul, affineFramePressureMetric_apply_real,
    affineFramePressureMetric_apply_real, complexAffineOperator_apply_real, complexAffineOperator_apply_real]

noncomputable local instance : NormedSpace ℝ (C³ →L[ℂ] C³) := NormedSpace.complexToReal

/-- The metric applied to the exact pressure stress is controlled by
    the inverse-frame norm, independently of the finite Fourier band. -/
theorem norm_affineFramePressureMetric_le_of_inverse_bound (F : Space ≃L[ℝ] Space)
    {M : ℝ} (hF : ‖F.symm.toContinuousLinearMap‖ ≤ M) :
    let D := (affineFrameInverseTranspose F).toContinuousLinearMap
    ‖D.adjoint.comp D‖ ≤ ((‖complexAffineOperator‖ * ‖spatialTranspose‖) * M) ^ 2 := by
  intro D
  have hC : 0 ≤ ‖complexAffineOperator‖ * ‖spatialTranspose‖ := by positivity
  have hD : ‖D‖ ≤ (‖complexAffineOperator‖ * ‖spatialTranspose‖) * M :=
    (norm_affineFrameInverseTranspose_le F).trans
      (mul_le_mul_of_nonneg_left hF hC)
  calc
    _ ≤ ‖D.adjoint‖ * ‖D‖ := D.adjoint.opNorm_comp_le D
    _ = ‖D‖ ^ 2 := by rw [ContinuousLinearMap.adjoint.norm_map, pow_two]
    _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) hD 2

end NavierStokes
