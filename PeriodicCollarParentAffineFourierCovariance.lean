import PeriodicCollarParentCenteredLift
import RootShortTimeFourierTranslation

open Filter MeasureTheory Set
open scoped FourierTransform InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- The normalized scalar component of the real centered lift before
    taking the real part and applying the inverse velocity frame. -/
noncomputable def terminalChartSchwartzComponent (scale : ℝˣ) (F : Space ≃L[ℝ] Space)
    (center : Space) (ψ : 𝓢(V, ℂ)) : 𝓢(V, ℂ) :=
  let A : V ≃L[ℝ] V := chart.trans ((scale⁻¹ • F).trans chart.symm)
  (↑((scale : ℝ) * Real.sqrt (scale : ℝ))⁻¹ : ℂ) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A (rootSchwartzTranslation (chart.symm center) ψ)

theorem terminalChartSchwartzComponent_apply (scale : ℝˣ) (F : Space ≃L[ℝ] Space)
    (center : Space) (ψ : 𝓢(V, ℂ)) (y : V) :
    terminalChartSchwartzComponent scale F center ψ y =
      (↑((scale : ℝ) * Real.sqrt (scale : ℝ))⁻¹ : ℂ) *
        ψ (chart.symm (affinePosition (scale : ℝ) center F (chart y))) := by
  simp only [terminalChartSchwartzComponent, SchwartzMap.smul_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    Function.comp_apply, rootSchwartzTranslation_apply, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.smul_apply,
    Units.val_inv_eq_inv_val, smul_eq_mul, affinePosition, map_add]

/-- The physical frequency corresponding to a normalized affine-chart
    frequency. -/
noncomputable def terminalChartPhysicalFrequency (scale : ℝ) (F : Space ≃L[ℝ] Space) (ξ : V) : V :=
  chart.symm (scale • spatialTranspose F.symm.toContinuousLinearMap (chart ξ))

private theorem inner_terminalChartPhysicalFrequency_position {scale : ℝ} (hscale : 0 < scale)
    (F : Space ≃L[ℝ] Space) (center : Space) (ξ y : V) :
    ⟪chart.symm (affinePosition scale center F (chart y)), terminalChartPhysicalFrequency scale F ξ⟫_ℝ =
      ⟪chart.symm center, terminalChartPhysicalFrequency scale F ξ⟫_ℝ + ⟪y, ξ⟫_ℝ := by
  let d := spatialTranspose F.symm.toContinuousLinearMap (chart ξ)
  have hInner (v w : Space) : ⟪chart.symm v, chart.symm w⟫_ℝ = dotVelocity v w := by
    simp only [PiLp.inner_apply, dotVelocity]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hSymm (v w : Space) : dotVelocity v w = dotVelocity w v := by simp only [dotVelocity, mul_comm]
  have hMul (c : ℝ) (v w : Space) : dotVelocity (c • v) w = c * dotVelocity v w := by
    simp only [dotVelocity, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have hAdd (u v w : Space) : dotVelocity (u + v) w = dotVelocity u w + dotVelocity v w := by
    simp only [dotVelocity, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  change ⟪chart.symm (affinePosition scale center F (chart y)), chart.symm (scale • d)⟫_ℝ =
    ⟪chart.symm center, chart.symm (scale • d)⟫_ℝ + ⟪chart.symm (chart y), chart.symm (chart ξ)⟫_ℝ
  rw [hInner, hInner, hInner, affinePosition, hAdd, hMul, hSymm (F (chart y)), hMul,
    ← mul_assoc, inv_mul_cancel₀ hscale.ne', one_mul]
  rw [show dotVelocity d (F (chart y)) = dotVelocity (chart ξ) (chart y) by
    dsimp only [d]; rw [dotVelocity_spatialTranspose, ContinuousLinearEquiv.coe_coe, F.symm_apply_apply]]
  rw [hSymm (chart ξ) (chart y), add_comm]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5400000 in
/-- The exact Fourier profile in the normalized chart uses the inverse
    transpose frequency and the phase of the same physical center. The
    determinant-one spatial change gives the amplitude scale times its
    square root. -/
theorem fourier_terminalChartSchwartzComponent (scale : ℝˣ) (hscale : 0 < (scale : ℝ))
    (F : Space ≃L[ℝ] Space) (hdet : LinearMap.det F.toLinearEquiv.toLinearMap = 1)
    (center : Space) (ψ : 𝓢(V, ℂ)) (ξ : V) :
    let η := terminalChartPhysicalFrequency (scale : ℝ) F ξ
    (𝓕 (terminalChartSchwartzComponent scale F center ψ) : 𝓢(V, ℂ)) ξ =
      (↑((scale : ℝ) * Real.sqrt (scale : ℝ)) : ℂ) * (𝐞 ⟪chart.symm center, η⟫_ℝ : ℂ) *
        (𝓕 ψ : 𝓢(V, ℂ)) η := by
  intro η
  let σ : ℝ := scale
  let c := ⟪chart.symm center, η⟫_ℝ
  let A := σ * Real.sqrt σ
  let Fη (x : Space) := (𝐞 (-⟪chart.symm x, η⟫_ℝ) : ℂ) * ψ (chart.symm x)
  let I := ∫ y : V, (𝐞 (-⟪y, ξ⟫_ℝ) : ℂ) * ψ (chart.symm (affinePosition σ center F (chart y)))
  have hA : 0 < A := by dsimp only [A]; positivity
  have hChart : MeasurePreserving (chart : V → Space) volume volume := PiLp.volume_preserving_ofLp (Fin 3)
  have hFη : Continuous Fη :=
    (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      ((chart.symm.continuous.inner continuous_const).neg))).mul (ψ.continuous.comp chart.symm.continuous)
  have hChange := setIntegral_affinePosition_smul hscale center F hdet hFη MeasurableSet.univ
  simp only [preimage_univ, setIntegral_univ] at hChange
  have hIn : (∫ y : Space, Fη (affinePosition σ center F y)) = (𝐞 (-c) : ℂ) * I := by
    rw [← hChart.integral_comp chart.toHomeomorph.measurableEmbedding (fun y => Fη (affinePosition σ center F y))]
    calc
      _ = ∫ y : V, (𝐞 (-c) : ℂ) * ((𝐞 (-⟪y, ξ⟫_ℝ) : ℂ) * ψ (chart.symm (affinePosition σ center F (chart y)))) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun y => by
          simp only [Function.comp_apply, Fη]
          rw [inner_terminalChartPhysicalFrequency_position hscale F center ξ y, neg_add_rev, add_comm,
            AddChar.map_add_eq_mul, Circle.coe_mul, mul_assoc]
      _ = _ := integral_const_mul _ _
  have hOut : (∫ x : Space, Fη x) = (𝓕 ψ : 𝓢(V, ℂ)) η := by
    rw [← hChart.integral_comp chart.toHomeomorph.measurableEmbedding Fη, SchwartzMap.fourier_coe, Real.fourier_eq]
    simp only [Function.comp_apply, Fη, ContinuousLinearEquiv.symm_apply_apply, Circle.smul_def, smul_eq_mul]
  have hI : (𝐞 (-c) : ℂ) * I = (σ ^ 3 : ℝ) • (𝓕 ψ : 𝓢(V, ℂ)) η := hIn.symm.trans (hChange.trans (congrArg _ hOut))
  have hPhase : (𝐞 c : ℂ) * (𝐞 (-c) : ℂ) = 1 := by
    rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, add_neg_cancel]
    simp
  have hI' : I = (𝐞 c : ℂ) * ((σ ^ 3 : ℝ) • (𝓕 ψ : 𝓢(V, ℂ)) η) := by
    rw [← hI, ← mul_assoc, hPhase, one_mul]
  have hTerm : (𝓕 (terminalChartSchwartzComponent scale F center ψ) : 𝓢(V, ℂ)) ξ = (↑A⁻¹ : ℂ) * I := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    simp only [terminalChartSchwartzComponent_apply, Circle.smul_def, smul_eq_mul]
    calc
      _ = ∫ y : V, (↑A⁻¹ : ℂ) * ((𝐞 (-⟪y, ξ⟫_ℝ) : ℂ) * ψ (chart.symm (affinePosition σ center F (chart y)))) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun y => by ring
      _ = _ := integral_const_mul _ _
  rw [hTerm, hI', Complex.real_smul]
  have hExp : (↑A⁻¹ : ℂ) * (↑(σ ^ 3) : ℂ) = (A : ℂ) := by
    have hSq : A ^ 2 = σ ^ 3 := by dsimp only [A]; rw [mul_pow, Real.sq_sqrt hscale.le]; ring
    rw [← hSq]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hA.ne']
  calc
    _ = ((↑A⁻¹ : ℂ) * (↑(σ ^ 3) : ℂ)) * (𝐞 c : ℂ) * (𝓕 ψ : 𝓢(V, ℂ)) η := by ring
    _ = _ := by rw [hExp]

#print axioms fourier_terminalChartSchwartzComponent

end NavierStokes
