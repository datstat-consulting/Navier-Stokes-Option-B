import RootChannelGradientMoment

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Field" => 𝓢(V, ℂ)
local notation "∂ₛ" => LineDeriv.lineDerivOp

private noncomputable def momentPairing : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℝ ℂ).comp Complex.conjCLE.toContinuousLinearMap

private theorem inner_toLp_eq_momentPairing (f g : Field) :
    ⟪f.toLp 2 vol, g.toLp 2 vol⟫_ℂ = ∫ x, momentPairing (f x) (g x) ∂vol := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [f.coeFn_toLp 2 vol, g.coeFn_toLp 2 vol] with x hf hg
  change ⟪(f.toLp 2 vol) x, (g.toLp 2 vol) x⟫_ℂ = _
  rw [hf, hg, RCLike.inner_apply']
  rfl

private noncomputable def momentWeight (d : V) : Field →L[ℝ] Field :=
  SchwartzMap.smulLeftCLM ℂ (fun x : V => ⟪d, x⟫_ℝ)

private theorem momentWeight_apply (d : V) (f : Field) (x : V) : momentWeight d f x = ⟪d, x⟫_ℝ • f x := by
  have h : Function.HasTemperateGrowth (fun y : V => ⟪d, y⟫_ℝ) := (innerSL ℝ d).hasTemperateGrowth
  exact SchwartzMap.smulLeftCLM_apply_apply h f x

private theorem lineDeriv_momentWeight (b d : V) (f : Field) :
    ∂ₛ b (momentWeight d f) = rootChannelSpatialGradientMoment b d f + (⟪d, b⟫_ℝ : ℂ) • f := by
  apply SchwartzMap.ext
  intro x
  let L : V →L[ℝ] ℝ := innerSL ℝ d
  have hF : (momentWeight d f : V → ℂ) = fun y => L y • f y := funext (momentWeight_apply d f)
  have hDeriv : HasFDerivAt (momentWeight d f : V → ℂ)
      (L x • fderiv ℝ (f : V → ℂ) x + L.smulRight (f x)) x := by
    rw [hF]
    exact (L.hasFDerivAt (x := x)).smul (f.hasFDerivAt x)
  change fderiv ℝ (momentWeight d f : V → ℂ) x b =
    momentWeight d (∂ₛ b f) x + (⟪d, b⟫_ℝ : ℂ) • f x
  rw [hDeriv.fderiv, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
    momentWeight_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  congr 1

/-- The formal adjoint of `(d·x)∂b` on Schwartz inputs includes the
constant divergence `d·b`. -/
theorem inner_rootChannelSpatialGradientMoment_adjoint (b d : V) (f g : Field) :
    ⟪f.toLp 2 vol, (rootChannelSpatialGradientMoment b d g).toLp 2 vol⟫_ℂ =
      ⟪(-rootChannelSpatialGradientMoment b d f - (⟪d, b⟫_ℝ : ℂ) • f).toLp 2 vol, g.toLp 2 vol⟫_ℂ := by
  calc
    _ = ∫ x, momentPairing (momentWeight d f x) (∂ₛ b g x) ∂vol := by
      rw [inner_toLp_eq_momentPairing]
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      change momentPairing (f x) (momentWeight d (∂ₛ b g) x) =
        momentPairing (momentWeight d f x) (∂ₛ b g x)
      rw [momentWeight_apply, momentWeight_apply, map_smul, map_smul, ContinuousLinearMap.smul_apply]
      rfl
    _ = -∫ x, momentPairing (∂ₛ b (momentWeight d f) x) (g x) ∂vol :=
      SchwartzMap.integral_bilinear_lineDerivOp_right_eq_neg_left (momentWeight d f) g momentPairing b
    _ = ⟪(-∂ₛ b (momentWeight d f)).toLp 2 vol, g.toLp 2 vol⟫_ℂ := by
      rw [inner_toLp_eq_momentPairing, ← integral_neg]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by simp [SchwartzMap.neg_apply]
    _ = _ := by rw [lineDeriv_momentWeight]; congr 2; abel

end NavierStokes
