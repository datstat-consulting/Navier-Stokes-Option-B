import PeriodicAnnularPointPayment
import PeriodicAnnularSupDerivative
import AffineCutoffDerivativeBound

open Filter MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ
noncomputable local instance : NormedSpace ℝ C³ := NormedSpace.complexToReal

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4700000 in
/-- A fixed cutoff of the affine-normalized physical section has a
    uniform square-integrable gradient. The required energy cap is on
    its original finite Fourier section, before the spatial cutoff. -/
theorem exists_periodicTerminalAnnular_cutoff_energy_gradient_le
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {C : ℝ} (hC : 0 ≤ C) :
    ∃ B > (0 : ℝ), ∀ {w : Space → Space}, SmoothPeriodicSolenoidal w →
      ∀ S : Finset WaveVector, (0 : WaveVector) ∉ S → (∀ k, -k ∈ S ↔ k ∈ S) →
      ∀ {a A : ℝ}, 1 ≤ a → 0 ≤ A → (∀ k ∈ S, frequencyMagnitude k ≤ 4 * a) →
      a * ∑ k ∈ S, velocityModeEnergy w k ≤ A ^ 2 → ∀ center : Space,
      ∀ F : Space ≃L[ℝ] Space, ‖F.toContinuousLinearMap‖ ≤ C →
      ‖spatialTranspose F.toContinuousLinearMap‖ ≤ C →
      let v := periodicTerminalAnnularVelocity S w
      let Vχ (y : V) := complexAffineVelocity (χ y • (a⁻¹ •
        spatialTranspose F.toContinuousLinearMap (v (affinePosition a center F (chart y)))))
      ContDiff ℝ ∞ Vχ ∧ HasCompactSupport Vχ ∧
      (∫ y : V, ‖Vχ y‖ ^ 2 + ‖fderiv ℝ Vχ y‖ ^ 2) ≤ B * A ^ 2 := by
  obtain ⟨D, hD, hBernstein⟩ := exists_periodicTerminalAnnularVelocity_supDerivative_bound
  let C₀ := ‖complexAffineVelocityCLM‖ * C * 100
  let C₁ := C₀ * D * (C * ‖chart.toContinuousLinearMap‖)
  let g (y : V) := (C₀ ^ 2 + 2 * C₁ ^ 2) * ‖χ y‖ ^ 2 + 2 * C₀ ^ 2 * ‖fderiv ℝ χ y‖ ^ 2
  have hg : Integrable g := by
    refine ((hχ.continuous.norm.pow 2).integrable_of_hasCompactSupport ?_ |>.const_mul _).add
      (((hχ.continuous_fderiv (by simp)).norm.pow 2).integrable_of_hasCompactSupport ?_ |>.const_mul _)
    · simpa only [pow_two] using (hχc.norm.mul_right :
        HasCompactSupport (fun y : V => ‖χ y‖ * ‖χ y‖))
    · simpa only [pow_two] using ((hχc.fderiv ℝ).norm.mul_right :
        HasCompactSupport (fun y : V => ‖fderiv ℝ χ y‖ * ‖fderiv ℝ χ y‖))
  let B := 1 + ∫ y : V, g y
  have hg₀ (y : V) : 0 ≤ g y := by dsimp only [g]; positivity
  have hB : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one (integral_nonneg hg₀)
  refine ⟨B, hB, ?_⟩
  intro w hw S hZero hSym a A ha hA hModes hEnergy center F hF hFT v Vχ
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  let P : V →L[ℝ] Space := a⁻¹ • (F.toContinuousLinearMap.comp chart.toContinuousLinearMap)
  let Q : Space →L[ℝ] C³ :=
    a⁻¹ • (complexAffineVelocityCLM.comp (spatialTranspose F.toContinuousLinearMap))
  let x (y : V) := affinePosition a center F (chart y)
  let f (y : V) := Q (v (x y))
  have hxp (y : V) : x y = center + P y := by
    change a⁻¹ • F (chart y) + center = center + a⁻¹ • F (chart y)
    exact add_comm _ _
  have hxEq : x = fun y => center + P y := funext hxp
  have hxSmooth : ContDiff ℝ ∞ x := by
    rw [hxEq]
    exact contDiff_const.add P.contDiff
  have hvSmooth : ContDiff ℝ ∞ v := smooth_periodicTerminalAnnularVelocity S w
  have hfSmooth : ContDiff ℝ ∞ f := Q.contDiff.comp (hvSmooth.comp hxSmooth)
  have hχf : Vχ = fun y => χ y • f y := by
    funext y
    change complexAffineVelocityCLM (χ y • (a⁻¹ • spatialTranspose F.toContinuousLinearMap (v (x y)))) =
      χ y • (a⁻¹ • complexAffineVelocityCLM (spatialTranspose F.toContinuousLinearMap (v (x y))))
    rw [map_smul, map_smul]
  have hV : ContDiff ℝ ∞ Vχ := by rw [hχf]; exact hχ.smul hfSmooth
  have hc : HasCompactSupport Vχ := by rw [hχf]; exact hχc.smul_right
  refine ⟨hV, hc, ?_⟩
  have hP : ‖P‖ ≤ a⁻¹ * (C * ‖chart.toContinuousLinearMap‖) := by
    dsimp only [P]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha₀.le)]
    exact mul_le_mul_of_nonneg_left ((F.toContinuousLinearMap.opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_right hF (norm_nonneg _))) (inv_nonneg.mpr ha₀.le)
  have hQ : ‖Q‖ ≤ a⁻¹ * (‖complexAffineVelocityCLM‖ * C) := by
    dsimp only [Q]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha₀.le)]
    exact mul_le_mul_of_nonneg_left ((complexAffineVelocityCLM.opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_left hFT (norm_nonneg _))) (inv_nonneg.mpr ha₀.le)
  have hSup (y : Space) : ‖v y‖ ≤ (100 * A) * a :=
    norm_periodicTerminalAnnularVelocity_le_of_normalizedEnergy ha hA w S hZero hModes hEnergy y
  have hDv (y : Space) : ‖fderiv ℝ v y‖ ≤ D * a * ((100 * A) * a) :=
    hBernstein hw S hSym ha₀ (by positivity) hModes hSup y
  have hF (y : V) : ‖f y‖ ≤ C₀ * A := by
    calc
      _ ≤ ‖Q‖ * ‖v (x y)‖ := Q.le_opNorm _
      _ ≤ (a⁻¹ * (‖complexAffineVelocityCLM‖ * C)) * ((100 * A) * a) :=
        mul_le_mul hQ (hSup _) (norm_nonneg _) (by positivity)
      _ = _ := by dsimp only [C₀]; field_simp [ha₀.ne']
  have hDf (y : V) : ‖fderiv ℝ f y‖ ≤ C₁ * A := by
    have hx : HasFDerivAt x P y := by rw [hxEq]; exact P.hasFDerivAt.const_add center
    have hVd := (hvSmooth.differentiable (by simp) (x y)).hasFDerivAt.comp y hx
    have hFd := Q.hasFDerivAt.comp y hVd
    change ‖fderiv ℝ (Q ∘ v ∘ x) y‖ ≤ _
    rw [hFd.fderiv]
    calc
      _ ≤ ‖Q‖ * ‖(fderiv ℝ v (x y)).comp P‖ := Q.opNorm_comp_le _
      _ ≤ ‖Q‖ * (‖fderiv ℝ v (x y)‖ * ‖P‖) :=
        mul_le_mul_of_nonneg_left ((fderiv ℝ v (x y)).opNorm_comp_le P) (norm_nonneg _)
      _ ≤ (a⁻¹ * (‖complexAffineVelocityCLM‖ * C)) *
          ((D * a * ((100 * A) * a)) * (a⁻¹ * (C * ‖chart.toContinuousLinearMap‖))) :=
        mul_le_mul hQ (mul_le_mul (hDv _) hP (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
      _ = _ := by dsimp only [C₀, C₁]; field_simp [ha₀.ne']
  have hf₀ (y : V) : ‖Vχ y‖ ≤ ‖χ y‖ * (C₀ * A) := by
    rw [hχf]
    exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (hF y) (norm_nonneg _))
  have hDf₀ (y : V) : ‖fderiv ℝ Vχ y‖ ≤ ‖χ y‖ * (C₁ * A) + ‖fderiv ℝ χ y‖ * (C₀ * A) := by
    rw [hχf]
    exact (norm_fderiv_real_smul_le (hχ.differentiable (by simp) y) (hfSmooth.differentiable (by simp) y)).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hDf y) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (hF y) (norm_nonneg _)))
  have hPoint (y : V) : ‖Vχ y‖ ^ 2 + ‖fderiv ℝ Vχ y‖ ^ 2 ≤ g y * A ^ 2 := by
    refine (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hf₀ y) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (hDf₀ y) 2)).trans ?_
    dsimp only [g]
    nlinarith only [sq_nonneg (‖χ y‖ * (C₁ * A) - ‖fderiv ℝ χ y‖ * (C₀ * A))]
  have hi : Integrable (fun y => ‖Vχ y‖ ^ 2 + ‖fderiv ℝ Vχ y‖ ^ 2) := by
    apply (hg.mul_const (A ^ 2)).mono'
      (((hV.continuous.norm.pow 2).add ((hV.continuous_fderiv (by simp)).norm.pow 2)).aestronglyMeasurable)
    exact Eventually.of_forall fun y => by
      change ‖‖Vχ y‖ ^ 2 + ‖fderiv ℝ Vχ y‖ ^ 2‖ ≤ g y * A ^ 2
      rw [Real.norm_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact hPoint y
  calc
    _ ≤ ∫ y : V, g y * A ^ 2 := integral_mono hi (hg.mul_const _) hPoint
    _ = (∫ y : V, g y) * A ^ 2 := integral_mul_const _ _
    _ ≤ B * A ^ 2 := mul_le_mul_of_nonneg_right (by dsimp only [B]; linarith) (sq_nonneg _)

#print axioms exists_periodicTerminalAnnular_cutoff_energy_gradient_le

end NavierStokes
