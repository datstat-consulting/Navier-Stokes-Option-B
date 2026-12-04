import AffineFrameDeterminant
import PeriodicLowFrequencyTransport
import Mathlib.Analysis.ODE.PicardLindelof

/-!
# Local chart driven by the periodic low velocity

The center follows the low velocity. The frame follows its derivative
along the center. Picard iteration gives a forward interval with uniform
ellipticity, and the trace constraint gives determinant one.
-/

open ODE Set
open scoped NNReal ContDiff

namespace NavierStokes

private theorem exists_picard_deriv_in_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {r s : ℝ} {t₀ : Icc r s} {x₀ : E} {a L K : ℝ≥0} {f : ℝ → E → E}
    (hf : IsPicardLindelof f t₀ x₀ a 0 L K) :
    ∃ g : ℝ → E, g t₀ = x₀ ∧ (∀ t, g t ∈ Metric.closedBall x₀ a) ∧
      ∀ t ∈ Icc r s, HasDerivWithinAt g (f t (g t)) (Icc r s) t := by
  obtain ⟨α, hα⟩ := FunSpace.exists_isFixedPt_next hf (Metric.mem_closedBall_self (by simp))
  refine ⟨α.compProj, ?_, fun _ => α.compProj_mem_closedBall hf.mul_max_le, fun t ht => ?_⟩
  · rw [FunSpace.compProj_val, ← hα, FunSpace.next_apply₀]
  · apply (hasDerivWithinAt_picard_Icc t₀.2 hf.continuousOn_uncurry
      α.continuous_compProj.continuousOn (fun _ _ => α.compProj_mem_closedBall hf.mul_max_le)
      x₀ ht).congr_of_mem _ ht
    intro t' ht'
    nth_rw 1 [← hα]
    rw [FunSpace.compProj_of_mem ht', FunSpace.next_apply]

local notation "EndSpace" => (Space →L[ℝ] Space)

/-- The one-form momentum in the chart after cancellation of the low
    constant and affine advection. -/
noncomputable def periodicLowFrequencyChartMomentum (ν M origin : ℝ) (scale : ℝˣ)
    (center : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space) (u : Velocity) (p : Pressure) (z : Spacetime) : Space :=
  let clock := physicalTime scale origin
  let B := parabolicFrame (fun _ => scale) F
  let W := affineOneForm clock center B u
  let P := affinePressure clock center B p
  let e := F z.2
  let a : ℝ := scale
  let U := periodicLowFrequencyVelocity M (fun x => u (x, clock z.2))
  let A := fderiv ℝ U (center z.2)
  let x := affineSpacetime clock center B z
  let r := spatialAffineRemainder U (center z.2) (B z.2 z.1)
  let high := u x - U x.1
  ν • affineDiffusion e W z - a⁻¹ ^ 2 • spatialPressureGradient P z -
    spatialFDeriv W z (a⁻¹ • e.symm high) + parabolicAffineLowSource a e A r W z

set_option maxHeartbeats 1600000 in
/-- At a fixed parabolic scale, a common forward duration works for every
    reset in a compact regular prefix and every initial center. The frame
    has determinant one and both frame norms are bounded by two. -/
theorem SolvesOn.exists_periodicLowFrequency_affineChart {T ν resetEnd M : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (hResetEnd : resetEnd < T) (hM : 1 ≤ M) (scale : ℝˣ) :
    ∃ δ > (0 : ℝ), ∀ origin ∈ Icc 0 resetEnd,
      let clock := physicalTime scale origin
      let U (τ : ℝ) := periodicLowFrequencyVelocity M (fun x => u (x, clock τ))
      let σ := (scale : ℝ)⁻¹ ^ 2
      MapsTo clock (Icc 0 δ) (Ico 0 T) ∧
      ∀ x₀ : Space, ∃ (center : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space),
        center 0 = x₀ ∧ F 0 = ContinuousLinearEquiv.refl ℝ Space ∧
        ∀ τ ∈ Icc 0 δ,
          HasDerivWithinAt center (σ • U τ (center τ)) (Icc 0 δ) τ ∧
          HasDerivWithinAt (fun q => (F q).toContinuousLinearMap)
            (σ • (fderiv ℝ (U τ) (center τ)).comp (F τ).toContinuousLinearMap) (Icc 0 δ) τ ∧
          (spatialFrameMatrix (F τ).toContinuousLinearMap).det = 1 ∧
          ‖(F τ).toContinuousLinearMap‖ ≤ 2 ∧ ‖(F τ).symm.toContinuousLinearMap‖ ≤ 2 ∧
          ∀ y : Space, HasDerivWithinAt
            (fun q => affineOneForm clock center (parabolicFrame (fun _ => scale) F) u (y, q))
            (periodicLowFrequencyChartMomentum ν M origin scale center F u p (y, τ)) (Icc 0 δ) τ := by
  obtain ⟨B, hB, hU⟩ := hu.exists_periodicLowFrequencyVelocity_lipschitz_bounds hν hM
  let s := (resetEnd + T) / 2
  have hs₁ : resetEnd < s := by dsimp [s]; linarith
  have hs₂ : s < T := by dsimp [s]; linarith
  let σ := (scale : ℝ)⁻¹ ^ 2
  have hσ : 0 < σ := sq_pos_of_ne_zero (inv_ne_zero scale.ne_zero)
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  let L : ℝ≥0 := ⟨2 * σ * B, by positivity⟩
  let K : ℝ≥0 := ⟨3 * σ * B, by positivity⟩
  let a : ℝ≥0 := 1 / 2
  let δ := min ((s - resetEnd) / σ) ((a : ℝ) / (L : ℝ))
  have hL : 0 < (L : ℝ) := by dsimp [L]; positivity
  have hδ : 0 < δ := lt_min (div_pos (sub_pos.mpr hs₁) hσ) (div_pos (by norm_num [a]) hL)
  refine ⟨δ, hδ, ?_⟩
  intro origin hOrigin clock U
  dsimp only
  have hclock : MapsTo clock (Icc 0 δ) (Icc 0 s) := by
    intro τ hτ
    change 0 ≤ σ * τ + origin ∧ σ * τ + origin ≤ s
    refine ⟨add_nonneg (mul_nonneg hσ.le hτ.1) hOrigin.1, ?_⟩
    have hτ' := (le_div_iff₀ hσ).mp (hτ.2.trans (min_le_left _ _))
    nlinarith only [hτ', hOrigin.2]
  have ht (τ : ℝ) (hτ : τ ∈ Icc 0 δ) : clock τ ∈ Ico 0 T :=
    ⟨(hclock hτ).1, (hclock hτ).2.trans_lt hs₂⟩
  refine ⟨fun _ hτ => ht _ hτ, ?_⟩
  intro x₀
  let X₀ : Space × EndSpace := (x₀, 1)
  let t₀ : Icc 0 δ := ⟨0, le_rfl, hδ.le⟩
  let A (τ : ℝ) (x : Space) := fderiv ℝ (U τ) x
  let f (τ : ℝ) (X : Space × EndSpace) := (σ • U τ X.1, σ • (A τ X.1).comp X.2)
  have hFrame (X : Space × EndSpace) (hX : X ∈ Metric.closedBall X₀ a) : ‖X.2‖ ≤ 2 := by
    have hnorm := Metric.mem_closedBall.mp hX
    rw [dist_eq_norm, Prod.norm_def] at hnorm
    have hhalf : ‖X.2 - (1 : EndSpace)‖ ≤ (1 / 2 : ℝ) := (le_max_right _ _).trans hnorm
    calc
      ‖X.2‖ ≤ ‖X.2 - (1 : EndSpace)‖ + ‖(1 : EndSpace)‖ := norm_le_norm_sub_add _ _
      _ ≤ 1 / 2 + 1 := add_le_add hhalf (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Space))
      _ ≤ _ := by norm_num
  have hPicard : IsPicardLindelof f t₀ X₀ a 0 L K := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro τ hτ
      apply LipschitzOnWith.of_dist_le_mul
      intro X hX Y _
      have h₁ : ‖X.1 - Y.1‖ ≤ ‖X - Y‖ := le_max_left _ _
      have h₂ : ‖X.2 - Y.2‖ ≤ ‖X - Y‖ := le_max_right _ _
      have hUsub := (hU (clock τ) (ht τ hτ) Y.1 X.1).2.2.1
      have hAsub := (hU (clock τ) (ht τ hτ) Y.1 X.1).2.2.2
      have hAnorm := (hU (clock τ) (ht τ hτ) Y.1 X.1).2.1
      rw [dist_eq_norm, dist_eq_norm, Prod.norm_def]
      refine max_le ?_ ?_
      · change ‖σ • U τ X.1 - σ • U τ Y.1‖ ≤ (K : ℝ) * ‖X - Y‖
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg hσ.le]
        have hh := mul_le_mul_of_nonneg_left (hUsub.trans (mul_le_mul_of_nonneg_left h₁ hB₀.le)) hσ.le
        calc
          _ ≤ σ * (B * ‖X - Y‖) := hh
          _ ≤ (K : ℝ) * ‖X - Y‖ := by dsimp [K]; nlinarith [mul_nonneg (mul_nonneg hσ.le hB₀.le) (norm_nonneg (X - Y))]
      · change ‖σ • (A τ X.1).comp X.2 - σ • (A τ Y.1).comp Y.2‖ ≤ (K : ℝ) * ‖X - Y‖
        rw [← smul_sub σ ((A τ X.1).comp X.2) ((A τ Y.1).comp Y.2), norm_smul, Real.norm_of_nonneg hσ.le]
        have hsplit : (A τ X.1).comp X.2 - (A τ Y.1).comp Y.2 =
            (A τ X.1 - A τ Y.1).comp X.2 + (A τ Y.1).comp (X.2 - Y.2) := by
          ext v i
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
            map_sub, Pi.sub_apply, Pi.add_apply]
          ring
        rw [hsplit]
        have hfirst : ‖(A τ X.1 - A τ Y.1).comp X.2‖ ≤ (B * ‖X - Y‖) * 2 :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
            (hAsub.trans (mul_le_mul_of_nonneg_left h₁ hB₀.le)) (hFrame X hX) (norm_nonneg _) (by positivity))
        have hsecond : ‖(A τ Y.1).comp (X.2 - Y.2)‖ ≤ B * ‖X - Y‖ :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hAnorm h₂ (norm_nonneg _) hB₀.le)
        calc
          _ ≤ σ * ((B * ‖X - Y‖) * 2 + B * ‖X - Y‖) :=
            mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hfirst hsecond)) hσ.le
          _ = _ := by dsimp [K]; ring
    · intro X _
      have hC := hu.continuousOn_periodicLowFrequencyVelocity_and_fderiv (M := M) hs₂ X.1
      have hclockC : ContinuousOn clock (Icc 0 δ) := fun τ _ =>
        (physicalTime_hasDerivAt scale origin τ).continuousAt.continuousWithinAt
      have hU' := hC.1.comp hclockC hclock
      have hA' := hC.2.comp hclockC hclock
      have hComp : Continuous (fun D : EndSpace => D.comp X.2) :=
        (ContinuousLinearMap.compL ℝ Space Space Space).flip X.2 |>.continuous
      exact (hU'.const_smul σ).prodMk ((hComp.comp_continuousOn hA').const_smul σ)
    · intro τ hτ X hX
      have hb := hU (clock τ) (ht τ hτ) X.1 X.1
      rw [Prod.norm_def]
      refine max_le ?_ ?_
      · change ‖σ • U τ X.1‖ ≤ (L : ℝ)
        rw [norm_smul, Real.norm_of_nonneg hσ.le]
        calc
          _ ≤ σ * B := mul_le_mul_of_nonneg_left hb.1 hσ.le
          _ ≤ _ := by dsimp [L]; nlinarith [mul_nonneg hσ.le hB₀.le]
      · change ‖σ • (A τ X.1).comp X.2‖ ≤ (L : ℝ)
        rw [norm_smul, Real.norm_of_nonneg hσ.le]
        calc
          _ ≤ σ * (B * 2) := mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul hb.2.1 (hFrame X hX) (norm_nonneg _) hB₀.le)) hσ.le
          _ = _ := by dsimp [L]; ring
    · change (L : ℝ) * max (δ - 0) (0 - 0) ≤ (a : ℝ) - 0
      rw [sub_zero, sub_self, max_eq_left hδ.le, sub_zero, mul_comm]
      exact (le_div_iff₀ hL).mp (min_le_right _ _)
  obtain ⟨X, hX₀, hXmem, hXeq⟩ := exists_picard_deriv_in_ball hPicard
  let center (τ : ℝ) := (X τ).1
  let G (τ : ℝ) := (X τ).2
  have hcenter₀ : center 0 = x₀ := congrArg Prod.fst hX₀
  have hG₀ : G 0 = 1 := congrArg Prod.snd hX₀
  have hcenter (τ : ℝ) (hτ : τ ∈ Icc 0 δ) : HasDerivWithinAt center (σ • U τ (center τ)) (Icc 0 δ) τ :=
    (hXeq τ hτ).fst
  have hG (τ : ℝ) (hτ : τ ∈ Icc 0 δ) :
      HasDerivWithinAt G (σ • (A τ (center τ)).comp (G τ)) (Icc 0 δ) τ := (hXeq τ hτ).snd
  have hGnorm (τ : ℝ) : ‖G τ - 1‖ ≤ (1 / 2 : ℝ) := by
    have hg := Metric.mem_closedBall.mp (hXmem τ)
    rw [dist_eq_norm, Prod.norm_def] at hg
    exact (le_max_right _ _).trans hg
  have hunit (τ : ℝ) : IsUnit (G τ) := by
    have h₁ : ‖(1 : EndSpace) - G τ‖ < 1 := by rw [norm_sub_rev]; exact (hGnorm τ).trans_lt (by norm_num)
    have h₂ := isUnit_one_sub_of_norm_lt_one h₁
    rwa [sub_sub_cancel] at h₂
  let F (τ : ℝ) := ContinuousLinearEquiv.unitsEquiv ℝ Space (hunit τ).unit
  have hF (τ : ℝ) : (F τ).toContinuousLinearMap = G τ := by
    ext v i
    exact congrFun (congrArg (fun g : EndSpace => g v) (hunit τ).unit_spec) i
  have hF₀ : F 0 = ContinuousLinearEquiv.refl ℝ Space := by
    apply ContinuousLinearEquiv.ext
    funext v
    exact congrArg (fun g : EndSpace => g v) ((hF 0).trans hG₀)
  have htr (τ : ℝ) (hτ : τ ∈ Icc 0 δ) : (spatialFrameMatrix (A τ (center τ))).trace = 0 := by
    have hUcont : ContDiff ℝ 1 (U τ) := contDiff_pi.mpr fun i => Complex.reCLM.contDiff.comp
      ((smooth_scalarPolynomial (annularCutoffModes M) (fun k => velocityFourierCoeff (fun y => u (y, clock τ)) k i)).of_le (by simp))
    exact (trace_spatialFrameMatrix_fderiv (hUcont.differentiable one_ne_zero) _).trans
      (hu.periodicLowFrequencyVelocity_divergence_zero (ht τ hτ) _)
  have hdet := spatialFrameMatrix_det_eq_one_of_trace_zero hG₀ hG htr
  have hF' (τ : ℝ) (hτ : τ ∈ Icc 0 δ) : HasDerivWithinAt (fun q => (F q).toContinuousLinearMap)
      (σ • (A τ (center τ)).comp (F τ).toContinuousLinearMap) (Icc 0 δ) τ := by
    simpa only [hF] using hG τ hτ
  refine ⟨center, F, hcenter₀, hF₀, fun τ hτ => ⟨hcenter τ hτ, hF' τ hτ, ?_, ?_, ?_, ?_⟩⟩
  · rw [hF]; exact hdet τ hτ
  · rw [hF]; exact hFrame (X τ) (hXmem τ)
  · apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro y
    let v := (F τ).symm y
    have hv : (F τ) v = y := (F τ).apply_symm_apply y
    have he : v - y = ((1 : EndSpace) - G τ) v := by
      change _ = v - G τ v
      rw [← hF τ]
      exact congrArg (fun x : Space => v - x) hv.symm
    have h₁ : ‖v - y‖ ≤ (1 / 2 : ℝ) * ‖v‖ := by
      rw [he]
      refine (((1 : EndSpace) - G τ).le_opNorm v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [norm_sub_rev]
      exact hGnorm τ
    have h₂ := norm_le_norm_sub_add v y
    change ‖v‖ ≤ 2 * ‖y‖
    linarith
  · intro y
    exact hu.parabolicOneForm_fixedScale_lowFrequency_transport scale F center hτ
      (fun q hq => ht q hq) (hcenter τ hτ) (hF' τ hτ) y

end NavierStokes
