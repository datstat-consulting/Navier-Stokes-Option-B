import AffineDriftCommutator

/-!
# Diffusion at the spatial cutoff shell

The cutoff commutator is represented by a divergence of a first
cutoff derivative times the velocity, and a second cutoff derivative
times the velocity. Its negative Sobolev bound therefore uses the
velocity on the shell.
-/

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
local notation "vol" => (volume : Measure V)
local notation "∂ₛ" => LineDeriv.lineDerivOp

private theorem velocityScalarTower : IsScalarTower ℝ ℂ C³ :=
  IsScalarTower.restrictScalars ℝ ℂ C³

private noncomputable abbrev shellFlux := @besselDirectionalFlux C³ _ _ _ velocityScalarTower
private noncomputable abbrev snapshot := @negativeBesselSnapshotCLM C³ _ _ _ velocityScalarTower

private noncomputable abbrev shellDirection (A : V ≃L[ℝ] V) (i : Fin 3) : V :=
  A.symm (EuclideanSpace.basisFun (Fin 3) ℝ i)

/-- Multiplication by a coefficient supported in `S` only uses the velocity restricted to `S`. -/
theorem norm_schwartzRealL2Multiplier_le_of_zero_off (a : 𝓢(V, ℝ)) {S : Set V} (hS : MeasurableSet S)
    (ha : ∀ x ∉ S, a x = 0) {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ x, |a x| ≤ M) (u : Packet) :
    ‖schwartzRealL2Multiplier a u‖ ≤ M * ‖cutoffL2 hS u‖ := by
  let v := cutoffL2 hS u
  have h : ‖schwartzRealL2Multiplier a u‖ ≤ ‖(M : ℂ) • v‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [coeFn_schwartzRealL2Multiplier a u, ae_cutoffL2_eq hS u, Lp.coeFn_smul (M : ℂ) v]
      with x h₁ h₂ h₃
    rw [h₁, h₃, Pi.smul_apply, show v x = S.indicator u x from h₂]
    have hreal (r : ℝ) (w : C³) : r • w = (r : ℂ) • w := by
      apply PiLp.ext
      intro j
      change r • w j = (r : ℂ) * w j
      exact Complex.real_smul
    rw [hreal (a x) (u x),
      norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg hM]
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      exact mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg (u x))
    · simp only [ha x hx, abs_zero, zero_mul, norm_zero, indicator_of_notMem hx, mul_zero, le_rfl]
  rwa [norm_smul, Complex.norm_real, Real.norm_of_nonneg hM] at h

/-- The negative Sobolev coordinate of the cutoff diffusion commutator. -/
noncomputable def affineShellDiffusionResidual (σ : ℝ) (hσ : 1 ≤ σ)
    (A : V ≃L[ℝ] V) (ν : ℝ) (χ : 𝓢(V, ℝ)) (u : Packet) : Packet :=
  ν • ∑ i : Fin 3,
    let d := shellDirection A i
    (-2 : ℝ) •
      shellFlux σ hσ d (schwartzRealL2Multiplier (∂ₛ d χ) u) +
      snapshot σ (zero_le_one.trans hσ) (schwartzRealL2Multiplier (∂ₛ d (∂ₛ d χ)) u)

private theorem schwartzDirectionalShell_eq (χ : 𝓢(V, ℝ)) (f : 𝓢(V, C³)) (d : V) :
    -∂ₛ d (∂ₛ d (schwartzCoefficientMul χ f)) - schwartzCoefficientMul χ (-∂ₛ d (∂ₛ d f)) =
      (-2 : ℝ) • ∂ₛ d (schwartzCoefficientMul (∂ₛ d χ) f) +
        schwartzCoefficientMul (∂ₛ d (∂ₛ d χ)) f := by
  simp only [lineDerivOp_schwartzCoefficientMul, LineDeriv.lineDerivOp_add, map_neg,
    neg_smul, two_smul]
  abel

private theorem schwartzAffineShell_eq (A : V ≃L[ℝ] V) (ν : ℝ) (χ : 𝓢(V, ℝ)) (f : 𝓢(V, C³)) :
    (-ν) • affineSchwartzDiffusion A (schwartzCoefficientMul χ f) -
      schwartzCoefficientMul χ ((-ν) • affineSchwartzDiffusion A f) =
        ν • ∑ i : Fin 3, ((-2 : ℝ) • ∂ₛ (shellDirection A i)
          (schwartzCoefficientMul (∂ₛ (shellDirection A i) χ) f) +
            schwartzCoefficientMul (∂ₛ (shellDirection A i) (∂ₛ (shellDirection A i) χ)) f) := by
  simp only [affineSchwartzDiffusion, Finset.smul_sum, map_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let d := shellDirection A i
  have h := congrArg (fun g : 𝓢(V, C³) => ν • g) (schwartzDirectionalShell_eq χ f d)
  simpa only [map_neg, map_smul, neg_smul, smul_neg, smul_sub] using h

set_option maxHeartbeats 1000000 in
/-- On Schwartz velocities the shell coordinate represents the actual
    commutator `[-ν Δ_g, χ]`. -/
theorem affineShellDiffusionResidual_schwartz {σ : ℝ} (hσ : 1 ≤ σ)
    (A : V ≃L[ℝ] V) (ν : ℝ) (χ : 𝓢(V, ℝ)) (f : 𝓢(V, C³)) :
    affineShellDiffusionResidual σ hσ A ν χ (f.toLp 2 vol) =
      negativeBesselSnapshot σ (zero_le_one.trans hσ)
        (((-ν) • affineSchwartzDiffusion A (schwartzCoefficientMul χ f) -
          schwartzCoefficientMul χ ((-ν) • affineSchwartzDiffusion A f)).toLp 2 vol) := by
  let hs := zero_le_one.trans hσ
  let T := SchwartzMap.toLpCLM ℝ C³ 2 vol
  let N := snapshot σ hs
  let E := N.comp T
  have hE (g : 𝓢(V, C³)) : negativeBesselSnapshot σ hs (g.toLp 2 vol) = E g := rfl
  have hterm (d : V) :
      (-2 : ℝ) • shellFlux σ hσ d (schwartzRealL2Multiplier (∂ₛ d χ) (f.toLp 2 vol)) +
        N (schwartzRealL2Multiplier (∂ₛ d (∂ₛ d χ)) (f.toLp 2 vol)) =
      E ((-2 : ℝ) • ∂ₛ d (schwartzCoefficientMul (∂ₛ d χ) f) +
        schwartzCoefficientMul (∂ₛ d (∂ₛ d χ)) f) := by
    rw [E.map_add, E.map_smul, schwartzRealL2Multiplier_schwartz, schwartzRealL2Multiplier_schwartz,
      @besselDirectionalFlux_schwartz C³ _ _ _ velocityScalarTower σ hσ, hE]
    rfl
  rw [hE, schwartzAffineShell_eq, E.map_smul, map_sum]
  unfold affineShellDiffusionResidual
  apply congrArg (fun u : Packet => ν • u)
  exact Finset.sum_congr rfl fun i _ => hterm (shellDirection A i)

/-- Scale a real Schwartz cutoff by the spatial radius `R`. -/
noncomputable def dilatedRealSpatialCutoff (χ : 𝓢(V, ℝ)) (R : ℝ) (hR : R ≠ 0) : 𝓢(V, ℝ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    ((Units.mk0 R hR)⁻¹ • ContinuousLinearEquiv.refl ℝ V) χ

/-- The spatial shell between radii `R` and `2 * R`, including both boundaries. -/
def affineCutoffShell (R : ℝ) : Set V := Metric.closedBall 0 (2 * R) \ Metric.ball 0 R

theorem isCompact_affineCutoffShell (R : ℝ) : IsCompact (affineCutoffShell R) :=
  (isCompact_closedBall (0 : V) (2 * R)).diff Metric.isOpen_ball

theorem measurableSet_affineCutoffShell (R : ℝ) : MeasurableSet (affineCutoffShell R) :=
  (isCompact_affineCutoffShell R).measurableSet

theorem dilatedRealSpatialCutoff_apply (χ : 𝓢(V, ℝ)) (R : ℝ) (hR : R ≠ 0) (x : V) :
    dilatedRealSpatialCutoff χ R hR x = χ (R⁻¹ • x) := by
  simp only [dilatedRealSpatialCutoff, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    Function.comp_apply, ContinuousLinearEquiv.smul_apply, ContinuousLinearEquiv.refl_apply]
  rfl

private theorem lineDeriv_dilatedRealSpatialCutoff (χ : 𝓢(V, ℝ)) (R : ℝ) (hR : R ≠ 0) (d : V) :
    ∂ₛ d (dilatedRealSpatialCutoff χ R hR) = R⁻¹ • dilatedRealSpatialCutoff (∂ₛ d χ) R hR := by
  unfold dilatedRealSpatialCutoff
  rw [SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv]
  have hd : ((Units.mk0 R hR)⁻¹ • ContinuousLinearEquiv.refl ℝ V) d = R⁻¹ • d := by
    simp only [ContinuousLinearEquiv.smul_apply, ContinuousLinearEquiv.refl_apply]
    rfl
  rw [hd, LineDeriv.lineDerivOp_left_smul, map_smul]

private theorem secondLineDeriv_dilatedRealSpatialCutoff (χ : 𝓢(V, ℝ)) (R : ℝ) (hR : R ≠ 0) (d : V) :
    ∂ₛ d (∂ₛ d (dilatedRealSpatialCutoff χ R hR)) =
      R⁻¹ ^ 2 • dilatedRealSpatialCutoff (∂ₛ d (∂ₛ d χ)) R hR := by
  rw [lineDeriv_dilatedRealSpatialCutoff, LineDeriv.lineDerivOp_smul,
    lineDeriv_dilatedRealSpatialCutoff, smul_smul, pow_two]

private theorem lineDeriv_zero_of_eqOn_open (f : 𝓢(V, ℝ)) (d : V) {O : Set V}
    (hO : IsOpen O) {c : ℝ} (hf : EqOn f (fun _ => c) O) :
    EqOn (⇑(∂ₛ d f : 𝓢(V, ℝ))) (fun _ => 0) O := by
  intro x hx
  have hnear : ∀ᶠ z in 𝓝 x, z ∈ O := hO.mem_nhds hx
  have heq : (f : V → ℝ) =ᶠ[𝓝 x] fun _ => c := hnear.mono fun _ hz => hf hz
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, heq.fderiv_eq (𝕜 := ℝ),
    (hasFDerivAt_const (x := x) (c := c)).fderiv, ContinuousLinearMap.zero_apply]

private theorem norm_lineDeriv_le_seminorm (χ : 𝓢(V, ℝ)) (d x : V) :
    |(∂ₛ d χ) x| ≤ SchwartzMap.seminorm ℝ 0 1 χ * ‖d‖ := by
  have h : ‖fderiv ℝ χ x‖ ≤ SchwartzMap.seminorm ℝ 0 1 χ := by
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_one] using SchwartzMap.le_seminorm ℝ 0 1 χ x
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, ← Real.norm_eq_abs]
  exact (fderiv ℝ χ x).le_of_opNorm_le h d

theorem abs_dilatedRealSpatialCutoff_lineDeriv_le (χ : 𝓢(V, ℝ)) {R : ℝ} (hR : 0 < R) (d x : V) :
    |(∂ₛ d (dilatedRealSpatialCutoff χ R hR.ne')) x| ≤ R⁻¹ * SchwartzMap.seminorm ℝ 0 1 χ * ‖d‖ := by
  rw [lineDeriv_dilatedRealSpatialCutoff, SchwartzMap.smul_apply, dilatedRealSpatialCutoff_apply,
    smul_eq_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hR.le), mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_lineDeriv_le_seminorm χ _ _) (inv_nonneg.mpr hR.le)

private theorem norm_secondLineDeriv_le_seminorm (χ : 𝓢(V, ℝ)) (d x : V) :
    |(∂ₛ d (∂ₛ d χ)) x| ≤ SchwartzMap.seminorm ℝ 0 2 χ * ‖d‖ ^ 2 := by
  have hform : (∂ₛ d (∂ₛ d χ)) x = iteratedFDeriv ℝ 2 χ x (fun _ => d) := by
    simpa only [LineDeriv.iteratedLineDerivOp_succ_left, LineDeriv.iteratedLineDerivOp_one]
      using (SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv (m := fun _ : Fin 2 => d) (f := χ) (x := x))
  have h : ‖iteratedFDeriv ℝ 2 χ x‖ ≤ SchwartzMap.seminorm ℝ 0 2 χ := by
    simpa only [pow_zero, one_mul] using SchwartzMap.le_seminorm ℝ 0 2 χ x
  rw [hform, ← Real.norm_eq_abs]
  have hnorm := (iteratedFDeriv ℝ 2 χ x).le_opNorm (fun _ => d)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hnorm
  exact hnorm.trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))

set_option maxHeartbeats 600000 in
private theorem norm_affineShellDiffusionResidual_le_of_coefficients {σ : ℝ} (hσ : 1 ≤ σ)
    (A : V ≃L[ℝ] V) (ν : ℝ) (χ : 𝓢(V, ℝ)) (u : Packet) {S : Set V} (hS : MeasurableSet S)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hzero : ∀ i x, x ∉ S → (∂ₛ (shellDirection A i) χ) x = 0 ∧
      (∂ₛ (shellDirection A i) (∂ₛ (shellDirection A i) χ)) x = 0)
    (hfirst : ∀ i x, |(∂ₛ (shellDirection A i) χ) x| ≤ C₁ * ‖shellDirection A i‖)
    (hsecond : ∀ i x, |(∂ₛ (shellDirection A i) (∂ₛ (shellDirection A i) χ)) x| ≤
      C₂ * ‖shellDirection A i‖ ^ 2) :
    ‖affineShellDiffusionResidual σ hσ A ν χ u‖ ≤
      3 * |ν| * ‖A.symm.toContinuousLinearMap‖ ^ 2 * (2 * (3 * (2 * Real.pi)) * C₁ + C₂) *
        ‖cutoffL2 hS u‖ := by
  let M := ‖A.symm.toContinuousLinearMap‖
  let w := ‖cutoffL2 hS u‖
  let c := 3 * (2 * Real.pi)
  let q (i : Fin 3) := schwartzRealL2Multiplier (∂ₛ (shellDirection A i) χ) u
  let r (i : Fin 3) := schwartzRealL2Multiplier (∂ₛ (shellDirection A i) (∂ₛ (shellDirection A i) χ)) u
  let F (i : Fin 3) := (-2 : ℝ) • shellFlux σ hσ (shellDirection A i) (q i) +
    snapshot σ (zero_le_one.trans hσ) (r i)
  have hterm (i : Fin 3) : ‖F i‖ ≤ (2 * c * C₁ + C₂) * M ^ 2 * w := by
    let d := shellDirection A i
    have hd : ‖d‖ ≤ M := by
      calc
        ‖d‖ ≤ M * ‖EuclideanSpace.basisFun (Fin 3) ℝ i‖ :=
          A.symm.toContinuousLinearMap.le_opNorm _
        _ = M := by rw [OrthonormalBasis.norm_eq_one, mul_one]
    have hq : ‖q i‖ ≤ (C₁ * ‖d‖) * w := norm_schwartzRealL2Multiplier_le_of_zero_off _ hS
      (fun x hx => (hzero i x hx).1) (mul_nonneg hC₁ (norm_nonneg _)) (hfirst i) u
    have hr : ‖r i‖ ≤ (C₂ * ‖d‖ ^ 2) * w := norm_schwartzRealL2Multiplier_le_of_zero_off _ hS
      (fun x hx => (hzero i x hx).2) (mul_nonneg hC₂ (sq_nonneg _)) (hsecond i) u
    have hflux : ‖shellFlux σ hσ d (q i)‖ ≤ (c * ‖d‖) * ‖q i‖ :=
      (shellFlux σ hσ d).le_of_opNorm_le
        (@norm_besselDirectionalFlux_le C³ _ _ _ velocityScalarTower σ hσ d) _
    have hsnap : ‖snapshot σ (zero_le_one.trans hσ) (r i)‖ ≤ ‖r i‖ := by
      simpa only [one_mul] using (snapshot σ (zero_le_one.trans hσ)).le_of_opNorm_le
        (@norm_negativeBesselSnapshotCLM_le_one C³ _ _ _ velocityScalarTower σ (zero_le_one.trans hσ)) (r i)
    calc
      ‖F i‖ ≤ 2 * ‖shellFlux σ hσ d (q i)‖ + ‖snapshot σ (zero_le_one.trans hσ) (r i)‖ := by
        simpa only [F, d, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
          using norm_add_le ((-2 : ℝ) • shellFlux σ hσ d (q i)) (snapshot σ (zero_le_one.trans hσ) (r i))
      _ ≤ 2 * ((c * ‖d‖) * ((C₁ * ‖d‖) * w)) + (C₂ * ‖d‖ ^ 2) * w := by
        exact add_le_add (mul_le_mul_of_nonneg_left
          (hflux.trans (mul_le_mul_of_nonneg_left hq (by dsimp [c]; positivity))) (by norm_num)) (hsnap.trans hr)
      _ = (2 * c * C₁ + C₂) * ‖d‖ ^ 2 * w := by ring
      _ ≤ (2 * c * C₁ + C₂) * M ^ 2 * w := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd 2) (by dsimp [c]; positivity)
  change ‖ν • ∑ i, F i‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs]
  calc
    |ν| * ‖∑ i, F i‖ ≤ |ν| * ∑ i, ‖F i‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg _)
    _ ≤ |ν| * ∑ _i : Fin 3, ((2 * c * C₁ + C₂) * M ^ 2 * w) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hterm i) (abs_nonneg _)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      dsimp only [c, M, w]
      ring

theorem dilatedRealSpatialCutoff_derivatives_zero (χ : 𝓢(V, ℝ)) {R : ℝ} (hR : 0 < R)
    (hplateau : EqOn χ (fun _ => 1) (Metric.ball (0 : V) 1))
    (houter : EqOn χ (fun _ => 0) (Metric.closedBall (0 : V) 2)ᶜ)
    (d x : V) (hx : x ∉ affineCutoffShell R) :
    (∂ₛ d (dilatedRealSpatialCutoff χ R hR.ne')) x = 0 ∧
      (∂ₛ d (∂ₛ d (dilatedRealSpatialCutoff χ R hR.ne'))) x = 0 := by
  have hscale : ‖R⁻¹ • x‖ = R⁻¹ * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
  have hzero : (∂ₛ d χ) (R⁻¹ • x) = 0 ∧ (∂ₛ d (∂ₛ d χ)) (R⁻¹ • x) = 0 := by
    by_cases hi : x ∈ Metric.ball (0 : V) R
    · have hs : R⁻¹ • x ∈ Metric.ball (0 : V) 1 := by
        rw [Metric.mem_ball, dist_zero_right, hscale]
        simpa only [inv_mul_cancel₀ hR.ne'] using mul_lt_mul_of_pos_left
          (show ‖x‖ < R by simpa only [Metric.mem_ball, dist_zero_right] using hi) (inv_pos.mpr hR)
      have hf := lineDeriv_zero_of_eqOn_open χ d Metric.isOpen_ball hplateau
      exact ⟨hf hs, lineDeriv_zero_of_eqOn_open (∂ₛ d χ) d Metric.isOpen_ball hf hs⟩
    · have ho : 2 * R < ‖x‖ := by
        apply lt_of_not_ge
        intro hc
        exact hx ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hc, hi⟩
      have hs : R⁻¹ • x ∈ (Metric.closedBall (0 : V) 2)ᶜ := by
        rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, hscale, not_le]
        calc
          2 = R⁻¹ * (2 * R) := by field_simp
          _ < R⁻¹ * ‖x‖ := mul_lt_mul_of_pos_left ho (inv_pos.mpr hR)
      have hf := lineDeriv_zero_of_eqOn_open χ d Metric.isClosed_closedBall.isOpen_compl houter
      exact ⟨hf hs, lineDeriv_zero_of_eqOn_open (∂ₛ d χ) d Metric.isClosed_closedBall.isOpen_compl hf hs⟩
  rw [secondLineDeriv_dilatedRealSpatialCutoff, lineDeriv_dilatedRealSpatialCutoff]
  simp only [SchwartzMap.smul_apply, dilatedRealSpatialCutoff_apply, hzero.1, hzero.2, smul_zero, and_self]

set_option maxHeartbeats 600000 in
/-- The diffusion commutator in `H⁻ˢ` uses only the `L²` velocity on the cutoff shell.
    The first and second cutoff derivatives contribute `R⁻¹` and `R⁻²`, respectively. -/
theorem norm_dilatedAffineShellDiffusionResidual_le {σ : ℝ} (hσ : 1 ≤ σ)
    (A : V ≃L[ℝ] V) (ν : ℝ) (χ : 𝓢(V, ℝ)) {R : ℝ} (hR : 0 < R) (u : Packet)
    (hplateau : EqOn χ (fun _ => 1) (Metric.ball (0 : V) 1))
    (houter : EqOn χ (fun _ => 0) (Metric.closedBall (0 : V) 2)ᶜ) :
    ‖affineShellDiffusionResidual σ hσ A ν (dilatedRealSpatialCutoff χ R hR.ne') u‖ ≤
      3 * |ν| * ‖A.symm.toContinuousLinearMap‖ ^ 2 *
        (2 * (3 * (2 * Real.pi)) * (R⁻¹ * SchwartzMap.seminorm ℝ 0 1 χ) +
          R⁻¹ ^ 2 * SchwartzMap.seminorm ℝ 0 2 χ) *
        ‖cutoffL2 (measurableSet_affineCutoffShell R) u‖ := by
  apply norm_affineShellDiffusionResidual_le_of_coefficients hσ A ν _ u _ (by positivity) (by positivity)
  · exact fun i x hx => dilatedRealSpatialCutoff_derivatives_zero χ hR hplateau houter (shellDirection A i) x hx
  · exact fun i x => abs_dilatedRealSpatialCutoff_lineDeriv_le χ hR (shellDirection A i) x
  · intro i x
    rw [secondLineDeriv_dilatedRealSpatialCutoff, SchwartzMap.smul_apply, dilatedRealSpatialCutoff_apply,
      smul_eq_mul, abs_mul, abs_of_nonneg (sq_nonneg (R⁻¹)), mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_secondLineDeriv_le_seminorm χ _ _) (sq_nonneg _)

private theorem continuous_schwartzLineDeriv {X : Type*} [TopologicalSpace X]
    {d : X → V} (hd : Continuous d) {χ : X → 𝓢(V, ℝ)} (hχ : Continuous χ) :
    Continuous fun t => ∂ₛ (d t) (χ t) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have h (t : X) : ∂ₛ (d t) (χ t) = ∑ i : Fin 3, (d t i) • ∂ₛ (b i) (χ t) := by
    have hb : (∑ i : Fin 3, (d t i) • b i) = d t := by
      simpa only [b, EuclideanSpace.basisFun_repr] using b.sum_repr (d t)
    conv_lhs => rw [← hb]
    simp only [LineDeriv.lineDerivOp_left_sum, LineDeriv.lineDerivOp_left_smul]
  simp only [h]
  exact continuous_finset_sum _ fun i _ => ((EuclideanSpace.proj i).continuous.comp hd).smul
    ((LineDeriv.continuous_lineDerivOp (b i)).comp hχ)

theorem continuous_affineShellDiffusionResidual {X : Type*} [TopologicalSpace X]
    {σ : ℝ} (hσ : 1 ≤ σ) {A : X → V ≃L[ℝ] V}
    (hAi : Continuous fun t => (A t).symm.toContinuousLinearMap)
    (ν : ℝ) (χ : 𝓢(V, ℝ)) {u : X → Packet} (hu : Continuous u) :
    Continuous fun t => affineShellDiffusionResidual σ hσ (A t) ν χ (u t) := by
  apply continuous_const.smul
  apply continuous_finset_sum
  intro i _
  have hd : Continuous fun t => shellDirection (A t) i := hAi.clm_apply continuous_const
  have hfirst := continuous_schwartzLineDeriv hd (continuous_const (y := χ))
  have hsecond := continuous_schwartzLineDeriv hd hfirst
  exact (continuous_const.smul
    (@continuous_besselDirectionalFlux_apply C³ _ _ _ velocityScalarTower X _ σ hσ _ _ hd
      ((continuous_schwartzRealL2Multiplier hfirst).clm_apply hu))).add
    ((snapshot σ (zero_le_one.trans hσ)).continuous.comp
      ((continuous_schwartzRealL2Multiplier hsecond).clm_apply hu))

set_option maxHeartbeats 750000 in
set_option maxRecDepth 2300 in
/-- The diffusion part of the shell source passes through the moving projected mask and
    outer annular operator. Its time norm is controlled by the velocity on the shell. -/
theorem memLp_eLpNorm_annularShellDiffusion_le
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {μ : Measure X} {p : ℝ≥0∞} {σ : ℝ} (hσ : 1 ≤ σ)
    {A : X → V ≃L[ℝ] V} (hdet : ∀ t, LinearMap.det (A t).toLinearEquiv.toLinearMap = 1)
    (hA : Continuous fun t => (A t).toContinuousLinearMap)
    (hAi : Continuous fun t => (A t).symm.toContinuousLinearMap)
    {L I : ℝ} (hL : ∀ t, ‖(A t).toContinuousLinearMap‖ ≤ L)
    (hI : ∀ t, ‖(A t).symm.toContinuousLinearMap‖ ≤ I)
    {D : X → C³ ≃L[ℂ] C³} (hD : Continuous fun t => (D t).toContinuousLinearMap)
    (hDi : Continuous fun t => (D t).symm.toContinuousLinearMap)
    (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1) (m : ℕ)
    (U : Packet →L[ℝ] Packet) {N : ℝ} (hN : 0 ≤ N)
    (hQ : ∀ᵐ t ∂μ, ‖movingProjectedNegativeBesselAntiWick ψ hψ σ (zero_le_one.trans hσ)
      (A t) (hdet t) (D t) m‖ ≤ N)
    (ν : ℝ) (χ : 𝓢(V, ℝ)) {R : ℝ} (hR : 0 < R)
    (hplateau : EqOn χ (fun _ => 1) (Metric.ball (0 : V) 1))
    (houter : EqOn χ (fun _ => 0) (Metric.closedBall (0 : V) 2)ᶜ)
    {u : X → Packet} (hu : AEStronglyMeasurable u μ) :
    let w (t : X) := cutoffL2 (measurableSet_affineCutoffShell R) (u t)
    let Q (t : X) := movingProjectedNegativeBesselAntiWick ψ hψ σ (zero_le_one.trans hσ) (A t) (hdet t) (D t) m
    let F (t : X) := U (Q t (affineShellDiffusionResidual σ hσ (A t) ν (dilatedRealSpatialCutoff χ R hR.ne') (u t)))
    let C := ‖U‖ * N * (3 * |ν| * I ^ 2 *
      (2 * (3 * (2 * Real.pi)) * (R⁻¹ * SchwartzMap.seminorm ℝ 0 1 χ) + R⁻¹ ^ 2 * SchwartzMap.seminorm ℝ 0 2 χ))
    MemLp w p μ → MemLp F p μ ∧ eLpNorm F p μ ≤ ENNReal.ofReal C * eLpNorm w p μ := by
  intro w Q F C hw
  let χR := dilatedRealSpatialCutoff χ R hR.ne'
  let S (q : X × Packet) := affineShellDiffusionResidual σ hσ (A q.1) ν χR q.2
  have hS : Continuous S := continuous_affineShellDiffusionResidual
    (A := fun q : X × Packet => A q.1) hσ (hAi.comp continuous_fst) ν χR continuous_snd
  have hproj : Continuous fun q : X × Packet => Q q.1 (S q) :=
    continuous_movingProjectedNegativeBesselAntiWick_apply ψ hψ (zero_le_one.trans hσ)
      (A := fun q : X × Packet => A q.1) (fun q => hdet q.1)
      (hA.comp continuous_fst) (hAi.comp continuous_fst) (fun q => hL q.1) (fun q => hI q.1)
      (D := fun q : X × Packet => D q.1) (hD.comp continuous_fst) (hDi.comp continuous_fst) m hS
  have hH : Continuous fun q : X × Packet => U (Q q.1 (S q)) := U.continuous.comp hproj
  have hpair : AEStronglyMeasurable (fun t : X => (t, u t)) μ :=
    (aestronglyMeasurable_id (μ := μ)).prodMk hu
  have hF : AEStronglyMeasurable F μ := by
    have hcomp := hH.comp_aestronglyMeasurable hpair
    simpa only [F, S, χR, Function.comp_apply] using hcomp
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hle : ∀ᵐ t ∂μ, ‖F t‖ ≤ ‖(C • w) t‖ := hQ.mono fun t ht => by
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hC]
    let r := affineShellDiffusionResidual σ hσ (A t) ν χR (u t)
    let B := 2 * (3 * (2 * Real.pi)) * (R⁻¹ * SchwartzMap.seminorm ℝ 0 1 χ) +
      R⁻¹ ^ 2 * SchwartzMap.seminorm ℝ 0 2 χ
    have hsq : ‖(A t).symm.toContinuousLinearMap‖ ^ 2 ≤ I ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hI t) 2
    have hr : ‖r‖ ≤ (3 * |ν| * I ^ 2 * B) * ‖w t‖ := by
      refine (norm_dilatedAffineShellDiffusionResidual_le hσ (A t) ν χ hR (u t) hplateau houter).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq (by positivity)) (by positivity)) (norm_nonneg _)
    change ‖U (Q t r)‖ ≤ (‖U‖ * N * (3 * |ν| * I ^ 2 * B)) * ‖w t‖
    calc
      _ ≤ ‖U‖ * (N * ‖r‖) := (U.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ((Q t).le_of_opNorm_le ht r) (norm_nonneg _))
      _ ≤ ‖U‖ * (N * ((3 * |ν| * I ^ 2 * B) * ‖w t‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr hN) (norm_nonneg _)
      _ = _ := by simp only [mul_assoc]
  refine ⟨(hw.const_smul C).of_le hF hle, ?_⟩
  have h := eLpNorm_mono_ae (p := p) hle
  rwa [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hC] at h

end NavierStokes
