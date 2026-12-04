import PeriodicTaylorReceiverLowBandDerivative
import PeriodicAffineReceiverPullback
import PeriodicAffineTimeTest

open MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

/-- A positive test normalization multiplies the signed running work by
    the same factor, on the original normalized time interval. -/
theorem parabolicAffineMovingLowSourceWork_smul
    (scale : ℝˣ) (origin M : ℝ) (u : Velocity) (center : ℝ → Space)
    (e : ℝ → Space ≃L[ℝ] Space) (Ψ : ℝ → Space → Space) (a b k : ℝ) :
    (∫ t in a..b, parabolicAffineMovingLowSourceTrace scale origin M u center e
      (fun s y => k • Ψ s y) t) =
      k * ∫ t in a..b, parabolicAffineMovingLowSourceTrace scale origin M u center e Ψ t := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [parabolicAffineMovingLowSourceTrace, parabolicAffineLowSourceTrace, dotVelocity,
    Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, integral_const_mul]

set_option maxHeartbeats 3200000 in
/-- Scaling the compact receiver test by the inverse cube of the root
    scale gives a uniform chart norm when its cutoff is smooth at root
    radius. The test uses the exact Fourier receiver and is evaluated at
    physical time. -/
theorem SolvesOn.exists_rootScaled_affineTaylorReceiver_C1
    {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) :
    ∃ C ≥ (0 : ℝ), ∀ {M t scale terminal E₀ Q : ℝ}
      {N : ℕ} {K : Finset ℤ} {E : Finset WaveVector} {L : ℝ},
      1 ≤ scale → 1 ≤ M → M ≤ scale ^ (5 / 9 : ℝ) → t ∈ Ico 0 T → 0 ≤ terminal →
      1 ≤ E₀ → 0 ≤ Q → ∀ (test : PeriodicRetainedTransitionTest K N E L)
        (e : Space ≃L[ℝ] Space), ‖e.toContinuousLinearMap‖ ≤ E₀ → ‖e.symm.toContinuousLinearMap‖ ≤ E₀ →
      ∀ (center : Space) (χ : Space → ℝ), ContDiff ℝ 1 χ →
        (∀ x, |χ x| ≤ 1) → (∀ x, ‖fderiv ℝ χ x‖ ≤ Q * scale) →
        (∀ x, χ x ≠ 0 → ‖x - center‖ ≤ scale⁻¹) →
      let c := velocityFourierCoeff (fun x => u (x, t))
      let D := retainedRegistryInputModes N E
      let v := periodicLerayLocalizedSectionSignal E test.zeroNotMem test.mask
        test.maskMeasurable test.maskBound (fun k => if k ∈ D then c k else 0)
      (∀ j, ‖v j‖ ≤ Real.sqrt (terminal / scale)) →
      let R := periodicFloorLowLowReceiver M test.shells N E test.zeroNotMem test.mask test.maskMeasurable
        test.maskBound test.selector c
      let Ψ (y : Space) := scale⁻¹ ^ 3 • spatialTranspose e.toContinuousLinearMap
        (χ (center + scale⁻¹ • e y) • R (center + scale⁻¹ • e y))
      ContDiff ℝ 1 Ψ ∧ HasCompactSupport Ψ ∧
      tsupport Ψ ⊆ Icc (fun _ => -E₀) (fun _ => E₀) ∧
      (∀ y ∈ tsupport Ψ, ‖e y‖ ≤ 1) ∧
      (∀ y, ‖Ψ y‖ + ‖fderiv ℝ Ψ y‖ ≤
        ‖spatialTranspose‖ * (E₀ + E₀ ^ 2 * (Q + 3)) *
          (C * Real.sqrt (cellEnergy 0 u₀) * Real.sqrt terminal)) ∧
      (∫ y, (‖Ψ y‖ + ‖fderiv ℝ Ψ y‖)) ≤
        (2 * E₀) ^ 3 * ‖spatialTranspose‖ * (E₀ + E₀ ^ 2 * (Q + 3)) *
          (C * Real.sqrt (cellEnergy 0 u₀) * Real.sqrt terminal) := by
  obtain ⟨C, hC, hreceiver⟩ := hu.exists_periodicFloorLowLowReceiver_lowBand_C1 hν
  refine ⟨C, hC, ?_⟩
  intro M t scale terminal E₀ Q N K E L hscale₁ hM hcut ht hterminal hE₀ hQ test e he hei center χ
    hχ hχbound hDχ hχsupport c D v hv R Ψ
  have hscale : 0 < scale := zero_lt_one.trans_le hscale₁
  have hscaleInv : 0 ≤ scale⁻¹ := inv_nonneg.mpr hscale.le
  let V := Real.sqrt (terminal / scale)
  let H := C * Real.sqrt (cellEnergy 0 u₀) * Real.sqrt terminal
  let A := C * M ^ 6 * Real.sqrt (cellEnergy 0 u₀) * V
  let X : Space →L[ℝ] Space := scale⁻¹ • e.toContinuousLinearMap
  let G : Space →L[ℝ] Space := spatialTranspose e.toContinuousLinearMap
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hA₀ : 0 ≤ A := by dsimp only [A, V]; positivity
  have hMscale : M ≤ scale := hcut.trans
    ((Real.rpow_le_rpow_of_exponent_le hscale₁ (by norm_num : (5 / 9 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have hA : A ≤ H * scale ^ 3 := by
    have hMpow : M ^ (6 : ℕ) ≤ scale ^ 3 * Real.sqrt scale := by
      refine (pow_le_pow_left₀ (zero_le_one.trans hM) hcut 6).trans ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul hscale.le, Real.sqrt_eq_rpow,
        ← Real.rpow_natCast, ← Real.rpow_add hscale]
      exact Real.rpow_le_rpow_of_exponent_le hscale₁ (by norm_num)
    calc
      _ ≤ C * (scale ^ 3 * Real.sqrt scale) * Real.sqrt (cellEnergy 0 u₀) * V := by
        dsimp only [A]
        gcongr
      _ = _ := by
        dsimp only [V, H]
        rw [Real.sqrt_div hterminal]
        field_simp [(Real.sqrt_pos.mpr hscale).ne']
  let f (x : Space) := χ x • R x
  have hRs : ContDiff ℝ 1 R := (smooth_periodicFloorLowLowReceiver M test.shells N E test.zeroNotMem
    test.mask test.maskMeasurable test.maskBound test.selector c).of_le (by simp)
  have hf : ContDiff ℝ 1 f := hχ.smul hRs
  have hsmooth : ContDiff ℝ 1 Ψ := (G.contDiff.comp (hf.comp (contDiff_const.add X.contDiff))).const_smul _
  have hR (x : Space) : ‖R x‖ ≤ A ∧ ‖fderiv ℝ R x‖ ≤ 3 * M * A :=
    hreceiver hM ht (Real.sqrt_nonneg _) test hv x
  have hG : ‖G‖ ≤ ‖spatialTranspose‖ * E₀ := (spatialTranspose.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left he (norm_nonneg _))
  have hX : ‖X‖ ≤ scale⁻¹ * E₀ := by
    dsimp only [X]
    rw [norm_smul, Real.norm_of_nonneg hscaleInv]
    exact mul_le_mul_of_nonneg_left he hscaleInv
  have hfnorm (x : Space) : ‖f x‖ ≤ A := by
    dsimp only [f]
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχbound x)).trans (hR x).1
  have hfderiv (x : Space) : ‖fderiv ℝ f x‖ ≤ (Q + 3) * scale * A := by
    have hDχR : ‖(fderiv ℝ χ x).smulRight (R x)‖ ≤ (Q * scale) * A := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro w
      rw [ContinuousLinearMap.smulRight_apply, norm_smul]
      calc
        _ ≤ ((Q * scale) * ‖w‖) * A := mul_le_mul (((fderiv ℝ χ x).le_opNorm w).trans
          (mul_le_mul_of_nonneg_right (hDχ x) (norm_nonneg _))) (hR x).1 (norm_nonneg _) (by positivity)
        _ = _ := by ring
    change ‖fderiv ℝ (fun y => χ y • R y) x‖ ≤ _
    rw [fderiv_fun_smul (hχ.differentiable one_ne_zero x) (hRs.differentiable one_ne_zero x)]
    calc
      _ ≤ ‖χ x • fderiv ℝ R x‖ + ‖(fderiv ℝ χ x).smulRight (R x)‖ := norm_add_le _ _
      _ ≤ 1 * (3 * M * A) + (Q * scale) * A := by
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add (mul_le_mul (hχbound x) (hR x).2 (norm_nonneg _) zero_le_one) hDχR
      _ ≤ _ := by
        have hc := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMscale (by norm_num : (0 : ℝ) ≤ 3)) hA₀
        linarith only [hc]
  have hpoint (y : Space) :
      ‖Ψ y‖ + ‖fderiv ℝ Ψ y‖ ≤ ‖spatialTranspose‖ * (E₀ + E₀ ^ 2 * (Q + 3)) * H := by
    let x := center + X y
    have hx : HasFDerivAt (fun z => center + X z) X y := X.hasFDerivAt.const_add _
    have hf₀ : HasFDerivAt f (fderiv ℝ f (center + X y)) (center + X y) :=
      ((hf.differentiable one_ne_zero) (center + X y)).hasFDerivAt
    have hG₀ : HasFDerivAt G G (f (center + X y)) := G.hasFDerivAt
    have hd₀ := hG₀.comp y (hf₀.comp y hx)
    have hd : fderiv ℝ Ψ y = scale⁻¹ ^ 3 • (G.comp ((fderiv ℝ f x).comp X)) := by
      change fderiv ℝ (fun z : Space => scale⁻¹ ^ 3 • G (f (center + X z))) y = _
      simpa only [Function.comp_apply, Pi.smul_apply] using (hd₀.const_smul (scale⁻¹ ^ 3)).fderiv
    have hval : ‖Ψ y‖ ≤ (scale⁻¹ ^ 3) * ((‖spatialTranspose‖ * E₀) * A) := by
      change ‖scale⁻¹ ^ 3 • G (f x)‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ scale⁻¹ ^ 3)]
      exact mul_le_mul_of_nonneg_left ((G.le_opNorm _).trans
        (mul_le_mul hG (hfnorm x) (norm_nonneg _) (by positivity))) (by positivity)
    have hgrad : ‖fderiv ℝ Ψ y‖ ≤
        (scale⁻¹ ^ 3) * ((‖spatialTranspose‖ * E₀) * ((Q + 3) * scale * A * (scale⁻¹ * E₀))) := by
      rw [hd, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ scale⁻¹ ^ 3)]
      refine mul_le_mul_of_nonneg_left ((G.opNorm_comp_le _).trans ?_) (by positivity)
      exact mul_le_mul hG (((fderiv ℝ f x).opNorm_comp_le X).trans
        (mul_le_mul (hfderiv x) hX (norm_nonneg _) (by positivity))) (norm_nonneg _) (by positivity)
    calc
      _ ≤ _ := add_le_add hval hgrad
      _ ≤ (scale⁻¹ ^ 3) * ((‖spatialTranspose‖ * E₀) * (H * scale ^ 3)) +
          (scale⁻¹ ^ 3) * ((‖spatialTranspose‖ * E₀) *
            ((Q + 3) * scale * (H * scale ^ 3) * (scale⁻¹ * E₀))) := by gcongr
      _ = _ := by field_simp [hscale.ne']
  let core := {y : Space | ‖e y‖ ≤ 1}
  have hcore : tsupport Ψ ⊆ core := by
    apply closure_minimal _ (isClosed_le e.continuous.norm continuous_const)
    intro y hy
    have hnonzero : χ (center + scale⁻¹ • e y) ≠ 0 := by
      intro hz
      exact hy (by simp [Ψ, hz])
    have hnorm := hχsupport _ hnonzero
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hscaleInv] at hnorm
    exact le_of_mul_le_mul_left (by simpa only [mul_one] using hnorm) (inv_pos.mpr hscale)
  let box : Set Space := Icc (fun _ => -E₀) (fun _ => E₀)
  have hbox : tsupport Ψ ⊆ box := by
    intro y hy
    have hn : ‖y‖ ≤ E₀ := calc
      _ = ‖e.symm (e y)‖ := by rw [e.symm_apply_apply]
      _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e y‖ := e.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ E₀ * 1 := mul_le_mul hei (hcore hy) (norm_nonneg _) (by positivity)
      _ = E₀ := mul_one _
    have hi (i : Fin 3) : |y i| ≤ E₀ := by
      simpa only [Real.norm_eq_abs] using (norm_le_pi_norm y i).trans hn
    exact ⟨fun i => (abs_le.mp (hi i)).1, fun i => (abs_le.mp (hi i)).2⟩
  have hcompact : HasCompactSupport Ψ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hbox
  refine ⟨hsmooth, hcompact, hbox, hcore, hpoint, ?_⟩
  let p (y : Space) := ‖Ψ y‖ + ‖fderiv ℝ Ψ y‖
  let bound := ‖spatialTranspose‖ * (E₀ + E₀ ^ 2 * (Q + 3)) * H
  have hp : Continuous p := hsmooth.continuous.norm.add (hsmooth.continuous_fderiv one_ne_zero).norm
  have hsupp (y : Space) (hy : y ∉ box) : p y = 0 := by
    have hzero : y ∉ tsupport Ψ := fun h => hy (hbox h)
    simp [p, image_eq_zero_of_notMem_tsupport hzero, fderiv_of_notMem_tsupport ℝ hzero]
  have hvol : (volume : Measure Space).real box = (2 * E₀) ^ 3 := by
    have hd : E₀ - (-E₀) = 2 * E₀ := by ring
    simp [box, Measure.real, Real.volume_Icc_pi, hd, ENNReal.toReal_pow, zero_le_one.trans hE₀]
  calc
    _ = ∫ y in box, p y := (setIntegral_eq_integral_of_forall_compl_eq_zero hsupp).symm
    _ ≤ ∫ _y in box, bound := setIntegral_mono_on (hp.continuousOn.integrableOn_compact isCompact_Icc)
      (continuous_const.continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc (fun y _ => hpoint y)
    _ = _ := by rw [setIntegral_const, smul_eq_mul, hvol]; dsimp only [bound, H]; ring

end NavierStokes
