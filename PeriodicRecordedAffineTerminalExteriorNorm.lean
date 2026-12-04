import PeriodicRecordedAffineTerminalExteriorModes

open Filter MeasureTheory Set

namespace NavierStokes

private theorem norm_periodicTerminalCellDetectorModes_le_cellL1
    (corner : Space) (g : Space → Space) (hg : Continuous g) (k : WaveVector) (i : Fin 3) :
    ‖periodicTerminalCellDetectorModes corner g k i‖ ≤ ∫ x in periodicCell corner, ‖g x‖ := by
  have h : ‖periodicTerminalCellDetectorModes corner g k i‖ ≤
      ∫ x in periodicCell corner, ‖modeCharacter (-k) x * (g x i : ℂ)‖ :=
    norm_integral_le_integral_norm _
  simp only [norm_mul, norm_modeCharacter, one_mul, Complex.norm_real] at h
  exact h.trans (integral_mono (cell_integrable ((continuous_apply i).comp hg).norm corner)
    (cell_integrable hg.norm corner) (fun x => norm_le_pi_norm (g x) i))

/-- The actual cell detector has a norm bound from its physical (L^1) mass
    and the cardinality of the selected annulus. -/
theorem norm_sq_periodicTerminalCellDetector_le_cellL1
    (corner : Space) (O : Finset WaveVector) (g : Space → Space) (hg : Continuous g) :
    ‖periodicTerminalCellDetector corner O g‖ ^ 2 ≤
      3 * (O.card : ℝ) * (∫ x in periodicCell corner, ‖g x‖) ^ 2 := by
  unfold periodicTerminalCellDetector
  rw [norm_sq_periodicCoreEnergyEquiv]
  calc
    _ ≤ ∑ _ : {k // k ∈ O}, ∑ _ : Fin 3, (∫ x in periodicCell corner, ‖g x‖) ^ 2 :=
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (norm_periodicTerminalCellDetectorModes_le_cellL1 corner g hg k i) 2
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_coe,
      nsmul_eq_mul, Nat.cast_ofNat]; ring

/-- In a proportional physical annulus, the Fourier mode count cancels the
    spatial volume factor of the normalized detector. -/
theorem norm_sq_periodicTerminalCellDetector_le_of_scaled_cellL1
    {scale R B : ℝ} (hscale : 1 ≤ scale) (hR : 1 ≤ R)
    (corner : Space) (O : Finset WaveVector) (hO₀ : 0 ∉ O)
    (hO : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale)
    (g : Space → Space) (hg : Continuous g)
    (hB : scale * Real.sqrt scale * (∫ x in periodicCell corner, ‖g x‖) ≤ B) :
    ‖periodicTerminalCellDetector corner O g‖ ^ 2 ≤ 3 * (5 * R) ^ 3 * B ^ 2 := by
  let L := ∫ x in periodicCell corner, ‖g x‖
  have hL : 0 ≤ L := integral_nonneg fun x => norm_nonneg _
  have hs := zero_le_one.trans hscale
  have hsub : O ⊆ annularCutoffModes (R * scale) := fun k hk =>
    mem_annularCutoffModes.mpr ⟨fun h => hO₀ (h ▸ hk), hO k hk⟩
  have hcard : (O.card : ℝ) ≤ (5 * (R * scale)) ^ 3 :=
    (show (O.card : ℝ) ≤ (annularCutoffModes (R * scale)).card from
      by exact_mod_cast Finset.card_le_card hsub).trans
      (annularCutoffModes_card_le (one_le_mul_of_one_le_of_one_le hR hscale))
  have hBsq : (scale * Real.sqrt scale * L) ^ 2 ≤ B ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (mul_nonneg hs (Real.sqrt_nonneg _)) hL) hB 2
  calc
    _ ≤ 3 * (O.card : ℝ) * L ^ 2 := norm_sq_periodicTerminalCellDetector_le_cellL1 corner O g hg
    _ ≤ 3 * (5 * (R * scale)) ^ 3 * L ^ 2 := by gcongr
    _ = 3 * (5 * R) ^ 3 * (scale * Real.sqrt scale * L) ^ 2 := by
      rw [mul_pow (scale * Real.sqrt scale), mul_pow scale, Real.sq_sqrt hs]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hBsq (by positivity)

/-- A normalized real detector lifted to the physical cell with the Fourier
    (L^2) amplitude and the original determinant-one frame. -/
noncomputable def periodicTerminalChartLift
    (scale : ℝ) (center : Space) (e : Space ≃L[ℝ] Space) (ψ : Space → Space) (x : Space) : Space :=
  (scale * Real.sqrt scale) • e (ψ (scale • e.symm (x - center)))

theorem continuous_periodicTerminalChartLift
    (scale : ℝ) (center : Space) (e : Space ≃L[ℝ] Space) {ψ : Space → Space} (hψ : Continuous ψ) :
    Continuous (periodicTerminalChartLift scale center e ψ) :=
  continuous_const.smul (e.continuous.comp (hψ.comp (continuous_const.smul
    (e.symm.continuous.comp (continuous_id.sub continuous_const)))))

/-- The physical cell (L^1) norm of the lifted test has the exact inverse
    amplitude factor relative to its norm on the normalized preimage. -/
theorem scaled_cellL1_periodicTerminalChartLift_eq
    {scale : ℝ} (hscale : 0 < scale) (center corner : Space)
    (e : Space ≃L[ℝ] Space) (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    {ψ : Space → Space} (hψ : Continuous ψ) :
    (scale * Real.sqrt scale) * (∫ x in periodicCell corner, ‖periodicTerminalChartLift scale center e ψ x‖) =
      ∫ y in affinePosition scale center e ⁻¹' periodicCell corner, ‖e (ψ y)‖ := by
  let amp := scale * Real.sqrt scale
  let pos := affinePosition scale center e
  let lift := periodicTerminalChartLift scale center e ψ
  let cell := periodicCell corner
  have hAmp : 0 < amp := mul_pos hscale (Real.sqrt_pos.mpr hscale)
  have hSquare : amp ^ 2 = scale ^ 3 := by
    dsimp only [amp]
    rw [mul_pow, Real.sq_sqrt hscale.le]
    ring
  have hBack (y : Space) : lift (pos y) = amp • e (ψ y) := by
    simp [lift, periodicTerminalChartLift, amp, pos, affinePosition, smul_smul, hscale.ne']
  have hChange : amp * (∫ y in pos ⁻¹' cell, ‖e (ψ y)‖) = scale ^ 3 * ∫ x in cell, ‖lift x‖ := by
    calc
      _ = ∫ y in pos ⁻¹' cell, ‖lift (pos y)‖ := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact Eventually.of_forall fun y => by
          change amp * ‖e (ψ y)‖ = ‖lift (pos y)‖
          rw [hBack, norm_smul, Real.norm_of_nonneg hAmp.le]
      _ = _ := setIntegral_affinePosition hscale center e hdet
        (continuous_periodicTerminalChartLift scale center e hψ).norm measurableSet_Icc
  change amp * (∫ x in cell, ‖lift x‖) = _
  apply mul_left_cancel₀ hAmp.ne'
  calc
    _ = amp ^ 2 * (∫ x in cell, ‖lift x‖) := by ring
    _ = scale ^ 3 * (∫ x in cell, ‖lift x‖) := by rw [hSquare]
    _ = _ := hChange.symm

/-- Fixed normalized exterior (L^1) mass gives one detector cap for all
    proportional annular Fourier sections of the lifted chart. -/
theorem norm_sq_periodicTerminalChartLift_detector_le
    {scale R B : ℝ} (hscale : 1 ≤ scale) (hR : 1 ≤ R)
    (center corner : Space) (e : Space ≃L[ℝ] Space)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (O : Finset WaveVector) (hO₀ : 0 ∉ O) (hO : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale)
    {ψ : Space → Space} (hψ : Continuous ψ)
    (hB : (∫ y in affinePosition scale center e ⁻¹' periodicCell corner, ‖e (ψ y)‖) ≤ B) :
    ‖periodicTerminalCellDetector corner O (periodicTerminalChartLift scale center e ψ)‖ ^ 2 ≤
      3 * (5 * R) ^ 3 * B ^ 2 :=
  norm_sq_periodicTerminalCellDetector_le_of_scaled_cellL1 hscale hR corner O hO₀ hO _
    (continuous_periodicTerminalChartLift scale center e hψ)
    ((scaled_cellL1_periodicTerminalChartLift_eq (zero_lt_one.trans_le hscale) center corner e hdet hψ).trans_le hB)

end NavierStokes
