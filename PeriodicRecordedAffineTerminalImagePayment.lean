import PeriodicRecordedAffineTerminalCellTiling
import PeriodicRecordedAffineTerminalExterior

open MeasureTheory Set

namespace NavierStokes

private theorem cellEnergy_le_three_mul_sq_of_norm_le {f : Space → Space} (hf : Continuous f)
    (corner : Space) {B : ℝ} (h : ∀ x ∈ periodicCell corner, ‖f x‖ ≤ B) :
    cellEnergy corner f ≤ 3 * B ^ 2 := by
  have hv : (volume : Measure Space).real (periodicCell corner) = 1 := by
    simp [periodicCell, Measure.real, Real.volume_Icc_pi, Pi.add_apply]
  calc
    cellEnergy corner f ≤ cellIntegral corner (fun _ => 3 * B ^ 2) := by
      refine integral_mono_ae
        (cell_integrable (continuous_finset_sum _ fun i _ => ((continuous_apply i).comp hf).pow 2) corner)
        (cell_integrable continuous_const corner) ((ae_restrict_mem measurableSet_Icc).mono fun x hx => ?_)
      change squaredSpeed (f x) ≤ 3 * B ^ 2
      ·
        unfold squaredSpeed
        calc
          _ ≤ ∑ _i : Fin 3, B ^ 2 := Finset.sum_le_sum fun i _ => by
            rw [← sq_abs (f x i)]
            exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm (f x) i).trans (h x hx)) 2
          _ = _ := by simp [nsmul_eq_mul]
    _ = _ := by rw [cellIntegral, setIntegral_const, hv, one_smul]

private theorem norm_sub_center_le_of_mem_centered_periodicCell {center x : Space}
    (hx : x ∈ periodicCell (fun i => center i - 1 / 2)) : ‖x - center‖ ≤ 1 / 2 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr
  intro i
  change |x i - center i| ≤ 1 / 2
  have h₁ : center i - 1 / 2 ≤ x i := hx.1 i
  have h₂ : x i ≤ center i - 1 / 2 + 1 := hx.2 i
  exact abs_le.mpr ⟨by linarith only [h₁], by linarith only [h₂]⟩

/-- The terminal symmetric band has at most the original physical
    kinetic energy on the same translated cell. -/
theorem cellEnergy_periodicTerminalAnnularVelocity_le {w : Space → Space}
    (hw : SmoothPeriodicSolenoidal w) (corner : Space) (O : Finset WaveVector)
    (hO : ∀ k, -k ∈ O ↔ k ∈ O) : cellEnergy corner (periodicTerminalAnnularVelocity O w) ≤ cellEnergy corner w := by
  classical
  have hv := velocityModeEnergy_hasSum (smooth_periodicTerminalAnnularVelocity O w).continuous
    (periodic_periodicTerminalAnnularVelocity O w) corner
  have hwE := velocityModeEnergy_hasSum hw.1.continuous hw.2.1 corner
  have hEq (k : WaveVector) : velocityModeEnergy (periodicTerminalAnnularVelocity O w) k =
      if k ∈ O then velocityModeEnergy w k else 0 := by
    unfold velocityModeEnergy
    rw [velocityFourierCoeff_periodicTerminalAnnularVelocity hw O hO k]
    split_ifs <;> simp
  rw [← hv.tsum_eq, ← hwE.tsum_eq, tsum_eq_sum (s := O) (fun k hk => by simp only [hEq, if_neg hk])]
  calc
    _ = ∑ k ∈ O, velocityModeEnergy w k := Finset.sum_congr rfl fun k hk => by simp only [hEq, if_pos hk]
    _ ≤ _ := hwE.summable.sum_le_tsum O (fun k _ => velocityModeEnergy_nonneg w k)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- The exact periodization error in the normalized terminal pairing is
    paid by the physical velocity energy on the centered cell. The
    exterior cutoff pairing is the separate term of the terminal split. -/
theorem exists_recordedAnnular_centered_periodicImage_error_le :
    ∃ K ≥ (0 : ℝ), ∀ {scale E C : ℝ}, 0 < scale → 0 < E → 0 ≤ C →
      ∀ (F : Space ≃L[ℝ] Space), ‖F.toContinuousLinearMap‖ ≤ E →
      ∀ (ψ : Space → Space), Continuous ψ →
      (∀ y, ‖ψ y‖ ≤ C / (1 + ‖y‖) ^ (6 : ℕ)) →
      ∀ (center : Space) (D O : Finset WaveVector) (v : WaveVector → ComplexVelocity) (w : Space → Space),
      let corner : Space := fun i => center i - 1 / 2
      let lift (x : Space) := (scale * Real.sqrt scale) • F (ψ (scale • F.symm (x - center)))
      let detector := realFourierPacket D (fun k => conjugateVelocity (v k))
      let wO := periodicTerminalAnnularVelocity O w
      (∀ x ∈ periodicCell corner, detector x = (scale * Real.sqrt scale) • F
        (∑' n : WaveVector, ψ (scale • F.symm (x + periodicCellIntegerShift n - center)))) →
      |Real.sqrt scale * cellIntegral corner (fun x => dotVelocity ((detector - lift) x) (wO x))| ≤
        (K * (E * C * (8 * E) ^ (6 : ℕ)) / scale ^ (4 : ℕ)) * Real.sqrt (cellEnergy corner wO) := by
  obtain ⟨K, hK, hImages⟩ := exists_norm_periodicChartImageTail_le
  refine ⟨Real.sqrt 3 * K, by positivity, ?_⟩
  intro scale E C hscale hE hC F hF ψ hψ hDecay center D O v w corner lift detector wO hRep
  let a := scale * Real.sqrt scale
  let B := a * (E * (K * (C * (8 * E) ^ (6 : ℕ) / scale ^ (6 : ℕ))))
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hLift : Continuous lift := continuous_const.smul (F.continuous.comp (hψ.comp
    (continuous_const.smul (F.symm.continuous.comp (continuous_id.sub continuous_const)))))
  have hDet : Continuous detector := (smooth_realFourierPacket _ _).continuous
  have hError (x : Space) (hx : x ∈ periodicCell corner) : ‖(detector - lift) x‖ ≤ B := by
    have hi := (hImages hscale hE hC F hF ψ hDecay (norm_sub_center_le_of_mem_centered_periodicCell hx)).2
    rw [Pi.sub_apply, hRep x hx]
    let Y := ∑' n : WaveVector, ψ (scale • F.symm (x + periodicCellIntegerShift n - center))
    let X := ψ (scale • F.symm (x - center))
    change ‖a • F Y - a • F X‖ ≤ B
    rw [← smul_sub, ← F.map_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
    change a * ‖F (Y - X)‖ ≤ a * (E * (K * (C * (8 * E) ^ (6 : ℕ) / scale ^ (6 : ℕ))))
    apply mul_le_mul_of_nonneg_left _ ha
    change ‖F.toContinuousLinearMap (Y - X)‖ ≤ E * _
    exact (F.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul hF hi (norm_nonneg _) hE.le)
  have hSq := cellEnergy_le_three_mul_sq_of_norm_le (hDet.sub hLift) corner hError
  have hBound := abs_cellIntegral_dotVelocity_le (hDet.sub hLift)
    (smooth_periodicTerminalAnnularVelocity O w).continuous corner
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_left hBound (Real.sqrt_nonneg _)).trans ?_
  calc
    _ ≤ Real.sqrt scale * (Real.sqrt (3 * B ^ 2) * Real.sqrt (cellEnergy corner wO)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hSq) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_sq hB]
      dsimp only [B, a]
      have hS : Real.sqrt scale * Real.sqrt scale = scale := by rw [← pow_two, Real.sq_sqrt hscale.le]
      calc
        _ = (scale * (Real.sqrt scale * Real.sqrt scale)) *
            ((Real.sqrt 3 * K) * (E * C * (8 * E) ^ (6 : ℕ)) / scale ^ (6 : ℕ)) *
              Real.sqrt (cellEnergy corner wO) := by ring
        _ = _ := by rw [hS]; field_simp [hscale.ne']

#print axioms cellEnergy_periodicTerminalAnnularVelocity_le

set_option maxHeartbeats 2200000 in
/-- A plateau of fixed physical width suppresses the exact exterior reading
    of the original centred Schwartz detector on the same hard annulus. -/
theorem abs_recordedAnnular_terminal_exterior_le_of_plateau
    {scale E C β : ℝ} (hscale : 0 < scale) (hE : 0 ≤ E) (hC : 0 ≤ C) (hβ : 0 < β)
    (F : Space ≃L[ℝ] Space) (hF : ‖F.toContinuousLinearMap‖ ≤ E)
    (center corner : Space) (O : Finset WaveVector) (w ψ : Space → Space) (hψ : Continuous ψ)
    (hDecay : ∀ y, ‖ψ y‖ ≤ C / (1 + ‖y‖) ^ (6 : ℕ))
    (χ : Space → ℝ) (hχ : Continuous χ) (hχ₁ : ∀ x, |1 - χ x| ≤ 1)
    (hPlateau : ∀ x ∈ periodicCell corner,
      ‖scale • F.symm (x - center)‖ < β * scale → χ x = 1) :
    let lift (x : Space) := (scale * Real.sqrt scale) • F (ψ (scale • F.symm (x - center)))
    let wO := periodicTerminalAnnularVelocity O w
    |Real.sqrt scale * cellIntegral corner (fun x => dotVelocity ((1 - χ x) • lift x) (wO x))| ≤
      ((Real.sqrt 3 * E * C) / (β ^ 6 * scale ^ 4)) * Real.sqrt (cellEnergy corner wO) := by
  intro lift wO
  let a := scale * Real.sqrt scale
  let B := a * (E * (C / (β * scale) ^ 6))
  let g (x : Space) := (1 - χ x) • lift x
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hg : Continuous g := (continuous_const.sub hχ).smul
    (continuous_const.smul (F.continuous.comp (hψ.comp
      (continuous_const.smul (F.symm.continuous.comp (continuous_id.sub continuous_const))))))
  have hOutside (x : Space) (hx : x ∈ periodicCell corner) : ‖g x‖ ≤ B := by
    by_cases hNear : ‖scale • F.symm (x - center)‖ < β * scale
    · simpa only [g, hPlateau x hx hNear, sub_self, zero_smul, norm_zero] using hB
    · let y := scale • F.symm (x - center)
      have hY : β * scale ≤ 1 + ‖y‖ := (le_of_not_gt hNear).trans (le_add_of_nonneg_left zero_le_one)
      have hψY : ‖ψ y‖ ≤ C / (β * scale) ^ 6 := (hDecay y).trans
        (div_le_div_of_nonneg_left hC (pow_pos (mul_pos hβ hscale) _) (pow_le_pow_left₀ (by positivity) hY _))
      have hFY : ‖F (ψ y)‖ ≤ E * (C / (β * scale) ^ 6) :=
        (F.toContinuousLinearMap.le_opNorm (ψ y)).trans (mul_le_mul hF hψY (norm_nonneg _) hE)
      change ‖(1 - χ x) • (a • F (ψ y))‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg ha]
      exact (mul_le_of_le_one_left (mul_nonneg ha (norm_nonneg _)) (hχ₁ x)).trans
        (mul_le_mul_of_nonneg_left hFY ha)
  have hEnergy := cellEnergy_le_three_mul_sq_of_norm_le hg corner hOutside
  have hWork := abs_cellIntegral_dotVelocity_le hg (smooth_periodicTerminalAnnularVelocity O w).continuous corner
  change |Real.sqrt scale * cellIntegral corner (fun x => dotVelocity (g x) (wO x))| ≤ _
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ Real.sqrt scale * (Real.sqrt (3 * B ^ 2) * Real.sqrt (cellEnergy corner wO)) :=
      mul_le_mul_of_nonneg_left (hWork.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hEnergy)
        (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_sq hB]
      have hs : Real.sqrt scale * Real.sqrt scale = scale := by rw [← pow_two, Real.sq_sqrt hscale.le]
      calc
        _ = (scale * (Real.sqrt scale * Real.sqrt scale)) *
            ((Real.sqrt 3 * E * C) / (β * scale) ^ 6) * Real.sqrt (cellEnergy corner wO) := by
          dsimp only [B, a]
          ring
        _ = _ := by rw [hs]; field_simp [hscale.ne', hβ.ne']

#print axioms abs_recordedAnnular_terminal_exterior_le_of_plateau
#print axioms exists_recordedAnnular_centered_periodicImage_error_le

end NavierStokes
