import PeriodicRecordedAffineTerminalCellTiling

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NavierStokes

/-- The exact periodization of one Euclidean detector on the physical
    torus. The real or complex detector components use the same shifts. -/
noncomputable def unitCellPeriodization {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (f : Space → E) (x : Space) : E :=
  ∑' n : WaveVector, f (x + periodicCellIntegerShift n)

theorem unitCellPeriodization_periodic {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (f : Space → E) (x : Space) (i : Fin 3) :
    unitCellPeriodization f (x + basis i) = unitCellPeriodization f x := by
  let d : WaveVector := Pi.single i 1
  calc
    _ = ∑' n : WaveVector, f (x + periodicCellIntegerShift (n + d)) := by
      apply tsum_congr
      intro n
      rw [periodicCellIntegerShift_add, show periodicCellIntegerShift d = basis i from
        periodicCellIntegerShift_single i]
      congr 1
      abel
    _ = _ := (Equiv.addRight d).tsum_eq (fun n : WaveVector => f (x + periodicCellIntegerShift n))

private theorem norm_periodizationImage_le_of_decay {E : Type*} [NormedAddCommGroup E]
    {f : Space → E} {C : ℝ} (hC : 0 ≤ C)
    (hdecay : ∀ x, ‖f x‖ ≤ C / (1 + ‖x‖) ^ (6 : ℕ)) {R : ℝ} {x : Space} (hx : ‖x‖ ≤ R)
    (n : WaveVector) :
    ‖f (x + periodicCellIntegerShift n)‖ ≤ (C * (3 + 3 * R) ^ (6 : ℕ)) * (waveWeight 6 n)⁻¹ := by
  let B := 3 + 3 * R
  have hR : 0 ≤ R := (norm_nonneg _).trans hx
  have hB : 0 < B := by dsimp only [B]; positivity
  have hN : ‖periodicCellIntegerShift n‖ ≤ ‖x + periodicCellIntegerShift n‖ + ‖x‖ := by
    simpa only [add_sub_cancel_left] using norm_sub_le (x + periodicCellIntegerShift n) x
  have hs : waveSize n ≤ 3 * ‖periodicCellIntegerShift n‖ := by
    calc
      _ ≤ ∑ _i : Fin 3, ‖periodicCellIntegerShift n‖ :=
        Finset.sum_le_sum fun i _ => norm_le_pi_norm (periodicCellIntegerShift n) i
      _ = _ := by simp [nsmul_eq_mul]
  have hW : (1 + waveSize n) / B ≤ 1 + ‖x + periodicCellIntegerShift n‖ := by
    apply (div_le_iff₀ hB).mpr
    dsimp only [B]
    nlinarith only [hN, hs, hx, mul_nonneg hR (norm_nonneg (x + periodicCellIntegerShift n))]
  have hW₀ : 0 < (1 + waveSize n) / B := div_pos (by positivity [waveSize_nonneg n]) hB
  calc
    _ ≤ C / (1 + ‖x + periodicCellIntegerShift n‖) ^ (6 : ℕ) := hdecay _
    _ ≤ C / ((1 + waveSize n) / B) ^ (6 : ℕ) :=
      div_le_div_of_nonneg_left hC (pow_pos hW₀ _) (pow_le_pow_left₀ hW₀.le hW _)
    _ = _ := by rw [div_pow, div_div_eq_mul_div]; rfl

/-- Sixth-order decay makes periodization locally uniformly summable on
    all of physical space, including the edges of the chosen cell. -/
theorem continuous_unitCellPeriodization_of_decay {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : Space → E} (hf : Continuous f) {C : ℝ} (hC : 0 ≤ C)
    (hdecay : ∀ x, ‖f x‖ ≤ C / (1 + ‖x‖) ^ (6 : ℕ)) : Continuous (unitCellPeriodization f) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let R := ‖x‖ + 1
  let S := {y : Space | ‖y‖ ≤ R}
  have hS : S ∈ 𝓝 x := (continuous_norm.continuousAt.eventually_lt continuousAt_const
    (lt_add_of_pos_right ‖x‖ zero_lt_one)).mono (fun _ hy => hy.le)
  have hSub : Continuous (fun y : S => unitCellPeriodization f y.1) :=
    continuous_tsum (fun n => hf.comp (continuous_subtype_val.add continuous_const))
      (summable_inv_waveWeight_six.mul_left (C * (3 + 3 * R) ^ (6 : ℕ)))
      (fun n y => norm_periodizationImage_le_of_decay hC hdecay y.2 n)
  exact (continuousOn_iff_continuous_restrict.mpr hSub).continuousAt hS

/-- The translates of a decaying Euclidean detector are absolutely
    summable at every physical point. -/
theorem summable_norm_unitCellPeriodization_of_decay {E : Type*} [NormedAddCommGroup E]
    {f : Space → E} {C : ℝ} (hC : 0 ≤ C)
    (hdecay : ∀ x, ‖f x‖ ≤ C / (1 + ‖x‖) ^ (6 : ℕ)) (x : Space) :
    Summable (fun n => ‖f (x + periodicCellIntegerShift n)‖) :=
  (summable_inv_waveWeight_six.mul_left (C * (3 + 3 * ‖x‖) ^ (6 : ℕ))).of_nonneg_of_le (fun _ => norm_nonneg _)
    (norm_periodizationImage_le_of_decay hC hdecay le_rfl)

set_option maxHeartbeats 4400000 in
/-- The Fourier coefficients of the periodized detector are exactly its
    Euclidean character integrals at the integer frequencies. -/
theorem periodicFourierCoeff_unitCellPeriodization {f : Space → ℂ}
    (hf : Continuous f) (hfi : Integrable f) (corner : Space) (k : WaveVector) :
    periodicFourierCoeff (unitCellPeriodization f) k = ∫ x : Space, modeCharacter (-k) x * f x := by
  rw [periodicFourierCoeff_eq_cellIntegral (unitCellPeriodization_periodic f) k corner]
  let G (x : Space) := modeCharacter (-k) x * f x
  let g (n : WaveVector) (x : Space) := modeCharacter (-k) x * f (x + periodicCellIntegerShift n)
  let μ := (volume : Measure Space).restrict (periodizationCell corner)
  have hG : Continuous G := (smooth_modeCharacter _).continuous.mul hf
  have hGi : Integrable G := hfi.norm.mono' hG.aestronglyMeasurable (Eventually.of_forall fun x => by
    simp only [G, norm_mul, norm_modeCharacter, one_mul, le_refl])
  have hg (n : WaveVector) : Continuous (g n) :=
    (smooth_modeCharacter _).continuous.mul (hf.comp (continuous_id.add continuous_const))
  have hMass : (∑' n, ∫⁻ x, ‖g n x‖ₑ ∂μ) ≠ ⊤ := by
    have hEq (n : WaveVector) (x : Space) : ‖g n x‖ₑ = ‖f (x + periodicCellIntegerShift n)‖ₑ := by
      simp only [← ofReal_norm, g, norm_mul, norm_modeCharacter, one_mul]
    simp only [hEq, μ]
    rw [← lintegral_eq_tsum_periodizationCell hf.enorm.measurable]
    exact hfi.hasFiniteIntegral.ne
  have hT : (∫ x, modeCharacter (-k) x • unitCellPeriodization f x ∂μ) =
      ∑' n, ∫ x, g n x ∂μ := by
    simp only [unitCellPeriodization, smul_eq_mul, ← tsum_mul_left]
    exact integral_tsum (fun n => (hg n).aestronglyMeasurable) hMass
  refine hT.trans (Eq.trans ?_ (integral_eq_tsum_periodizationCell hGi corner).symm)
  apply tsum_congr
  intro n
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    have hPhase : modeCharacter (-k) (x + periodicCellIntegerShift n) = modeCharacter (-k) x :=
      periodic_integer_translate (modeCharacter_periodic (-k)) n x
    simp only [G, g, hPhase]

/-- A smooth annular detector with the prescribed character samples
    periodizes to the original finite Fourier polynomial pointwise. -/
theorem unitCellPeriodization_eq_sum_of_character_samples {f : Space → ℂ}
    (hf : Continuous f) (hfi : Integrable f) {C : ℝ} (hC : 0 ≤ C)
    (hdecay : ∀ x, ‖f x‖ ≤ C / (1 + ‖x‖) ^ (6 : ℕ))
    (D : Finset WaveVector) (v : WaveVector → ℂ)
    (hSample : ∀ k, (∫ x : Space, modeCharacter (-k) x * f x) = if k ∈ D then v k else 0)
    (x : Space) : unitCellPeriodization f x = ∑ k ∈ D, v k * modeCharacter k x := by
  have hCoeff (k : WaveVector) : periodicFourierCoeff (unitCellPeriodization f) k =
      if k ∈ D then v k else 0 :=
    (periodicFourierCoeff_unitCellPeriodization hf hfi 0 k).trans (hSample k)
  have hs : Summable (periodicFourierCoeff (unitCellPeriodization f)) :=
    summable_of_ne_finset_zero (s := D) (fun k hk => by simp only [hCoeff, if_neg hk])
  rw [← tsum_periodicFourierCoeff_eq (unitCellPeriodization_periodic f)
    (continuous_unitCellPeriodization_of_decay hf hC hdecay) hs x]
  rw [tsum_eq_sum (s := D) (fun k hk => by simp only [hCoeff, if_neg hk, zero_mul])]
  exact Finset.sum_congr rfl fun k hk => by rw [hCoeff, if_pos hk]

#print axioms unitCellPeriodization_periodic
#print axioms continuous_unitCellPeriodization_of_decay
#print axioms summable_norm_unitCellPeriodization_of_decay
#print axioms periodicFourierCoeff_unitCellPeriodization
#print axioms unitCellPeriodization_eq_sum_of_character_samples

end NavierStokes
