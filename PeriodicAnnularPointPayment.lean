import PeriodicCoreStopping
import PeriodicRecordedAffineTerminalExterior

open Filter MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

private theorem norm_periodicTerminalAnnularVelocity_le_fourierMass
    (w : Space → Space) (O : Finset WaveVector) (x : Space) :
    ‖periodicTerminalAnnularVelocity O w x‖ ≤ ∑ k ∈ O, ‖velocityFourierCoeff w k‖ := by
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mpr
  intro i
  rw [Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ?_
  unfold scalarPolynomial
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by
    rw [norm_mul, norm_modeCharacter, mul_one]
    exact norm_le_pi_norm (velocityFourierCoeff w k) i)

/-- The fixed annular section has a uniform point bound in terms of
    its uncut Fourier energy and its frequency radius. -/
theorem norm_sq_periodicTerminalAnnularVelocity_le_modeEnergy
    {a : ℝ} (ha : 1 ≤ a) (w : Space → Space) (O : Finset WaveVector)
    (hzero : 0 ∉ O) (hO : ∀ k ∈ O, frequencyMagnitude k ≤ 4 * a)
    (center : Space) :
    ‖periodicTerminalAnnularVelocity O w center‖ ^ 2 ≤ 8000 * a ^ 3 * ∑ k ∈ O, velocityModeEnergy w k := by
  let e := ∑ k ∈ O, velocityModeEnergy w k
  have he : 0 ≤ e := Finset.sum_nonneg fun k _ => velocityModeEnergy_nonneg w k
  have hSub : O ⊆ annularCutoffModes (4 * a) := by
    intro k hk
    exact mem_annularCutoffModes.mpr ⟨fun h => hzero (h ▸ hk), hO k hk⟩
  have hCard : (O.card : ℝ) ≤ 8000 * a ^ 3 := by
    exact ((by exact_mod_cast Finset.card_le_card hSub : (O.card : ℝ) ≤ (annularCutoffModes (4 * a)).card).trans
      (annularCutoffModes_card_le (by linarith only [ha]))).trans_eq (by ring)
  exact (pow_le_pow_left₀ (norm_nonneg _)
    (norm_periodicTerminalAnnularVelocity_le_fourierMass w O center) 2).trans
    ((fourierMass_finset_sq_le_card_mul_modeEnergy w O).trans (mul_le_mul_of_nonneg_right hCard he))

theorem norm_periodicTerminalAnnularVelocity_le_of_normalizedEnergy
    {a A : ℝ} (ha : 1 ≤ a) (hA : 0 ≤ A) (w : Space → Space) (O : Finset WaveVector)
    (hzero : 0 ∉ O) (hO : ∀ k ∈ O, frequencyMagnitude k ≤ 4 * a)
    (hEnergy : a * ∑ k ∈ O, velocityModeEnergy w k ≤ A ^ 2) (center : Space) :
    ‖periodicTerminalAnnularVelocity O w center‖ ≤ (100 * A) * a := by
  have hScale : 0 ≤ a := zero_le_one.trans ha
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ 8000 * a ^ 3 * ∑ k ∈ O, velocityModeEnergy w k :=
      norm_sq_periodicTerminalAnnularVelocity_le_modeEnergy ha w O hzero hO center
    _ = (8000 * a ^ 2) * (a * ∑ k ∈ O, velocityModeEnergy w k) := by ring
    _ ≤ (8000 * a ^ 2) * A ^ 2 := mul_le_mul_of_nonneg_left hEnergy (by positivity)
    _ ≤ _ := by nlinarith only [mul_nonneg (sq_nonneg a) (sq_nonneg A)]

/-- A point at critical amplitude forces a fixed normalized energy on the
    exact finite section that produced the point. -/
theorem annular_modeEnergy_ge_of_periodicTerminalPoint
    {a c : ℝ} (ha : 1 ≤ a) (hc : 0 < c) (w : Space → Space) (O : Finset WaveVector)
    (hzero : 0 ∉ O) (hO : ∀ k ∈ O, frequencyMagnitude k ≤ 4 * a)
    (center : Space) (hpoint : c * a ≤ ‖periodicTerminalAnnularVelocity O w center‖) :
    (c / 100) ^ 2 ≤ a * ∑ k ∈ O, velocityModeEnergy w k := by
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  let e := ∑ k ∈ O, velocityModeEnergy w k
  have he : 0 ≤ e := Finset.sum_nonneg fun k _ => velocityModeEnergy_nonneg w k
  have hSq : (c * a) ^ 2 ≤ 8000 * a ^ 3 * e :=
    (pow_le_pow_left₀ (mul_nonneg hc.le ha₀.le) hpoint 2).trans
      (norm_sq_periodicTerminalAnnularVelocity_le_modeEnergy ha w O hzero hO center)
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos ha₀)
  calc
    _ ≤ (c * a) ^ 2 / 10000 := by ring_nf; rfl
    _ ≤ (8000 * a ^ 3 * e) / 10000 := div_le_div_of_nonneg_right hSq (by norm_num)
    _ ≤ _ := by
      change 8000 * a ^ 3 * e / 10000 ≤ (a * e) * a ^ 2
      nlinarith only [mul_nonneg (pow_nonneg ha₀.le 3) he]

/-- A fixed physical debit for either the prescribed point or an earlier
    crossing of the whole section's energy cap. -/
noncomputable def annularPointPayment (ν c : ℝ) : ℝ :=
  min (annularCorePayment ν (2 * (c / 100)))
    (periodicCoreCrossingPayment ν 1 4 (c / 100) 0 (Real.log 4 / ν))

theorem annularPointPayment_pos {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c) :
    0 < annularPointPayment ν c := by
  exact lt_min (annularCorePayment_pos hν (by positivity))
    (periodicCoreCrossingPayment_pos hν (by norm_num) (by norm_num) (by positivity) le_rfl
      (div_pos (Real.log_pos (by norm_num)) hν))

set_option maxHeartbeats 3700000 in
/-- The exact section at a critical point pays on a short physical
    interval ending at the point as long as it stays within the energy
    cap. A cap failure gives a strictly earlier paid energy crossing of
    the same section. -/
theorem SolvesOn.exists_paid_annularPoint_or_earlierEnergyCrossing
    {T ν r c : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hν : 0 < ν) (hr : r ∈ Ico 0 T) (hc : 0 < c) (base : Space) :
    ∃ Λ ≥ (1 : ℝ), ∀ a ≥ Λ, ∀ O : Finset WaveVector, (0 : WaveVector) ∉ O →
      (∀ k ∈ O, a ≤ frequencyMagnitude k) → (∀ k ∈ O, frequencyMagnitude k ≤ 4 * a) →
      ∀ {t : ℝ}, r ≤ t → t < T → ∀ center : Space,
      c * a ≤ ‖periodicTerminalAnnularVelocity O (fun x => u (x, t)) center‖ →
      let E (τ : ℝ) := a * ∑ k ∈ O, velocityModeEnergy (fun x => u (x, τ)) k
      ∃ w : PaidStoppingInterval (dissipationMeasure T ν base u) T (annularPointPayment ν c),
        r < w.left ∧ w.scale = a ∧ a ^ 2 * (w.right - w.left) ≤ Real.log 4 / ν ∧
        ((w.right = t ∧ ∀ τ ∈ Icc r t, E τ ≤ (2 * (c / 100)) ^ 2) ∨
          (w.right < t ∧ E w.right = (2 * (c / 100)) ^ 2)) := by
  let δ := c / 100
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨Λ, hΛ, hSmall⟩ := hu.exists_small_band_reset hr (sq_pos_of_pos hδ)
  refine ⟨Λ, hΛ, ?_⟩
  intro a ha O hO hlo hhi t hrt htT center hpoint E
  have ha₁ : 1 ≤ a := hΛ.trans ha
  have ha₀ : 0 < a := zero_lt_one.trans_le ha₁
  have hReset : 4 * E r < δ ^ 2 :=
    (hSmall a O ha hlo).trans_le (div_le_self (sq_nonneg δ) ha₁)
  have hHit : δ ^ 2 ≤ E t :=
    annular_modeEnergy_ge_of_periodicTerminalPoint ha₁ hc (fun x => u (x, t)) O hO hhi center hpoint
  by_cases hCap : ∀ τ ∈ Icc r t, E τ ≤ (2 * δ) ^ 2
  · have hS : Real.log (2 * (2 * δ) / δ) / (ν * (1 : ℝ) ^ 2) = Real.log 4 / ν := by
      congr 1
      · rw [show 2 * (2 * δ) / δ = 4 by field_simp [hδ.ne']; ring]
      · ring
    obtain ⟨w, hLeft, hRight, hScale, hWidth⟩ := hu.exists_paid_annular_interval_ending_at_guarded_observation
      hmean hν ha₀ hδ (by linarith only [hδ]) hr.1 hrt htT O hO (ρ := 1) (R := 4) (by norm_num) (by norm_num)
      (fun k hk => by simpa only [one_mul] using hlo k hk) hhi base hReset hHit hCap
    have hCharge : annularPointPayment ν c * w.scale⁻¹ ≤ (dissipationMeasure T ν base u (Ioc w.left w.right)).toReal :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (inv_nonneg.mpr w.scalePositive.le)).trans
        (by simpa only [hS] using w.payment)
    exact ⟨⟨w.left, w.right, w.scale, w.leftNonneg, w.leftLtRight, w.rightLtTerminal, w.scalePositive, hCharge⟩,
      hLeft, hScale, hWidth.trans_eq hS, Or.inl ⟨hRight, hCap⟩⟩
  · push Not at hCap
    obtain ⟨s, hs, hHit'⟩ := hCap
    have hReset' : 4 * E r < (2 * δ) ^ 2 := hReset.trans_le
      (pow_le_pow_left₀ hδ.le (by linarith only [hδ]) 2)
    obtain ⟨w, hLeft, hRight, hScale, hEnergy, _, hWidth⟩ :=
      hu.exists_paid_annular_core_interval_of_small_reset_with_prefix hmean hν ha₀ (by positivity : 0 < 2 * δ)
        hr.1 hs.1 (hs.2.trans_lt htT) O hO hlo hhi base hReset' hHit'.le
    have hE : (2 * δ) ^ 2 = E w.right := by simpa only [hScale] using hEnergy
    have hEarlier : w.right < t := (lt_of_le_of_ne hRight (fun heq => hHit'.not_ge (heq ▸ hE.ge))).trans_le hs.2
    have hCharge : annularPointPayment ν c * w.scale⁻¹ ≤ (dissipationMeasure T ν base u (Ioc w.left w.right)).toReal :=
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (inv_nonneg.mpr w.scalePositive.le)).trans w.payment
    exact ⟨⟨w.left, w.right, w.scale, w.leftNonneg, w.leftLtRight, w.rightLtTerminal, w.scalePositive, hCharge⟩,
      hLeft, hScale, hWidth.trans (div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) (by norm_num)) hν.le),
      Or.inr ⟨hEarlier, hE.symm⟩⟩

#print axioms annular_modeEnergy_ge_of_periodicTerminalPoint
#print axioms SolvesOn.exists_paid_annularPoint_or_earlierEnergyCrossing

end NavierStokes
