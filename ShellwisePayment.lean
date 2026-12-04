import FourierDetectorContinuity

/-!
# Dissipation for positive input-shell charges

The cutoff resolves the signed interaction by its larger input frequency.
Each shell charge is the positive part of the real pairing after applying
one common phase. The weighted estimate uses the gradient budget once for
the entire shell family.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace NavierStokes

noncomputable def normalizedInputShellPairing (S : Finset WaveVector) (scale origin ratio : ℝ)
    (u : Velocity) (G : ℝ → WaveVector → ComplexVelocity) (j : ℕ) (τ : ℝ) : ℂ :=
  let c := velocityFourierCoeff (fun x => u (x, physicalTime scale origin τ))
  fourierOutputPairing S (inputShellConvection ((2 : ℝ) ^ j * (ratio * scale))
    (2 ^ (j + 1) * (ratio * scale)) c) (G τ)

noncomputable def normalizedInputShellCharge (S : Finset WaveVector) (scale origin ratio r s : ℝ)
    (u : Velocity) (G : ℝ → WaveVector → ComplexVelocity) (phase : ℂ) (j : ℕ) : ℝ :=
  max 0 (phase * ∫ τ in Ioc (normalizedTime scale origin r) (normalizedTime scale origin s),
    normalizedInputShellPairing S scale origin ratio u G j τ).re

theorem normalizedInputShellPairing_eq_high_sub {T ν scale origin ratio τ : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (ht : physicalTime scale origin τ ∈ Ico 0 T) (hscale : 0 ≤ scale) (hratio : 0 ≤ ratio)
    (S : Finset WaveVector) (G : ℝ → WaveVector → ComplexVelocity) (j : ℕ) :
    normalizedInputShellPairing S scale origin ratio u G j τ =
      normalizedHighInputPairing S scale origin (2 ^ j * ratio) u G τ -
      normalizedHighInputPairing S scale origin (2 ^ (j + 1) * ratio) u G τ := by
  let w (x : Space) := u (x, physicalTime scale origin τ)
  let c := velocityFourierCoeff w
  let lower := (2 : ℝ) ^ j * (ratio * scale)
  let upper := (2 : ℝ) ^ (j + 1) * (ratio * scale)
  have hw := hu.smoothPeriodicSolenoidal_slice ht
  have hc : Summable (fun k => ‖c k‖) := by
    simpa only [c, waveWeight, pow_zero, one_mul] using summable_weighted_velocityFourierCoeff hw 0
  have hle : lower ≤ upper := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)) (mul_nonneg hratio hscale)
  have heq : highInputConvection lower c = inputShellConvection lower upper c + highInputConvection upper c :=
    funext (highInputConvection_eq_shell_add_high hc hle)
  simp only [normalizedInputShellPairing, normalizedHighInputPairing, mul_assoc]
  change fourierOutputPairing S (inputShellConvection lower upper c) (G τ) =
    fourierOutputPairing S (highInputConvection lower c) (G τ) -
      fourierOutputPairing S (highInputConvection upper c) (G τ)
  rw [heq, fourierOutputPairing_add, add_sub_cancel_right]

set_option maxHeartbeats 1100000 in
theorem sum_weighted_norm_normalizedInputShellPairing_le {T ν scale origin ratio B K τ : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hscale : 0 < scale) (hratio : 0 < ratio) (hB : 0 ≤ B) (hsep : 2 * B ≤ ratio)
    (ht : physicalTime scale origin τ ∈ Ico 0 T) (S : Finset WaveVector)
    (hS : ∀ k ∈ S, frequencyMagnitude k ≤ B * scale)
    (G : ℝ → WaveVector → ComplexVelocity) (hG : (∑ k ∈ S, ‖G τ k‖) ≤ K) (base : Space) (J : Finset ℕ) :
    (∑ j ∈ J, ((2 : ℝ) ^ j) ^ 2 * ‖normalizedInputShellPairing S scale origin ratio u G j τ‖) ≤
      (144 * B * K / ratio ^ 2) * normalizedGradientIntegral scale origin base (fun _ => 0)
        (fun _ => ContinuousLinearEquiv.refl ℝ Space) u τ := by
  let w (x : Space) := u (x, physicalTime scale origin τ)
  let c := velocityFourierCoeff w
  let E := cellIntegral base (gradientSquared w)
  let R := ratio * scale
  let C := (48 * (B * scale) / R ^ 2) * E
  let V (j : ℕ) := inputShellConvection ((2 : ℝ) ^ j * R) (2 ^ (j + 1) * R) c
  let W (j : ℕ) := ((2 : ℝ) ^ j) ^ 2
  have hw := hu.smoothPeriodicSolenoidal_slice ht
  have hc : Summable (fun l => ‖c l‖) := by
    simpa only [c, waveWeight, pow_zero, one_mul] using summable_weighted_velocityFourierCoeff hw 0
  obtain ⟨hgrad, hE⟩ := modeGradientPower_of_velocity hw.1 hw.2.1 base
  have hE₀ : 0 ≤ E := integral_nonneg (gradientSquared_nonneg w)
  have hC (k : WaveVector) (hk : k ∈ S) : ∑ j ∈ J, W j * ‖V j k‖ ≤ C := by
    have hk' : 2 * frequencyMagnitude k ≤ R := by
      have h := mul_le_mul_of_nonneg_right hsep hscale.le
      dsimp only [R]
      nlinarith only [h, hS k hk]
    calc
      _ ≤ (48 * frequencyMagnitude k / R ^ 2) * ∑' l, modeGradientPower c l :=
        sum_weighted_norm_dyadicInputShellConvection_le hc hgrad (mul_pos hratio hscale) J k
          (fun j _ => hk'.trans (le_mul_of_one_le_left (mul_nonneg hratio.le hscale.le) (one_le_pow₀ (by norm_num))))
      _ ≤ (48 * frequencyMagnitude k / R ^ 2) * E :=
        mul_le_mul_of_nonneg_left hE (div_nonneg (mul_nonneg (by norm_num) (frequencyMagnitude_nonneg _)) (sq_nonneg _))
      _ ≤ C := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hS k hk) (by norm_num)) (sq_nonneg _)) hE₀
  change (∑ j ∈ J, W j * ‖fourierOutputPairing S (V j) (G τ)‖) ≤ _
  calc
    _ ≤ ∑ j ∈ J, ∑ k ∈ S, W j * (3 * (‖V j k‖ * ‖G τ k‖)) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (norm_fourierOutputPairing_le_sum (V j) (G τ)) (sq_nonneg _)
    _ = ∑ k ∈ S, ∑ j ∈ J, W j * (3 * (‖V j k‖ * ‖G τ k‖)) := Finset.sum_comm
    _ = ∑ k ∈ S, (3 * (∑ j ∈ J, W j * ‖V j k‖)) * ‖G τ k‖ := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j hj => by ring
    _ ≤ ∑ k ∈ S, (3 * C) * ‖G τ k‖ := Finset.sum_le_sum fun k hk =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC k hk) (by norm_num)) (norm_nonneg _)
    _ ≤ (3 * C) * K := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hG (by dsimp only [C]; positivity)
    _ = (144 * B * K / ratio ^ 2) * (scale⁻¹ * E) := by
      dsimp only [C, R]
      field_simp [hscale.ne', hratio.ne']
      ring
    _ = _ := by
      rw [normalizedGradientIntegral_refl_eq hu.velocitySmooth hscale ht,
        dissipationDensity_slice (hu.velocitySmooth.differentiableOn (by simp)) ht, one_mul]

set_option maxHeartbeats 1400000 in
/-- The physical gradient budget bounds the weighted sum of positive
    signed shell charges on any finite shell list. -/
theorem sum_weighted_normalizedInputShellCharge_le {T ν scale origin r s ratio B K : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hscale : 0 < scale) (hratio : 0 < ratio) (hB : 0 ≤ B) (hsep : 2 * B ≤ ratio)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (base : Space) (S : Finset WaveVector)
    (hS : ∀ k ∈ S, frequencyMagnitude k ≤ B * scale) (G : ℝ → WaveVector → ComplexVelocity)
    (phase : ℂ) (hphase : ‖phase‖ ≤ 1) (J : Finset ℕ)
    (hcont : ∀ k ∈ S, ContinuousOn (fun τ => G τ k) (Icc (normalizedTime scale origin r) (normalizedTime scale origin s)))
    (hG : ∀ᵐ τ ∂volume.restrict (Ioc (normalizedTime scale origin r) (normalizedTime scale origin s)),
      (∑ k ∈ S, ‖G τ k‖) ≤ K) :
    (∑ j ∈ J, ((2 : ℝ) ^ j) ^ 2 * normalizedInputShellCharge S scale origin ratio r s u G phase j) ≤
      (144 * B * K / ratio ^ 2) * scale * ((dissipationMeasure T ν base u (Ioc r s)).toReal / ν) := by
  let I := Ioc (normalizedTime scale origin r) (normalizedTime scale origin s)
  let H := normalizedInputShellPairing S scale origin ratio u G
  let W (j : ℕ) := ((2 : ℝ) ^ j) ^ 2
  let D := normalizedGradientIntegral scale origin base (fun _ => 0) (fun _ => ContinuousLinearEquiv.refl ℝ Space) u
  let C := 144 * B * K / ratio ^ 2
  have hD := normalizedGradientIntegral_integrableOn_refl (origin := origin) hu.velocitySmooth hscale hr hrs hs base (fun _ => 0)
  have hae : ∀ᵐ τ ∂volume.restrict I, τ ∈ I := ae_restrict_mem (show MeasurableSet I from measurableSet_Ioc)
  have hH (j : ℕ) : IntegrableOn (H j) I := by
    have hlow := (hu.integrableOn_normalizedConvectionPairings (ratio := 2 ^ j * ratio) hscale.ne' hr hs S G hcont).2
    have hhigh := (hu.integrableOn_normalizedConvectionPairings (ratio := 2 ^ (j + 1) * ratio) hscale.ne' hr hs S G hcont).2
    apply (hlow.sub hhigh).congr
    filter_upwards [hae] with τ hτ
    exact (normalizedInputShellPairing_eq_high_sub hu
      (physicalTime_mem_Ico hscale.ne' hr hs (Ioc_subset_Icc_self hτ)) hscale.le hratio.le S G j).symm
  have hcharge (j : ℕ) : normalizedInputShellCharge S scale origin ratio r s u G phase j ≤ ∫ τ in I, ‖H j τ‖ := by
    apply max_le (integral_nonneg fun _ => norm_nonneg _)
    calc
      _ ≤ ‖phase * ∫ τ in I, H j τ‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
      _ ≤ ‖∫ τ in I, H j τ‖ := by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) hphase
      _ ≤ _ := norm_integral_le_integral_norm _
  have hsum : (∫ τ in I, ∑ j ∈ J, W j * ‖H j τ‖) ≤ ∫ τ in I, C * D τ := by
    apply integral_mono_ae (integrable_finset_sum _ (fun j _ => (hH j).norm.const_mul _)) (hD.const_mul C)
    filter_upwards [hae, hG] with τ hτ hGτ
    exact sum_weighted_norm_normalizedInputShellPairing_le hu hscale hratio hB hsep
      (physicalTime_mem_Ico hscale.ne' hr hs (Ioc_subset_Icc_self hτ)) S hS G hGτ base J
  calc
    _ ≤ ∑ j ∈ J, W j * (∫ τ in I, ‖H j τ‖) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hcharge j) (sq_nonneg _)
    _ = ∫ τ in I, ∑ j ∈ J, W j * ‖H j τ‖ := by
      rw [integral_finset_sum _ (fun j _ => (hH j).norm.const_mul (W j))]
      simp only [integral_const_mul]
    _ ≤ _ := hsum
    _ = _ := by
      rw [integral_const_mul, normalizedDissipation_integral_eq_refl hu.velocitySmooth hν hscale hr hrs hs base (fun _ => 0)]
      exact (mul_assoc _ _ _).symm

/-- The entire positive shell tail is summable, including the case of
    infinitely many nonzero high shells on the block. -/
theorem summable_normalizedInputShellCharge_with_bound {T ν scale origin r s ratio B K : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hscale : 0 < scale) (hratio : 0 < ratio) (hB : 0 ≤ B) (hsep : 2 * B ≤ ratio)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (base : Space) (S : Finset WaveVector)
    (hS : ∀ k ∈ S, frequencyMagnitude k ≤ B * scale) (G : ℝ → WaveVector → ComplexVelocity)
    (phase : ℂ) (hphase : ‖phase‖ ≤ 1)
    (hcont : ∀ k ∈ S, ContinuousOn (fun τ => G τ k) (Icc (normalizedTime scale origin r) (normalizedTime scale origin s)))
    (hG : ∀ᵐ τ ∂volume.restrict (Ioc (normalizedTime scale origin r) (normalizedTime scale origin s)),
      (∑ k ∈ S, ‖G τ k‖) ≤ K) :
    let charge := normalizedInputShellCharge S scale origin ratio r s u G phase
    Summable charge ∧ (∑' j, charge j) ≤
      (144 * B * K / ratio ^ 2) * scale * ((dissipationMeasure T ν base u (Ioc r s)).toReal / ν) := by
  intro charge
  have hcharge (j : ℕ) : 0 ≤ charge j := le_max_left _ _
  have hsum (J : Finset ℕ) : (∑ j ∈ J, charge j) ≤
      (144 * B * K / ratio ^ 2) * scale * ((dissipationMeasure T ν base u (Ioc r s)).toReal / ν) := by
    refine (Finset.sum_le_sum (fun j _ => le_mul_of_one_le_left (hcharge j) ?_)).trans
      (sum_weighted_normalizedInputShellCharge_le hu hν hscale hratio hB hsep
        hr hrs hs base S hS G phase hphase J hcont hG)
    exact one_le_pow₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  exact ⟨summable_of_sum_le hcharge hsum, Real.tsum_le_of_sum_le hcharge hsum⟩

set_option maxHeartbeats 1800000 in
/-- The positive shells with one fixed phase dominate that phase's signed
    high-input work. The term beyond a finite shell sum tends to zero. -/
theorem signedHighInputWork_le_tsum_normalizedInputShellCharge {T ν scale origin r s ratio B K : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hscale : 0 < scale) (hratio : 0 < ratio) (hB : 0 ≤ B) (hsep : 2 * B ≤ ratio)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (base : Space) (S : Finset WaveVector)
    (hS : ∀ k ∈ S, frequencyMagnitude k ≤ B * scale) (G : ℝ → WaveVector → ComplexVelocity)
    (phase : ℂ) (hphase : ‖phase‖ ≤ 1)
    (hcont : ∀ k ∈ S, ContinuousOn (fun τ => G τ k) (Icc (normalizedTime scale origin r) (normalizedTime scale origin s)))
    (hG : ∀ᵐ τ ∂volume.restrict (Ioc (normalizedTime scale origin r) (normalizedTime scale origin s)),
      (∑ k ∈ S, ‖G τ k‖) ≤ K) :
    (phase * ∫ τ in Ioc (normalizedTime scale origin r) (normalizedTime scale origin s),
      normalizedHighInputPairing S scale origin ratio u G τ).re ≤
      ∑' j, normalizedInputShellCharge S scale origin ratio r s u G phase j := by
  let I := Ioc (normalizedTime scale origin r) (normalizedTime scale origin s)
  let R (j : ℕ) := (2 : ℝ) ^ j * ratio
  let H (j : ℕ) := normalizedHighInputPairing S scale origin (R j) u G
  let Z (j : ℕ) : ℂ := ∫ τ in I, H j τ
  let Q (j : ℕ) : ℂ := ∫ τ in I, normalizedInputShellPairing S scale origin ratio u G j τ
  let charge := normalizedInputShellCharge S scale origin ratio r s u G phase
  let budget := (144 * B * K / ratio ^ 2) * scale * ((dissipationMeasure T ν base u (Ioc r s)).toReal / ν)
  have hI (j : ℕ) : IntegrableOn (H j) I :=
    (hu.integrableOn_normalizedConvectionPairings (ratio := R j) hscale.ne' hr hs S G hcont).2
  have hQ (j : ℕ) : Q j = Z j - Z (j + 1) := by
    refine (integral_congr_ae ?_).trans (integral_sub (hI j) (hI (j + 1)))
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Ioc)] with τ hτ
    exact normalizedInputShellPairing_eq_high_sub hu
      (physicalTime_mem_Ico hscale.ne' hr hs (Ioc_subset_Icc_self hτ)) hscale.le hratio.le S G j
  have htel (N : ℕ) : (∑ j ∈ Finset.range N, Q j) = Z 0 - Z N := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih, hQ]; ring
  have hnorm (N : ℕ) : ‖Z N‖ ≤ budget * (1 / 4 : ℝ) ^ N := by
    have hR₁ : ratio ≤ R N := le_mul_of_one_le_left hratio.le (one_le_pow₀ (by norm_num))
    have hbound := highInputCharge_le_physical_dissipation hu hν hscale (hratio.trans_le hR₁) hB
      (hsep.trans hR₁) hr hrs hs base S hS G (hI N) hG
    refine hbound.trans_eq ?_
    dsimp only [R, budget]
    rw [mul_pow, show ((2 : ℝ) ^ N) ^ 2 = (4 : ℝ) ^ N by
      rw [← pow_mul, Nat.mul_comm N 2, pow_mul]; norm_num, div_pow, one_pow]
    field_simp [hratio.ne', pow_ne_zero N (by norm_num : (4 : ℝ) ≠ 0)]
  have hvanish : Tendsto (fun N => ‖Z N‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => norm_nonneg _) hnorm ?_
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1)).const_mul budget
  have hsum := (summable_normalizedInputShellCharge_with_bound hu hν hscale hratio hB hsep hr hrs hs base
    S hS G phase hphase hcont hG).1
  have hpartial (N : ℕ) : (phase * Z 0).re ≤ (∑' j, charge j) + ‖Z N‖ := by
    have htail : (phase * Z N).re ≤ ‖Z N‖ := by
      refine (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hphase
    have hreal : (∑ j ∈ Finset.range N, (phase * Q j).re) = (phase * Z 0).re - (phase * Z N).re := by
      rw [← Complex.re_sum, ← Finset.mul_sum, htel, mul_sub, Complex.sub_re]
    have hle : (∑ j ∈ Finset.range N, (phase * Q j).re) ≤ ∑' j, charge j :=
      (Finset.sum_le_sum (g := charge) fun j _ => le_max_right (0 : ℝ) _).trans
        (hsum.sum_le_tsum _ fun _ _ => le_max_left _ _)
    linarith only [hreal, hle, htail]
  have hlim : Tendsto (fun N => (∑' j, charge j) + ‖Z N‖) atTop (𝓝 (∑' j, charge j)) := by
    simpa only [add_zero] using hvanish.const_add (∑' j, charge j)
  have htotal := le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hpartial)
  simpa only [Z, H, R, pow_zero, one_mul] using htotal

set_option maxHeartbeats 1700000 in
/-- A bound on the positive high-input shells preserves the charge of the
    full detector with the same phase after truncating both inputs. -/
theorem signedLowInputCharge_of_small_shell_payment {T ν scale origin r s ratio B K d : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hscale : 0 < scale) (hratio : 0 < ratio) (hB : 0 ≤ B) (hsep : 2 * B ≤ ratio)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (base : Space) (S : Finset WaveVector)
    (hS : ∀ k ∈ S, frequencyMagnitude k ≤ B * scale) (G : ℝ → WaveVector → ComplexVelocity)
    (hcont : ∀ k ∈ S, ContinuousOn (fun τ => G τ k) (Icc (normalizedTime scale origin r) (normalizedTime scale origin s)))
    (hG : ∀ᵐ τ ∂volume.restrict (Ioc (normalizedTime scale origin r) (normalizedTime scale origin s)),
      (∑ k ∈ S, ‖G τ k‖) ≤ K) (hd : 0 < d) :
    let I := Ioc (normalizedTime scale origin r) (normalizedTime scale origin s)
    let F := normalizedConvectionPairing S scale origin u G
    let L := normalizedLowInputPairing S scale origin ratio u G
    let budget := (144 * B * K / ratio ^ 2) * scale * ((dissipationMeasure T ν base u (Ioc r s)).toReal / ν)
    d ≤ ‖∫ τ in I, F τ‖ → budget ≤ d / 2 →
    ∃ phase : ℂ, ‖phase‖ = 1 ∧
      (phase * ∫ τ in I, F τ).re = ‖∫ τ in I, F τ‖ ∧
      d / 2 ≤ (phase * ∫ τ in I, L τ).re ∧
      let shell := normalizedInputShellCharge S scale origin ratio r s u G phase
      Summable shell ∧ (∑' j, shell j) ≤ budget := by
  intro I F L budget hfull hbudget
  let H := normalizedHighInputPairing S scale origin ratio u G
  obtain ⟨hF, hH⟩ := hu.integrableOn_normalizedConvectionPairings (ratio := ratio) hscale.ne' hr hs S G hcont
  have hsplit : ∀ᵐ τ ∂volume.restrict I, F τ = L τ + H τ := by
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Ioc)] with τ hτ
    exact normalizedConvectionPairing_eq_low_add_high hu
      (physicalTime_mem_Ico hscale.ne' hr hs (Ioc_subset_Icc_self hτ)) S G
  have hL : IntegrableOn L I := by
    apply (hF.sub hH).congr
    filter_upwards [hsplit] with τ heq
    change F τ - H τ = L τ
    rw [heq, add_sub_cancel_right]
  have hIntegral : (∫ τ in I, F τ) = (∫ τ in I, L τ) + ∫ τ in I, H τ :=
    (integral_congr_ae hsplit).trans (integral_add hL hH)
  let z := ∫ τ in I, F τ
  have hz : 0 < ‖z‖ := hd.trans_le hfull
  have hzC : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  let phase : ℂ := ((‖z‖ : ℝ) : ℂ)⁻¹ * (starRingEnd ℂ) z
  have hphase : ‖phase‖ = 1 := by
    dsimp only [phase]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz, Complex.norm_conj, inv_mul_cancel₀ hz.ne']
  have hnorming : (phase * z).re = ‖z‖ := by
    have heq : phase * z = (‖z‖ : ℂ) := by
      dsimp only [phase]
      rw [mul_assoc, mul_comm ((starRingEnd ℂ) z) z, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      field_simp [hzC]
    rw [heq, Complex.ofReal_re]
  obtain ⟨hsummable, htail⟩ := summable_normalizedInputShellCharge_with_bound hu hν hscale hratio hB hsep
    hr hrs hs base S hS G phase hphase.le hcont hG
  have hhigh : (phase * ∫ τ in I, H τ).re ≤ budget :=
    (signedHighInputWork_le_tsum_normalizedInputShellCharge hu hν hscale hratio hB hsep
      hr hrs hs base S hS G phase hphase.le hcont hG).trans htail
  have hsum : ‖∫ τ in I, F τ‖ = (phase * ∫ τ in I, L τ).re + (phase * ∫ τ in I, H τ).re := by
    calc
      _ = (phase * ∫ τ in I, F τ).re := hnorming.symm
      _ = _ := by rw [hIntegral, mul_add, Complex.add_re]
  exact ⟨phase, hphase, hnorming, by linarith only [hfull, hsum, hhigh, hbudget], hsummable, htail⟩

/-- Positive shell charge above the `scale^(3/2)` input cutoff yields a
    payment with a floor independent of the physical root scale. -/
theorem physical_payment_of_positive_inputShell_charge {T ν scale origin r s B K C d : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hscale : 1 ≤ scale) (hB : 0 < B) (hK : 0 < K) (hC : 2 * B ≤ C)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (base : Space) (S : Finset WaveVector)
    (hS : ∀ k ∈ S, frequencyMagnitude k ≤ B * scale) (G : ℝ → WaveVector → ComplexVelocity)
    (phase : ℂ) (hphase : ‖phase‖ ≤ 1) (J : Finset ℕ)
    (hcont : ∀ k ∈ S, ContinuousOn (fun τ => G τ k) (Icc (normalizedTime scale origin r) (normalizedTime scale origin s)))
    (hG : ∀ᵐ τ ∂volume.restrict (Ioc (normalizedTime scale origin r) (normalizedTime scale origin s)),
      (∑ k ∈ S, ‖G τ k‖) ≤ K)
    (hcharge : d ≤ ∑ j ∈ J, normalizedInputShellCharge S scale origin (C * Real.sqrt scale) r s u G phase j) :
    ν * d * C ^ 2 / (144 * B * K) ≤ (dissipationMeasure T ν base u (Ioc r s)).toReal := by
  let ratio := C * Real.sqrt scale
  have hscale₀ := zero_lt_one.trans_le hscale
  have hC₀ := (mul_pos (by norm_num : 0 < (2 : ℝ)) hB).trans_le hC
  have hsqrt : 1 ≤ Real.sqrt scale := (Real.le_sqrt zero_le_one hscale₀.le).mpr (by simpa using hscale)
  have hratio : 0 < ratio := mul_pos hC₀ (Real.sqrt_pos.mpr hscale₀)
  have hsep : 2 * B ≤ ratio := hC.trans (le_mul_of_one_le_right hC₀.le hsqrt)
  have hweighted := sum_weighted_normalizedInputShellCharge_le hu hν hscale₀ hratio hB.le hsep
    hr hrs hs base S hS G phase hphase J hcont hG
  have hsum : (∑ j ∈ J, normalizedInputShellCharge S scale origin ratio r s u G phase j) ≤
      ∑ j ∈ J, ((2 : ℝ) ^ j) ^ 2 * normalizedInputShellCharge S scale origin ratio r s u G phase j := by
    apply Finset.sum_le_sum
    intro j _
    apply le_mul_of_one_le_left (le_max_left _ _)
    exact one_le_pow₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hdom := hcharge.trans (hsum.trans hweighted)
  let P := (dissipationMeasure T ν base u (Ioc r s)).toReal
  have heq : (144 * B * K / ratio ^ 2) * scale * (P / ν) = (144 * B * K) * P / (ν * C ^ 2) := by
    dsimp only [ratio]
    rw [mul_pow, Real.sq_sqrt hscale₀.le]
    field_simp [hscale₀.ne', hC₀.ne', hν.ne']
  change d ≤ (144 * B * K / ratio ^ 2) * scale * (P / ν) at hdom
  rw [heq] at hdom
  apply (div_le_iff₀ (by positivity : 0 < 144 * B * K)).mpr
  nlinarith only [(le_div_iff₀ (mul_pos hν (sq_pos_of_pos hC₀))).mp hdom]

end NavierStokes
