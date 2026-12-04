import MeasurableShellPayment
import MeasurableFullInputPairing

open Filter MeasureTheory Set
open scoped Topology

namespace NavierStokes

/-- The entire positive shell tail is summable, including the case of
    infinitely many nonzero high shells on the block. -/
theorem summable_normalizedInputShellCharge_with_bound_of_measurable {T ν scale origin r s ratio B K : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hscale : 0 < scale) (hratio : 0 < ratio) (hB : 0 ≤ B) (hsep : 2 * B ≤ ratio)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (base : Space) (S : Finset WaveVector)
    (hS : ∀ k ∈ S, frequencyMagnitude k ≤ B * scale) (G : ℝ → WaveVector → ComplexVelocity)
    (phase : ℂ) (hphase : ‖phase‖ ≤ 1)
    (hmeas : ∀ k ∈ S, AEStronglyMeasurable (fun τ => G τ k)
      (volume.restrict (Ioc (normalizedTime scale origin r) (normalizedTime scale origin s))))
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
      (sum_weighted_normalizedInputShellCharge_le_of_measurable hu hν hscale hratio hB hsep
        hr hrs hs base S hS G phase hphase J hmeas hG)
    exact one_le_pow₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  exact ⟨summable_of_sum_le hcharge hsum, Real.tsum_le_of_sum_le hcharge hsum⟩

set_option maxHeartbeats 1800000 in
/-- The positive shells with one fixed phase dominate that phase's signed
    high-input work. The term beyond a finite shell sum tends to zero. -/
theorem signedHighInputWork_le_tsum_normalizedInputShellCharge_of_measurable {T ν scale origin r s ratio B K : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hscale : 0 < scale) (hratio : 0 < ratio) (hB : 0 ≤ B) (hsep : 2 * B ≤ ratio)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (base : Space) (S : Finset WaveVector)
    (hS : ∀ k ∈ S, frequencyMagnitude k ≤ B * scale) (G : ℝ → WaveVector → ComplexVelocity)
    (phase : ℂ) (hphase : ‖phase‖ ≤ 1)
    (hmeas : ∀ k ∈ S, AEStronglyMeasurable (fun τ => G τ k)
      (volume.restrict (Ioc (normalizedTime scale origin r) (normalizedTime scale origin s))))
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
  have hI (j : ℕ) : IntegrableOn (H j) I := by
    have hRj : ratio ≤ R j := le_mul_of_one_le_left hratio.le (one_le_pow₀ (by norm_num))
    exact hu.integrableOn_normalizedHighInputPairing_of_measurable hscale (hratio.trans_le hRj)
      hB (hsep.trans hRj) hr hrs hs base S hS G hmeas hG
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
  have hsum := (summable_normalizedInputShellCharge_with_bound_of_measurable hu hν hscale hratio hB hsep hr hrs hs base
    S hS G phase hphase hmeas hG).1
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
theorem signedLowInputCharge_of_small_shell_payment_of_measurable {T ν scale origin r s ratio B K d : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hscale : 0 < scale) (hratio : 0 < ratio) (hB : 0 ≤ B) (hsep : 2 * B ≤ ratio)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (base : Space) (S : Finset WaveVector)
    (hS : ∀ k ∈ S, frequencyMagnitude k ≤ B * scale) (G : ℝ → WaveVector → ComplexVelocity)
    (hmeas : ∀ k ∈ S, AEStronglyMeasurable (fun τ => G τ k)
      (volume.restrict (Ioc (normalizedTime scale origin r) (normalizedTime scale origin s))))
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
  have hF : IntegrableOn F I := hu.integrableOn_normalizedConvectionPairing_of_measurable
    hscale.ne' hr hs S G hmeas hG
  have hH : IntegrableOn H I := hu.integrableOn_normalizedHighInputPairing_of_measurable
    hscale hratio hB hsep hr hrs hs base S hS G hmeas hG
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
  obtain ⟨hsummable, htail⟩ := summable_normalizedInputShellCharge_with_bound_of_measurable hu hν hscale hratio hB hsep
    hr hrs hs base S hS G phase hphase.le hmeas hG
  have hhigh : (phase * ∫ τ in I, H τ).re ≤ budget :=
    (signedHighInputWork_le_tsum_normalizedInputShellCharge_of_measurable hu hν hscale hratio hB hsep
      hr hrs hs base S hS G phase hphase.le hmeas hG).trans htail
  have hsum : ‖∫ τ in I, F τ‖ = (phase * ∫ τ in I, L τ).re + (phase * ∫ τ in I, H τ).re := by
    calc
      _ = (phase * ∫ τ in I, F τ).re := hnorming.symm
      _ = _ := by rw [hIntegral, mul_add, Complex.add_re]
  exact ⟨phase, hphase, hnorming, by linarith only [hfull, hsum, hhigh, hbudget], hsummable, htail⟩


end NavierStokes
