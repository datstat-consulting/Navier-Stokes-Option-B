import MeasurableShellRetention

open MeasureTheory Set

namespace NavierStokes

/-- If the physical dissipation is below the stated threshold, a fixed
    fraction of a signed detector remains after both inputs are truncated
    at the paper's `scale^(3/2)` cutoff. -/
theorem SolvesOn.signedLowInputCharge_of_small_physical_payment_of_measurable
    {T ν scale origin r s B K C d : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hscale : 1 ≤ scale) (hB : 0 < B) (hK : 0 < K) (hC : 2 * B ≤ C)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (base : Space) (S : Finset WaveVector)
    (hS : ∀ k ∈ S, frequencyMagnitude k ≤ B * scale) (G : ℝ → WaveVector → ComplexVelocity)
    (hmeas : ∀ k ∈ S, AEStronglyMeasurable (fun τ => G τ k)
      (volume.restrict (Ioc (normalizedTime scale origin r) (normalizedTime scale origin s))))
    (hG : ∀ᵐ τ ∂volume.restrict (Ioc (normalizedTime scale origin r) (normalizedTime scale origin s)),
      (∑ k ∈ S, ‖G τ k‖) ≤ K) (hd : 0 < d)
    (hfull : d ≤ ‖∫ τ in Ioc (normalizedTime scale origin r) (normalizedTime scale origin s),
      normalizedConvectionPairing S scale origin u G τ‖)
    (hpayment : (dissipationMeasure T ν base u (Ioc r s)).toReal ≤ ν * d * C ^ 2 / (288 * B * K)) :
    let ratio := C * Real.sqrt scale
    ∃ phase : ℂ, ‖phase‖ = 1 ∧
      (phase * ∫ τ in Ioc (normalizedTime scale origin r) (normalizedTime scale origin s),
        normalizedConvectionPairing S scale origin u G τ).re =
        ‖∫ τ in Ioc (normalizedTime scale origin r) (normalizedTime scale origin s),
          normalizedConvectionPairing S scale origin u G τ‖ ∧
      d / 2 ≤ (phase * ∫ τ in Ioc (normalizedTime scale origin r) (normalizedTime scale origin s),
        normalizedLowInputPairing S scale origin ratio u G τ).re ∧
      let shell := normalizedInputShellCharge S scale origin ratio r s u G phase
      Summable shell ∧ (∑' j, shell j) ≤ d / 2 := by
  intro ratio
  have hscale₀ : 0 < scale := zero_lt_one.trans_le hscale
  have hC₀ : 0 < C := (mul_pos (by norm_num : 0 < (2 : ℝ)) hB).trans_le hC
  have hsqrt : 1 ≤ Real.sqrt scale := (Real.le_sqrt zero_le_one hscale₀.le).mpr (by simpa using hscale)
  have hratio : 0 < ratio := mul_pos hC₀ (Real.sqrt_pos.mpr hscale₀)
  have hsep : 2 * B ≤ ratio := hC.trans (le_mul_of_one_le_right hC₀.le hsqrt)
  let P := (dissipationMeasure T ν base u (Ioc r s)).toReal
  let budget := (144 * B * K / ratio ^ 2) * scale * (P / ν)
  have hbudgetEq : budget = (144 * B * K) * P / (ν * C ^ 2) := by
    dsimp only [budget, ratio]
    rw [mul_pow, Real.sq_sqrt hscale₀.le]
    field_simp [hscale₀.ne', hC₀.ne', hν.ne']
  have hbudget : budget ≤ d / 2 := by
    rw [hbudgetEq]
    apply (div_le_iff₀ (show 0 < ν * C ^ 2 by positivity)).mpr
    have hp := (le_div_iff₀ (show 0 < 288 * B * K by positivity)).mp hpayment
    change P * (288 * B * K) ≤ ν * d * C ^ 2 at hp
    nlinarith only [hp]
  obtain ⟨phase, hphase, hnorm, hlow, hsummable, hshell⟩ :=
    signedLowInputCharge_of_small_shell_payment_of_measurable hu hν hscale₀ hratio hB.le hsep
      hr hrs hs base S hS G hmeas hG hd hfull hbudget
  exact ⟨phase, hphase, hnorm, hlow, hsummable, hshell.trans hbudget⟩

end NavierStokes
