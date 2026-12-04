import RootPointDetectorGuardedReadInputs

open MeasureTheory Set

namespace NavierStokes

set_option maxHeartbeats 1300000 in
/-- The guard on the original annulus is bounded throughout the prefix
    or there is a paid window on that same prefix. The annulus and
    width of the paid first hit are the ones used by the point readout. -/
theorem SolvesOn.exists_guard_prefix_cap_or_paid
    {T ν reset ρ R upper : ℝ} {u₀ : Space → Space} {u : Velocity} {π : Pressure}
    (hu : SolvesOn (before T) ν u₀ u π) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hReset : reset ∈ Ico 0 T) (hρ : 0 < ρ) (hR : 0 < R) (hUpper : 0 < upper) (base : Space) :
    let width := Real.log 2 / (ν * ρ ^ 2)
    ∃ Λ ≥ (1 : ℝ), ∀ {a q : ℝ}, Λ ≤ a → reset ≤ q → q < T →
      ∀ O : Finset WaveVector, 0 ∉ O →
        (∀ k ∈ O, ρ * a ≤ frequencyMagnitude k) → (∀ k ∈ O, frequencyMagnitude k ≤ R * a) →
      (∀ τ ∈ Icc reset q,
        a * ∑ k ∈ O, velocityModeEnergy (fun x => u (x, τ)) k ≤ upper ^ 2) ∨
      ∃ v : PaidStoppingInterval (dissipationMeasure T ν base u) T (periodicCoreCrossingPayment ν ρ R upper 0 width),
        reset < v.left ∧ v.right ≤ q ∧ v.scale = a ∧
        upper ^ 2 = a * ∑ k ∈ O, velocityModeEnergy (fun x => u (x, v.right)) k ∧
        a ^ 2 * (v.right - v.left) ≤ width := by
  intro width
  obtain ⟨Λ, hΛ, hPoint⟩ := hu.exists_guard_cap_or_paid_before_point hν hmean hReset hρ hR hUpper base
  refine ⟨Λ, hΛ, ?_⟩
  intro a q ha _hqReset hq O hO hLow hHigh
  let Paid := ∃ v : PaidStoppingInterval (dissipationMeasure T ν base u) T
      (periodicCoreCrossingPayment ν ρ R upper 0 width),
    reset < v.left ∧ v.right ≤ q ∧ v.scale = a ∧
    upper ^ 2 = a * ∑ k ∈ O, velocityModeEnergy (fun x => u (x, v.right)) k ∧
    a ^ 2 * (v.right - v.left) ≤ width
  by_cases hPaid : Paid
  · exact Or.inr hPaid
  left
  intro τ hτ
  rcases hPoint ha hτ.1 (hτ.2.trans_lt hq) O hO hLow hHigh with hCap | hPaidτ
  · exact hCap
  · obtain ⟨v, hLeft, hRight, hScale, hEnergy, hWidth⟩ := hPaidτ
    exact (hPaid ⟨v, hLeft, hRight.trans hτ.2, hScale, hEnergy, hWidth⟩).elim

#print axioms SolvesOn.exists_guard_prefix_cap_or_paid

end NavierStokes
