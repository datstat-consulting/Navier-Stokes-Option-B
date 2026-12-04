import MaskedOutputCluster
import MeasurablePhysicalScaleReduction

open Filter MeasureTheory Set
open scoped Classical

namespace NavierStokes

set_option maxHeartbeats 10000000 in
/-- A charged masked detector cluster either records a fixed physical
    payment or retains half its signed charge below the power cutoff. -/
theorem SolvesOn.maskedCluster_physicalPayment_or_lowInputCharge
    {ι ρ : Type*} [DecidableEq ι] {T ν scale origin r s B C cutoff d : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hscale : 1 ≤ scale)
    (hB : 0 < B) (hC : 0 < C) (hcutoff : 2 * B ≤ cutoff)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (base : Space)
    (S : Finset WaveVector) (hS : ∀ k ∈ S, frequencyMagnitude k ≤ B * scale)
    (primary : Finset ι) (sectors : Finset ρ) (hsectors : sectors.Nonempty)
    (intervals : ι → Set ℝ) (coeff : ι → ℂ) (M : ℕ) (hM : 0 < M)
    (G : ι → ρ → ℝ → WaveVector → ComplexVelocity)
    (hinterval : ∀ i ∈ primary, MeasurableSet (intervals i))
    (hmeas : ∀ i ∈ primary, ∀ j ∈ sectors, ∀ k ∈ S,
      AEStronglyMeasurable (fun τ => G i j τ k)
        (volume.restrict (Ioc (normalizedTime scale origin r) (normalizedTime scale origin s))))
    (hcoeff : ∑ i ∈ primary, ‖coeff i‖ ^ 2 ≤ 1)
    (hoverlap : ∀ᵐ τ ∂volume.restrict (Ioc (normalizedTime scale origin r) (normalizedTime scale origin s)),
      (primary.filter (fun i => τ ∈ intervals i)).card ≤ M)
    (hsector : ∀ᵐ τ ∂volume.restrict (Ioc (normalizedTime scale origin r) (normalizedTime scale origin s)),
      ∀ i ∈ primary, τ ∈ intervals i → ∀ j ∈ sectors, (∑ k ∈ S, ‖G i j τ k‖) ≤ C)
    (hd : 0 < d)
    (hcharge : d ≤ ‖∫ τ in Ioc (normalizedTime scale origin r) (normalizedTime scale origin s),
      normalizedConvectionPairing S scale origin u (maskedOutputCluster primary sectors intervals coeff G) τ‖) :
    let K := (sectors.card : ℝ) * C * Real.sqrt M
    let payment := ν * d * cutoff ^ 2 / (288 * B * K)
    payment ≤ (dissipationMeasure T ν base u (Ioc r s)).toReal ∨
      ∃ phase : ℂ, ‖phase‖ = 1 ∧
        (phase * ∫ τ in Ioc (normalizedTime scale origin r) (normalizedTime scale origin s),
          normalizedConvectionPairing S scale origin u (maskedOutputCluster primary sectors intervals coeff G) τ).re =
          ‖∫ τ in Ioc (normalizedTime scale origin r) (normalizedTime scale origin s),
            normalizedConvectionPairing S scale origin u (maskedOutputCluster primary sectors intervals coeff G) τ‖ ∧
        d / 2 ≤ (phase * ∫ τ in Ioc (normalizedTime scale origin r) (normalizedTime scale origin s),
          normalizedLowInputPairing S scale origin (cutoff * Real.sqrt scale) u
            (maskedOutputCluster primary sectors intervals coeff G) τ).re := by
  classical
  intro K payment
  let H := maskedOutputCluster primary sectors intervals coeff G
  have hcard : 0 < (sectors.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hsectors
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  have hK : 0 < K := mul_pos (mul_pos hcard hC) (Real.sqrt_pos.mpr hM')
  have hHmeas : ∀ k ∈ S, AEStronglyMeasurable (fun τ => H τ k)
      (volume.restrict (Ioc (normalizedTime scale origin r) (normalizedTime scale origin s))) := by
    intro k hk
    exact aestronglyMeasurable_maskedOutputCluster primary sectors intervals coeff G k hinterval
      (fun i hi j hj => hmeas i hi j hj k hk)
  have hHbound : ∀ᵐ τ ∂volume.restrict (Ioc (normalizedTime scale origin r) (normalizedTime scale origin s)),
      (∑ k ∈ S, ‖H τ k‖) ≤ K := by
    filter_upwards [hoverlap, hsector] with τ hτ hbound
    exact sum_norm_maskedOutputCluster_le primary sectors intervals coeff G S τ C M hC.le hcoeff hτ hbound
  by_cases hpay : payment ≤ (dissipationMeasure T ν base u (Ioc r s)).toReal
  · exact Or.inl hpay
  · right
    have hsmall : (dissipationMeasure T ν base u (Ioc r s)).toReal ≤
        ν * d * cutoff ^ 2 / (288 * B * K) := (lt_of_not_ge hpay).le
    obtain ⟨phase, hp, hnorm, hlow, _, _⟩ := hu.signedLowInputCharge_of_small_physical_payment_of_measurable
      hν hscale hB hK hcutoff hr hrs hs base S hS H hHmeas hHbound hd hcharge hsmall
    exact ⟨phase, hp, hnorm, hlow⟩

end NavierStokes
