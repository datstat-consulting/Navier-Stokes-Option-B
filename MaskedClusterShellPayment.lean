import MaskedOutputCluster
import MeasurableShellPayment

open Filter MeasureTheory Set
open scoped Classical

namespace NavierStokes

set_option maxHeartbeats 10000000 in
/-- The paper's positive high-shell charge gives a fixed physical payment
    for a finite sector cluster with measurable ownership masks. -/
theorem SolvesOn.physical_payment_of_maskedCluster_highShells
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
    (phase : ℂ) (hphase : ‖phase‖ ≤ 1) (J : Finset ℕ)
    (hcharge : d ≤ ∑ j ∈ J, normalizedInputShellCharge S scale origin (cutoff * Real.sqrt scale) r s u
      (maskedOutputCluster primary sectors intervals coeff G) phase j) :
    ν * d * cutoff ^ 2 / (144 * B * ((sectors.card : ℝ) * C * Real.sqrt M)) ≤
      (dissipationMeasure T ν base u (Ioc r s)).toReal := by
  classical
  let H := maskedOutputCluster primary sectors intervals coeff G
  let K := (sectors.card : ℝ) * C * Real.sqrt M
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
  exact physical_payment_of_positive_inputShell_charge_of_measurable hu hν hscale hB hK hcutoff
    hr hrs hs base S hS H phase hphase J hHmeas hHbound hcharge

end NavierStokes
