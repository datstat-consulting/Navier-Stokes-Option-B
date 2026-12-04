import MaskedClusterScaleReduction
import MeasurableSourceBoundOwnership

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

set_option maxHeartbeats 10000000 in
/-- A charged ownership-masked fixed-output cluster either pays a fixed
    amount of physical dissipation or charges a preassigned finite packet
    registry, with both input packets meeting the retained power cutoff. -/
theorem SolvesOn.maskedCluster_payment_or_sourceBound_registry
    {ι ρ : Type*} [DecidableEq ι] {T ν scale origin r s B C cutoff d duration sourceBound : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν)
    (hmean : velocityFourierCoeff u₀ 0 = 0) (hscale : 1 ≤ scale)
    (hB : 0 < B) (hC : 0 < C) (hcutoff : 2 * B ≤ cutoff)
    (hr : 0 ≤ r) (hrs : r < s) (hs : s < T) (base : Space)
    (S : Finset WaveVector) (hS₀ : 0 ∉ S)
    (hS : ∀ k ∈ S, frequencyMagnitude k ≤ B * scale)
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
    (hd : 0 < d) (hduration : 0 < duration) (hsourceBound : 0 < sourceBound)
    (hlen : scale ^ 2 * (s - r) ≤ duration)
    (v : ℝ → WaveVector → ComplexVelocity)
    (hv : ∀ k ∈ S, AEStronglyMeasurable (fun t => v t k) (ownershipTimeMeasure r s))
    (hvsol : ∀ t ∈ Icc r s, ∀ k ∈ S, waveDot k (v t k) = 0)
    (hsourceTest : ∀ᵐ t ∂ownershipTimeMeasure r s,
      ‖(scale : ℂ) • finitePeriodicSourceTest 1
        (annularCutoffInputPairs ((cutoff * Real.sqrt scale) * scale))
        (fullConvectionSourceKernel S (v t))‖ ≤ scale * sourceBound)
    (hrepresent : ∀ τ k, k ∈ S →
      ((scale : ℂ)⁻¹) • v (physicalTime scale origin τ) k =
        maskedOutputCluster primary sectors intervals coeff G τ k)
    (hcharge : d ≤ ‖∫ τ in Ioc (normalizedTime scale origin r) (normalizedTime scale origin s),
      normalizedConvectionPairing S scale origin u (maskedOutputCluster primary sectors intervals coeff G) τ‖)
    {labels : Set OwnershipSpatialSourceIndex}
    (hregistry : hu.HasSpatialChargeRegistry r s (d / 2)
      (sourceBound * Real.sqrt duration)
      (annularCutoffInputPairs ((cutoff * Real.sqrt scale) * scale)) labels) :
    let K := (sectors.card : ℝ) * C * Real.sqrt M
    let F := normalizedFourierSourceAt hu zero_lt_one 0
    let D := annularCutoffModes ((cutoff * Real.sqrt scale) * scale)
    let charge := (d / 2) / (2 * (sourceBound * Real.sqrt duration))
    ν * d * cutoff ^ 2 / (288 * B * K) ≤ (dissipationMeasure T ν base u (Ioc r s)).toReal ∨
      ∃ P : Finset OwnershipInteractionPacketIndex,
        (∀ z ∈ P, z.2 ∈ labels ∧ z.2.MeetsConvectionSupport D S) ∧
        charge ^ 2 ≤ ∑ z ∈ P, ‖∫ t in Ioc r s,
          ⟪ownershipInteractionPacketAtom (r := r) (s := s) z t, F t⟫_ℂ‖ ^ 2 := by
  classical
  intro K F D charge
  rcases hu.maskedCluster_physicalPayment_or_lowInputCharge hν hscale hB hC hcutoff
      hr hrs.le hs base S hS primary sectors hsectors intervals coeff M hM G
      hinterval hmeas hcoeff hoverlap hsector hd hcharge with hpay | hlow
  · exact Or.inl hpay
  · right
    obtain ⟨phase, hphase, _, hretained⟩ := hlow
    let W := ∫ τ in Ioc (normalizedTime scale origin r) (normalizedTime scale origin s),
      normalizedLowInputPairing S scale origin (cutoff * Real.sqrt scale) u
        (maskedOutputCluster primary sectors intervals coeff G) τ
    change d / 2 ≤ (phase * W).re at hretained
    have hnorm : d / 2 ≤ ‖W‖ := by
      refine hretained.trans ((le_abs_self _).trans ((Complex.abs_re_le_norm _).trans ?_))
      simp only [norm_mul, hphase, one_mul]
      exact le_rfl
    have hsame : (∫ τ in Ioc (normalizedTime scale origin r) (normalizedTime scale origin s),
        normalizedLowInputPairing S scale origin (cutoff * Real.sqrt scale) u
          (fun τ k => ((scale : ℂ)⁻¹) • v (physicalTime scale origin τ) k) τ) = W := by
      apply integral_congr_ae
      filter_upwards with τ
      unfold normalizedLowInputPairing fourierOutputPairing
      apply Finset.sum_congr rfl
      intro k hk
      simp only [hrepresent τ k hk]
    have hcharged : d / 2 ≤ ‖∫ τ in Ioc (normalizedTime scale origin r) (normalizedTime scale origin s),
        normalizedLowInputPairing S scale origin (cutoff * Real.sqrt scale) u
          (fun τ k => ((scale : ℂ)⁻¹) • v (physicalTime scale origin τ) k) τ‖ := by
      rw [hsame]
      exact hnorm
    exact hu.short_measurable_lowInput_ownership_of_sourceBound hν hmean
      (zero_lt_one.trans_le hscale) hr hrs hs hsourceBound (half_pos hd) hduration
      S hS₀ hlen v hv hvsol hsourceTest hcharged hregistry

end NavierStokes
