import MaskedClusterRegisteredCrossing

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

set_option maxHeartbeats 12000000 in
/-- Before choosing the detector or its endpoint, fix one source registry
    on the regular prefix. At large roots every charged cluster either pays
    or retains a registered bundle through its first input-cluster crossing. -/
theorem SolvesOn.exists_uniform_registered_cluster_crossing
    {ι ρ : Type*} [DecidableEq ι] {T ν r horizon cutoff d duration sourceC : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν)
    (hmean : velocityFourierCoeff u₀ 0 = 0) (hr : r ∈ Ico 0 T) (hhorizon : horizon < T)
    (sectors : Finset ρ) (hsectors : sectors.Nonempty) (M : ℕ) (hM : 0 < M)
    (hd : 0 < d) (hduration : 0 < duration) (hsourceC : 0 < sourceC) :
    let sourceBound := (sectors.card : ℝ) * sourceC * Real.sqrt M
    let charge := (d / 2) / (2 * (sourceBound * Real.sqrt duration))
    let frontier := charge / (4 * Real.sqrt duration)
    ∃ Λ ≥ (1 : ℝ), ∀ scale ≥ Λ,
    ∃ J : Finset OwnershipSpatialSourceIndex,
    ∀ {s : ℝ}, r < s → s ≤ horizon →
    ∀ (origin B C : ℝ) (hB : 0 < B) (hC : 0 < C) (hcutoff : 2 * B ≤ cutoff)
      (base : Space) (S : Finset WaveVector) (hS₀ : 0 ∉ S)
      (hS : ∀ k ∈ S, frequencyMagnitude k ≤ B * scale)
      (primary : Finset ι) (intervals : ι → Set ℝ) (coeff : ι → ℂ)
      (G : ι → ρ → ℝ → WaveVector → ComplexVelocity),
      (∀ i ∈ primary, MeasurableSet (intervals i)) →
      (∀ i ∈ primary, ∀ j ∈ sectors, ∀ k ∈ S,
        AEStronglyMeasurable (fun τ => G i j τ k)
          (volume.restrict (Ioc (normalizedTime scale origin r) (normalizedTime scale origin s)))) →
      (∑ i ∈ primary, ‖coeff i‖ ^ 2 ≤ 1) →
      (∀ᵐ τ ∂volume.restrict (Ioc (normalizedTime scale origin r) (normalizedTime scale origin s)),
        (primary.filter (fun i => τ ∈ intervals i)).card ≤ M) →
      (∀ᵐ τ ∂volume.restrict (Ioc (normalizedTime scale origin r) (normalizedTime scale origin s)),
        ∀ i ∈ primary, τ ∈ intervals i → ∀ j ∈ sectors, (∑ k ∈ S, ‖G i j τ k‖) ≤ C) →
      scale ^ 2 * (s - r) ≤ duration →
      (∀ i ∈ primary, ∀ j ∈ sectors, ∀ k ∈ S,
        AEStronglyMeasurable (fun t => G i j (normalizedTime scale origin t) k) (ownershipTimeMeasure r s)) →
      (∀ᵐ t ∂ownershipTimeMeasure r s,
        (primary.filter (fun i => normalizedTime scale origin t ∈ intervals i)).card ≤ M) →
      (∀ᵐ t ∂ownershipTimeMeasure r s,
        ∀ i ∈ primary, normalizedTime scale origin t ∈ intervals i → ∀ j ∈ sectors,
          ‖physicalConvectionDetectorTest
            (annularCutoffInputPairs ((cutoff * Real.sqrt scale) * scale)) S
            (G i j (normalizedTime scale origin t))‖ ≤ sourceC / scale) →
      (∀ t ∈ Icc r s, ∀ i ∈ primary, normalizedTime scale origin t ∈ intervals i →
        ∀ j ∈ sectors, ∀ k ∈ S, waveDot k (G i j (normalizedTime scale origin t) k) = 0) →
      d ≤ ‖∫ τ in Ioc (normalizedTime scale origin r) (normalizedTime scale origin s),
        normalizedConvectionPairing S scale origin u (maskedOutputCluster primary sectors intervals coeff G) τ‖ →
      let K := (sectors.card : ℝ) * C * Real.sqrt M
      ν * d * cutoff ^ 2 / (288 * B * K) ≤ (dissipationMeasure T ν base u (Ioc r s)).toReal ∨
        ∃ P : Finset OwnershipInteractionPacketIndex,
          P.Nonempty ∧
          (∀ z ∈ P, z.2 ∈ J ∧ z.2.MeetsConvectionSupport
            (annularCutoffModes ((cutoff * Real.sqrt scale) * scale)) S) ∧
          charge ^ 2 ≤ (∑ z ∈ P, ‖∫ t in Ioc r s,
            ⟪ownershipInteractionPacketAtom (r := r) (s := s) z t,
              normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2) ∧
          ∃ p ∈ Ioo r s,
            hu.ownershipInputClusterPower (recurrentOwnershipInputs P) p = scale * frontier ∧
            (∀ t ∈ Ico r p, hu.ownershipInputClusterPower (recurrentOwnershipInputs P) t < scale * frontier) ∧
            AnnularVelocityTestAt u (ownershipInputClusterModes (recurrentOwnershipInputs P)) r p scale
              (cutoff * Real.sqrt scale) (Real.sqrt frontier / (4 * (cutoff * Real.sqrt scale))) frontier := by
  classical
  intro sourceBound charge frontier
  have hcount : 0 < (sectors.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hsectors
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  have hsource : 0 < sourceBound := by dsimp only [sourceBound]; positivity
  have hcharge : 0 < charge := by dsimp only [charge]; positivity
  have hfrontier : 0 < frontier := by dsimp only [frontier]; positivity
  let E := cellIntegral 0 (gradientSquared (fun x => u (x, r)))
  let Λ := max 1 ((E + 1) / frontier)
  have hΛ : 1 ≤ Λ := le_max_left _ _
  refine ⟨Λ, hΛ, ?_⟩
  intro scale hscale
  have hscaleOne : 1 ≤ scale := hΛ.trans hscale
  have hreset : E < scale * frontier := by
    have h := (div_le_iff₀ hfrontier).mp ((le_max_right _ _).trans hscale)
    nlinarith only [h]
  obtain ⟨J, hJ⟩ := hu.exists_spatialChargeRegistry_on_prefix hhorizon (half_pos hd)
    (mul_pos hsource (Real.sqrt_pos.mpr hduration))
    (annularCutoffInputPairs ((cutoff * Real.sqrt scale) * scale))
  refine ⟨J, ?_⟩
  intro s hrs hsh origin B C hB hC hcutoff base S hS₀ hS primary intervals coeff G
    hinterval hmeas hcoeff hoverlap hsector hlen hphysMeas hphysOverlap hsourceSector hsectorSol hwork K
  exact hu.maskedCluster_payment_or_registered_velocityCrossing hν hmean hscaleOne hB hC hcutoff
    hr.1 hrs (hsh.trans_lt hhorizon) base S hS₀ hS primary sectors hsectors intervals coeff M hM G
    hinterval hmeas hcoeff hoverlap hsector hd hduration hsourceC hlen hphysMeas hphysOverlap
    hsourceSector hsectorSol hwork (hJ hr.1 hrs hsh) hreset

end NavierStokes
