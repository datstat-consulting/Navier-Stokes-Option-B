import MaskedClusterSourceRegistry
import RegisteredVelocityCrossing
import PhysicalMaskedClusterSourceBound

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

set_option maxHeartbeats 10000000 in
/-- A charged cluster pays or retains its exact registered packet bundle
    through an earlier solenoidal input-cluster crossing. -/
theorem SolvesOn.maskedCluster_payment_or_registered_velocityCrossing
    {ι ρ : Type*} [DecidableEq ι] {T ν scale origin r s B C cutoff d duration sourceC : ℝ}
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
    (hd : 0 < d) (hduration : 0 < duration) (hsourceC : 0 < sourceC)
    (hlen : scale ^ 2 * (s - r) ≤ duration)
    (hphysMeas : ∀ i ∈ primary, ∀ j ∈ sectors, ∀ k ∈ S,
      AEStronglyMeasurable (fun t => G i j (normalizedTime scale origin t) k) (ownershipTimeMeasure r s))
    (hphysOverlap : ∀ᵐ t ∂ownershipTimeMeasure r s,
      (primary.filter (fun i => normalizedTime scale origin t ∈ intervals i)).card ≤ M)
    (hsourceSector : ∀ᵐ t ∂ownershipTimeMeasure r s,
      ∀ i ∈ primary, normalizedTime scale origin t ∈ intervals i → ∀ j ∈ sectors,
        ‖physicalConvectionDetectorTest
          (annularCutoffInputPairs ((cutoff * Real.sqrt scale) * scale)) S
          (G i j (normalizedTime scale origin t))‖ ≤ sourceC / scale)
    (hsectorSol : ∀ t ∈ Icc r s, ∀ i ∈ primary,
      normalizedTime scale origin t ∈ intervals i → ∀ j ∈ sectors, ∀ k ∈ S,
        waveDot k (G i j (normalizedTime scale origin t) k) = 0)
    (hcharge : d ≤ ‖∫ τ in Ioc (normalizedTime scale origin r) (normalizedTime scale origin s),
      normalizedConvectionPairing S scale origin u (maskedOutputCluster primary sectors intervals coeff G) τ‖)
    {labels : Set OwnershipSpatialSourceIndex}
    (hregistry : hu.HasSpatialChargeRegistry r s (d / 2)
      (((sectors.card : ℝ) * sourceC * Real.sqrt M) * Real.sqrt duration)
      (annularCutoffInputPairs ((cutoff * Real.sqrt scale) * scale)) labels)
    (hreset : cellIntegral 0 (gradientSquared (fun x => u (x, r))) < scale *
      (((d / 2) / (2 * (((sectors.card : ℝ) * sourceC * Real.sqrt M) * Real.sqrt duration))) /
        (4 * Real.sqrt duration))) :
    let K := (sectors.card : ℝ) * C * Real.sqrt M
    let charge := (d / 2) / (2 * (((sectors.card : ℝ) * sourceC * Real.sqrt M) * Real.sqrt duration))
    let frontier := charge / (4 * Real.sqrt duration)
    ν * d * cutoff ^ 2 / (288 * B * K) ≤ (dissipationMeasure T ν base u (Ioc r s)).toReal ∨
      ∃ P : Finset OwnershipInteractionPacketIndex,
        P.Nonempty ∧
        (∀ z ∈ P, z.2 ∈ labels ∧ z.2.MeetsConvectionSupport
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
  intro K charge frontier
  have hscale₀ : 0 < scale := zero_lt_one.trans_le hscale
  have hcount : 0 < (sectors.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hsectors
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  have hsourceBound : 0 < (sectors.card : ℝ) * sourceC * Real.sqrt M :=
    mul_pos (mul_pos hcount hsourceC) (Real.sqrt_pos.mpr hM')
  let v := physicalMaskedOutputCluster scale origin primary sectors intervals coeff G
  have hv : ∀ k ∈ S, AEStronglyMeasurable (fun t => v t k) (ownershipTimeMeasure r s) := by
    intro k hk
    exact physicalMaskedOutputCluster_aestronglyMeasurable primary sectors intervals coeff G k hinterval
      (fun i hi j hj => hphysMeas i hi j hj k hk)
  have hvsol : ∀ t ∈ Icc r s, ∀ k ∈ S, waveDot k (v t k) = 0 := by
    intro t ht k hk
    exact waveDot_physicalMaskedOutputCluster_eq_zero scale origin primary sectors intervals coeff G t k
      (fun i hi hti j hj => hsectorSol t ht i hi hti j hj k hk)
  have hsourceTest := physicalMaskedOutputCluster_sourceBound hscale₀
    (annularCutoffInputPairs ((cutoff * Real.sqrt scale) * scale)) S primary sectors intervals coeff G
    sourceC hsourceC.le M hcoeff hphysOverlap hsourceSector
  have hrepresent : ∀ τ k, k ∈ S → ((scale : ℂ)⁻¹) • v (physicalTime scale origin τ) k =
      maskedOutputCluster primary sectors intervals coeff G τ k := by
    intro τ k hk
    exact physicalMaskedOutputCluster_represent hscale₀ origin primary sectors intervals coeff G τ k
  rcases hu.maskedCluster_payment_or_sourceBound_registry hν hmean hscale hB hC hcutoff
      hr hrs hs base S hS₀ hS primary sectors hsectors intervals coeff M hM G
      hinterval hmeas hcoeff hoverlap hsector hd hduration hsourceBound hlen
      v hv hvsol hsourceTest hrepresent hcharge hregistry with hpay | ⟨P, hP, hpack⟩
  · exact Or.inl hpay
  · right
    have hcharge₀ : 0 < charge := by dsimp only [charge]; positivity
    have hPne : P.Nonempty := by
      by_contra h
      have he : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      subst P
      simp only [Finset.sum_empty] at hpack
      nlinarith [sq_pos_of_pos hcharge₀]
    have hcut₀ : 0 < cutoff := (mul_pos (by norm_num : (0 : ℝ) < 2) hB).trans_le hcutoff
    have hratio : 0 < cutoff * Real.sqrt scale := mul_pos hcut₀ (Real.sqrt_pos.mpr hscale₀)
    obtain ⟨p, hp, heq, hfirst, htest⟩ := hu.earlier_velocity_cluster_crossing_of_short_band_packets
      hscale₀ hratio hr le_rfl hrs hs hcharge₀ hduration hlen P
      (fun z hz => ((hP z hz).2).meets_both_inputs) hpack hreset
    exact ⟨P, hPne, hP, hpack, p, hp, heq, hfirst, htest⟩

end NavierStokes
