import MaskedClusterSourceRegistry

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

set_option maxHeartbeats 10000000 in
/-- A charged masked cluster pays or generates an earlier solenoidal velocity test. -/
theorem SolvesOn.maskedCluster_payment_or_sourceBound_velocityParent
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
      (annularCutoffInputPairs ((cutoff * Real.sqrt scale) * scale)) labels)
    (hreset : cellIntegral 0 (gradientSquared (fun x => u (x, r))) < scale *
      (((d / 2) / (2 * (sourceBound * Real.sqrt duration))) /
        (4 * Real.sqrt duration))) :
    let K := (sectors.card : ℝ) * C * Real.sqrt M
    let charge := (d / 2) / (2 * (sourceBound * Real.sqrt duration))
    let frontier := charge / (4 * Real.sqrt duration)
    ν * d * cutoff ^ 2 / (288 * B * K) ≤ (dissipationMeasure T ν base u (Ioc r s)).toReal ∨
      AnnularVelocityParent u r s scale (cutoff * Real.sqrt scale)
        (Real.sqrt frontier / (4 * (cutoff * Real.sqrt scale))) frontier := by
  classical
  intro K charge frontier
  rcases hu.maskedCluster_payment_or_sourceBound_registry hν hmean hscale hB hC hcutoff
      hr hrs hs base S hS₀ hS primary sectors hsectors intervals coeff M hM G
      hinterval hmeas hcoeff hoverlap hsector hd hduration hsourceBound hlen
      v hv hvsol hsourceTest hrepresent hcharge hregistry with hpay | ⟨P, hP, hpack⟩
  · exact Or.inl hpay
  · right
    have hscale₀ : 0 < scale := zero_lt_one.trans_le hscale
    have hcut₀ : 0 < cutoff := (mul_pos (by norm_num : (0 : ℝ) < 2) hB).trans_le hcutoff
    have hratio : 0 < cutoff * Real.sqrt scale := mul_pos hcut₀ (Real.sqrt_pos.mpr hscale₀)
    have hcharge₀ : 0 < charge := by dsimp only [charge]; positivity
    exact hu.earlier_velocity_parent_of_short_band_packets hscale₀ hratio hr le_rfl hrs hs
      hcharge₀ hduration hlen P
      (fun z hz => ((hP z hz).2).meets_both_inputs) hpack hreset

end NavierStokes
