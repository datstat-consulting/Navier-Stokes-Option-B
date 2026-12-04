import EnergyBoundedAnnularClusterParent
import PeriodicAffineDetector

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

set_option maxHeartbeats 12000000 in
/-- Moving affine-band detector sectors with bounded frames and profiles
    satisfy the annular cluster strict-parent alternative. -/
theorem SolvesOn.exists_uniform_affineBandCluster_strictParent
    {ι ρ : Type*} [DecidableEq ι] {T ν r horizon cutoff d duration radius frameBound inputProfile lower : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν)
    (hmean : velocityFourierCoeff u₀ 0 = 0) (hr : r ∈ Ico 0 T) (hhorizon : horizon < T)
    (sectors : Finset ρ) (hsectors : sectors.Nonempty) (M : ℕ) (hM : 0 < M)
    (hd : 0 < d) (hduration : 0 < duration) (hRadius : 1 ≤ radius)
    (hframeBound : 0 < frameBound) (hinputProfile : 0 < inputProfile) (hlower : 0 < lower) (hcutoff : 2 * radius ≤ cutoff) :
    let profile := 12 * frameBound * inputProfile
    let sourceC := Real.sqrt (360 * radius) * profile
    let C := Real.sqrt ((5 * radius) ^ 3) * profile
    let sourceBound := (sectors.card : ℝ) * sourceC * Real.sqrt M
    let charge := (d / 2) / (2 * (sourceBound * Real.sqrt duration))
    let frontier := charge / (4 * Real.sqrt duration)
    ∃ level > (0 : ℝ), ∃ Λ ≥ (1 : ℝ), ∀ scale ≥ Λ,
    ∃ J : Finset OwnershipSpatialSourceIndex, ∃ events : Finset FloorTaylorEvent,
    (∀ x ∈ events, r < x.2 ∧ ∀ n ∈ ownershipInputClusterModes x.1,
      RecurrentBlockBandExit.heatInputFloor scale ≤ frequencyMagnitude n) ∧
    ∀ {s : ℝ}, r < s → s ≤ horizon →
    ∀ (origin : ℝ) (base : Space) (S : Finset WaveVector) (hS₀ : 0 ∉ S)
      (hS : ∀ k ∈ S, frequencyMagnitude k ≤ radius * scale)
      (hSlo : ∀ k ∈ S, lower * scale ≤ frequencyMagnitude k)
      (primary : Finset ι) (intervals : ι → Set ℝ) (coeff : ι → ℂ)
      (F F' : ι → ρ → ℝ → Space →L[ℝ] Space)
      (center center' : ι → ρ → ℝ → Space)
      (v v' : ι → ρ → ℝ → WaveVector → ComplexVelocity),
      let G (i : ι) (j : ρ) (τ : ℝ) := affineBandTest (F i j τ) (center i j τ) (v i j τ)
      (∀ i ∈ primary, MeasurableSet (intervals i)) →
      (∀ i ∈ primary, ∀ j ∈ sectors, ∀ τ ∈ Icc (normalizedTime scale origin r) (normalizedTime scale origin s),
        HasDerivWithinAt (F i j) (F' i j τ)
          (Icc (normalizedTime scale origin r) (normalizedTime scale origin s)) τ ∧
        HasDerivWithinAt (center i j) (center' i j τ)
          (Icc (normalizedTime scale origin r) (normalizedTime scale origin s)) τ ∧
        ∀ k, HasDerivWithinAt (fun t => v i j t k) (v' i j τ k)
          (Icc (normalizedTime scale origin r) (normalizedTime scale origin s)) τ) →
      (∑ i ∈ primary, ‖coeff i‖ ^ 2 ≤ 1) →
      (∀ τ ∈ Icc (normalizedTime scale origin r) (normalizedTime scale origin s),
        (primary.filter (fun i => τ ∈ intervals i)).card ≤ M) →
      (∀ τ ∈ Icc (normalizedTime scale origin r) (normalizedTime scale origin s),
        ∀ i ∈ primary, τ ∈ intervals i → ∀ j ∈ sectors,
          (∀ a b, |F i j τ (basis b) a| ≤ frameBound) ∧
          scale ^ 3 * (∑ k ∈ S, ‖v i j τ k‖ ^ 2) ≤ inputProfile ^ 2) →
      scale ^ 2 * (s - r) ≤ duration →
      d ≤ ‖∫ τ in Ioc (normalizedTime scale origin r) (normalizedTime scale origin s),
        normalizedConvectionPairing S scale origin u (maskedOutputCluster primary sectors intervals coeff G) τ‖ →
      let K := (sectors.card : ℝ) * C * Real.sqrt M
      ν * d * cutoff ^ 2 / (288 * radius * K) ≤ (dissipationMeasure T ν base u (Ioc r s)).toReal ∨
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
              (cutoff * Real.sqrt scale) (Real.sqrt frontier / (4 * (cutoff * Real.sqrt scale))) frontier ∧
          ∃ second : Bool, ∃ Q ⊆ P,
            charge ^ 2 / 2 ≤ affineBundleChargeSq hu r s Q ∧
            (∀ z ∈ Q, ownershipInputPacketAboveFloor (RecurrentBlockBandExit.heatInputFloor scale)
              (if second then z.2.2 else z.2.1)) ∧
            ∃ x ∈ events, x.1 = Q.image (fun z => if second then z.2.2 else z.2.1) ∧
              AffineStrictParentAtLevel hu r s level x ∧
              ∀ n ∈ ownershipInputClusterModes x.1,
                frequencyMagnitude n ≤ 4 * ((cutoff * Real.sqrt scale) * scale) := by
  classical
  intro profile sourceC C sourceBound charge frontier
  have hprofile : 0 < profile := by dsimp only [profile]; positivity
  obtain ⟨level, hlevel, Λ, hΛ, hparents⟩ :=
    hu.exists_uniform_energyBounded_annularCluster_strictParent (ι := ι) (cutoff := cutoff)
      hν hmean hr hhorizon sectors hsectors M hM hd hduration hRadius hprofile hlower hcutoff
  refine ⟨level, hlevel, Λ, hΛ, ?_⟩
  intro scale hscale
  have hscale₀ : 0 < scale := zero_lt_one.trans_le (hΛ.trans hscale)
  obtain ⟨J, events, hevents, hparent⟩ := hparents scale hscale
  refine ⟨J, events, hevents, ?_⟩
  intro s hrs hsh origin base S hS₀ hS hSlo primary intervals coeff F F' center center' v v' G
    hinterval hderiv hcoeff hoverlap henergy hlen hwork K
  have hG (i : ι) (hi : i ∈ primary) (j : ρ) (hj : j ∈ sectors) (k : WaveVector) (_hk : k ∈ S) :
      ContinuousOn (fun τ => G i j τ k)
        (Icc (normalizedTime scale origin r) (normalizedTime scale origin s)) := by
    intro τ hτ
    obtain ⟨hF, hc, hv⟩ := hderiv i hi j hj τ hτ
    exact (hasDerivWithinAt_affineBandTest hF hc hv k).continuousWithinAt
  have hprofileBound (τ : ℝ) (hτ : τ ∈ Icc (normalizedTime scale origin r) (normalizedTime scale origin s))
      (i : ι) (hi : i ∈ primary) (hti : τ ∈ intervals i) (j : ρ) (hj : j ∈ sectors) :
      scale ^ 3 * (∑ k ∈ S, ‖G i j τ k‖ ^ 2) ≤ profile ^ 2 := by
    obtain ⟨hframe, hv⟩ := henergy τ hτ i hi hti j hj
    exact affineBandTest_profile_bound hscale₀ hframeBound.le (F i j τ) (center i j τ) (v i j τ) S hframe hv
  have hsol (τ : ℝ) (_hτ : τ ∈ Icc (normalizedTime scale origin r) (normalizedTime scale origin s))
      (i : ι) (_hi : i ∈ primary) (_hti : τ ∈ intervals i) (j : ρ) (_hj : j ∈ sectors)
      (k : WaveVector) (_hk : k ∈ S) : waveDot k (G i j τ k) = 0 :=
    waveDot_affineBandTest _ _ _ k
  exact hparent hrs hsh origin base S hS₀ hS hSlo primary intervals coeff G
    hinterval hG hcoeff hoverlap hprofileBound hlen hsol hwork

end NavierStokes
