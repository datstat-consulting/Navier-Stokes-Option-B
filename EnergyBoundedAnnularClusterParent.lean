import UniformAnnularClusterStrictParent
import AnnularSectorEnergyBounds

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

set_option maxHeartbeats 12000000 in
/-- Uniform energy bounds on fixed-output detector sectors supply the
    source and shell estimates needed for a strict high-input parent. -/
theorem SolvesOn.exists_uniform_energyBounded_annularCluster_strictParent
    {ι ρ : Type*} [DecidableEq ι] {T ν r horizon cutoff d duration radius profile lower : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν)
    (hmean : velocityFourierCoeff u₀ 0 = 0) (hr : r ∈ Ico 0 T) (hhorizon : horizon < T)
    (sectors : Finset ρ) (hsectors : sectors.Nonempty) (M : ℕ) (hM : 0 < M)
    (hd : 0 < d) (hduration : 0 < duration) (hRadius : 1 ≤ radius)
    (hprofile : 0 < profile) (hlower : 0 < lower) (hcutoff : 2 * radius ≤ cutoff) :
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
      (G : ι → ρ → ℝ → WaveVector → ComplexVelocity),
      (∀ i ∈ primary, MeasurableSet (intervals i)) →
      (∀ i ∈ primary, ∀ j ∈ sectors, ∀ k ∈ S,
        ContinuousOn (fun τ => G i j τ k)
          (Icc (normalizedTime scale origin r) (normalizedTime scale origin s))) →
      (∑ i ∈ primary, ‖coeff i‖ ^ 2 ≤ 1) →
      (∀ τ ∈ Icc (normalizedTime scale origin r) (normalizedTime scale origin s),
        (primary.filter (fun i => τ ∈ intervals i)).card ≤ M) →
      (∀ τ ∈ Icc (normalizedTime scale origin r) (normalizedTime scale origin s),
        ∀ i ∈ primary, τ ∈ intervals i → ∀ j ∈ sectors,
          scale ^ 3 * (∑ k ∈ S, ‖G i j τ k‖ ^ 2) ≤ profile ^ 2) →
      scale ^ 2 * (s - r) ≤ duration →
      (∀ τ ∈ Icc (normalizedTime scale origin r) (normalizedTime scale origin s),
        ∀ i ∈ primary, τ ∈ intervals i → ∀ j ∈ sectors, ∀ k ∈ S,
          waveDot k (G i j τ k) = 0) →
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
  intro sourceC C sourceBound charge frontier
  have hR : 0 < radius := zero_lt_one.trans_le hRadius
  have hsourceC : 0 < sourceC := by dsimp only [sourceC]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  obtain ⟨level, hlevel, Λ, hΛ, hparents⟩ :=
    hu.exists_uniform_annularMaskedCluster_strictParent (ι := ι) (cutoff := cutoff)
      hν hmean hr hhorizon sectors hsectors M hM hd hduration hsourceC hlower
  refine ⟨level, hlevel, Λ, hΛ, ?_⟩
  intro scale hscale
  have hscaleOne : 1 ≤ scale := hΛ.trans hscale
  have hscale₀ : 0 < scale := zero_lt_one.trans_le hscaleOne
  obtain ⟨J, events, hevents, hparent⟩ := hparents scale hscale
  refine ⟨J, events, hevents, ?_⟩
  intro s hrs hsh origin base S hS₀ hS hSlo primary intervals coeff G
    hinterval hG hcoeff hoverlap hprofileBound hlen hsol hwork K
  let a := normalizedTime scale origin r
  let b := normalizedTime scale origin s
  have hmap : MapsTo (normalizedTime scale origin) (Icc r s) (Icc a b) := by
    intro t ht
    exact ⟨normalizedTime_monotone scale origin ht.1, normalizedTime_monotone scale origin ht.2⟩
  have htime : Continuous (normalizedTime scale origin) := by unfold normalizedTime; fun_prop
  have hmeas : ∀ i ∈ primary, ∀ j ∈ sectors, ∀ k ∈ S,
      AEStronglyMeasurable (fun τ => G i j τ k) (volume.restrict (Ioc a b)) := by
    intro i hi j hj k hk
    apply ((hG i hi j hj k hk).aestronglyMeasurable measurableSet_Icc).mono_measure
    exact Measure.restrict_mono Ioc_subset_Icc_self le_rfl
  have hphysMeas : ∀ i ∈ primary, ∀ j ∈ sectors, ∀ k ∈ S,
      AEStronglyMeasurable (fun t => G i j (normalizedTime scale origin t) k) (ownershipTimeMeasure r s) := by
    intro i hi j hj k hk
    apply (((hG i hi j hj k hk).comp htime.continuousOn hmap).aestronglyMeasurable measurableSet_Icc).mono_measure
    exact Measure.restrict_mono Ioc_subset_Icc_self le_rfl
  have hoverlapAE : ∀ᵐ τ ∂volume.restrict (Ioc a b),
      (primary.filter (fun i => τ ∈ intervals i)).card ≤ M := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (Ioc a b) from measurableSet_Ioc)] with τ hτ
    exact hoverlap τ (Ioc_subset_Icc_self hτ)
  have hsectorAE : ∀ᵐ τ ∂volume.restrict (Ioc a b),
      ∀ i ∈ primary, τ ∈ intervals i → ∀ j ∈ sectors, (∑ k ∈ S, ‖G i j τ k‖) ≤ C := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (Ioc a b) from measurableSet_Ioc)] with τ hτ
    intro i hi hti j hj
    exact sum_norm_annularDetector_le_of_energy hscaleOne hRadius hprofile.le S hS₀ hS
      (G i j τ) (hprofileBound τ (Ioc_subset_Icc_self hτ) i hi hti j hj)
  have hphysOverlap : ∀ᵐ t ∂ownershipTimeMeasure r s,
      (primary.filter (fun i => normalizedTime scale origin t ∈ intervals i)).card ≤ M := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (Ioc r s) from measurableSet_Ioc)] with t ht
    exact hoverlap _ (hmap (Ioc_subset_Icc_self ht))
  let pairs := annularCutoffInputPairs ((cutoff * Real.sqrt scale) * scale)
  have hJ (z : PeriodicSourceIndex) (hz : z ∈ pairs) : z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 := by
    have h := mem_annularCutoffInputPairs.mp hz
    exact ⟨(mem_annularCutoffModes.mp h.1).1, (mem_annularCutoffModes.mp h.2).1⟩
  have hsourceSector : ∀ᵐ t ∂ownershipTimeMeasure r s,
      ∀ i ∈ primary, normalizedTime scale origin t ∈ intervals i → ∀ j ∈ sectors,
        ‖physicalConvectionDetectorTest pairs S (G i j (normalizedTime scale origin t))‖ ≤ sourceC / scale := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (Ioc r s) from measurableSet_Ioc)] with t ht
    intro i hi hti j hj
    exact norm_physicalConvectionDetectorTest_le_of_energy hscale₀ hR.le hprofile.le pairs hJ S hS₀ hS
      (G i j (normalizedTime scale origin t)) (hprofileBound _ (hmap (Ioc_subset_Icc_self ht)) i hi hti j hj)
  have hsectorSol : ∀ t ∈ Icc r s, ∀ i ∈ primary,
      normalizedTime scale origin t ∈ intervals i → ∀ j ∈ sectors, ∀ k ∈ S,
        waveDot k (G i j (normalizedTime scale origin t) k) = 0 := by
    intro t ht i hi hti j hj k hk
    exact hsol _ (hmap ht) i hi hti j hj k hk
  exact hparent hrs hsh origin radius C hR hC hcutoff base S hS₀ hS hSlo primary intervals coeff G
    hinterval hmeas hcoeff hoverlapAE hsectorAE hlen hphysMeas hphysOverlap hsourceSector hsectorSol hwork

end NavierStokes
