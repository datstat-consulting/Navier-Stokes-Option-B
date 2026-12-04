import UniformMaskedClusterRegisteredCrossing
import PeriodicAffineOwnedStrictParents
import PeriodicLowPairFrequencyBound

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

set_option maxHeartbeats 12000000 in
/-- A charged fixed-output annular cluster pays or selects a preassigned
    strict high-input parent on any bounded normalized window. -/
theorem SolvesOn.exists_uniform_annularMaskedCluster_strictParent
    {ι ρ : Type*} [DecidableEq ι] {T ν r horizon cutoff d duration sourceC lower : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν)
    (hmean : velocityFourierCoeff u₀ 0 = 0) (hr : r ∈ Ico 0 T) (hhorizon : horizon < T)
    (sectors : Finset ρ) (hsectors : sectors.Nonempty) (M : ℕ) (hM : 0 < M)
    (hd : 0 < d) (hduration : 0 < duration) (hsourceC : 0 < sourceC) (hlower : 0 < lower) :
    let sourceBound := (sectors.card : ℝ) * sourceC * Real.sqrt M
    let charge := (d / 2) / (2 * (sourceBound * Real.sqrt duration))
    let frontier := charge / (4 * Real.sqrt duration)
    ∃ level > (0 : ℝ), ∃ Λ ≥ (1 : ℝ), ∀ scale ≥ Λ,
    ∃ J : Finset OwnershipSpatialSourceIndex, ∃ events : Finset FloorTaylorEvent,
    (∀ x ∈ events, r < x.2 ∧ ∀ n ∈ ownershipInputClusterModes x.1,
      RecurrentBlockBandExit.heatInputFloor scale ≤ frequencyMagnitude n) ∧
    ∀ {s : ℝ}, r < s → s ≤ horizon →
    ∀ (origin B C : ℝ) (hB : 0 < B) (hC : 0 < C) (hcutoff : 2 * B ≤ cutoff)
      (base : Space) (S : Finset WaveVector) (hS₀ : 0 ∉ S)
      (hS : ∀ k ∈ S, frequencyMagnitude k ≤ B * scale)
      (hSlo : ∀ k ∈ S, lower * scale ≤ frequencyMagnitude k)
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
  intro sourceBound charge frontier
  have hcount : 0 < (sectors.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hsectors
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  have hsource : 0 < sourceBound := by dsimp only [sourceBound]; positivity
  have hcharge : 0 < charge := by dsimp only [charge]; positivity
  let W := 1 + (cellEnergy 0 u₀ / 2) / ν
  have hW : 0 < W := by have hE := cellEnergy_nonneg 0 u₀; dsimp only [W]; positivity
  obtain ⟨Λcluster, hΛcluster, hcluster⟩ :=
    hu.exists_uniform_registered_cluster_crossing (ι := ι) hν hmean hr hhorizon sectors hsectors M hM
      hd hduration hsourceC
  obtain ⟨level, hlevel, Λstrict, hΛstrict, hstrict⟩ :=
    hu.exists_uniform_strict_owned_charged_parents hr hcharge hW
  let Λsep := max 1 ((1 / (32 * lower)) ^ 2)
  let Λ := max Λcluster (max Λstrict Λsep)
  have hΛ : 1 ≤ Λ := hΛcluster.trans (le_max_left _ _)
  refine ⟨level, hlevel, Λ, hΛ, ?_⟩
  intro scale hscale
  have hclusterScale : Λcluster ≤ scale := (le_max_left _ _).trans hscale
  have hstrictScale : Λstrict ≤ scale := (le_max_left Λstrict Λsep).trans ((le_max_right _ _).trans hscale)
  have hsepScale : Λsep ≤ scale := (le_max_right Λstrict Λsep).trans ((le_max_right _ _).trans hscale)
  have hscaleOne : 1 ≤ scale := hΛ.trans hscale
  have hscale₀ : 0 < scale := zero_lt_one.trans_le hscaleOne
  have hroot : 1 / (32 * lower) ≤ Real.sqrt scale := by
    apply (Real.le_sqrt (by positivity) hscale₀.le).mpr
    exact (le_max_right (1 : ℝ) ((1 / (32 * lower)) ^ 2)).trans hsepScale
  have hmult : 1 ≤ (32 * lower) * Real.sqrt scale := by
    have h := (div_le_iff₀ (show (0 : ℝ) < 32 * lower by positivity)).mp hroot
    simpa only [mul_comm] using h
  have hsqrt : Real.sqrt scale ≤ (32 * lower) * scale := by
    calc
      _ = 1 * Real.sqrt scale := by ring
      _ ≤ ((32 * lower) * Real.sqrt scale) * Real.sqrt scale :=
        mul_le_mul_of_nonneg_right hmult (Real.sqrt_nonneg _)
      _ = (32 * lower) * scale := by rw [mul_assoc, Real.mul_self_sqrt hscale₀.le]
  have hfloor : 0 < RecurrentBlockBandExit.heatInputFloor scale := by
    dsimp only [RecurrentBlockBandExit.heatInputFloor]
    positivity
  have hseparation : 8 * RecurrentBlockBandExit.heatInputFloor scale ≤ lower * scale := by
    dsimp only [RecurrentBlockBandExit.heatInputFloor]
    linarith only [hsqrt]
  obtain ⟨J, hfind⟩ := hcluster scale hclusterScale
  have hbudget (start q : ℝ) (hrs : r ≤ start) (hsq : start < q) (hqh : q ≤ horizon) :
      (∫ t in Ioc start q, cellIntegral 0 (gradientSquared (fun x => u (x, t)))) ≤ W :=
    (hu.integral_gradientSquared_le_initial_budget hν (hr.1.trans hrs) hsq.le (hqh.trans_lt hhorizon)).trans
      (le_add_of_nonneg_left zero_le_one)
  obtain ⟨events, hevents, hparents⟩ :=
    hstrict scale hstrictScale horizon hhorizon (ownershipInputUniverse J) hbudget
  refine ⟨J, events, hevents, ?_⟩
  intro s hrs hsh origin B C hB hC hcutoff base S hS₀ hS hSlo primary intervals coeff G
    hinterval hmeas hcoeff hoverlap hsector hlen hphysMeas hphysOverlap hsourceSector hsectorSol hwork K
  rcases hfind hrs hsh origin B C hB hC hcutoff base S hS₀ hS primary intervals coeff G
    hinterval hmeas hcoeff hoverlap hsector hlen hphysMeas hphysOverlap hsourceSector hsectorSol hwork with
    hpay | ⟨P, hPne, hP, hmass, p, hp, heq, hfirst, htest⟩
  · exact Or.inl hpay
  · right
    have hPU (z : OwnershipInteractionPacketIndex) (hz : z ∈ P) :
        z.2.1 ∈ ownershipInputUniverse J ∧ z.2.2 ∈ ownershipInputUniverse J :=
      ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst (hP z hz).1),
        Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd (hP z hz).1)⟩
    have hhigh (z : OwnershipInteractionPacketIndex) (hz : z ∈ P) :
        ownershipInputPacketAboveFloor (RecurrentBlockBandExit.heatInputFloor scale) z.2.1 ∨
          ownershipInputPacketAboveFloor (RecurrentBlockBandExit.heatInputFloor scale) z.2.2 := by
      by_contra hn
      have hbelow := not_or.mp hn
      obtain ⟨l, hl, m, hm, hout⟩ := (hP z hz).2
      have hlow := ownershipLowPair_output_lt_eight_floor hfloor z.2.1 z.2.2 hbelow.1 hbelow.2
        (Finset.mem_inter.mp hl).1 (Finset.mem_inter.mp hm).1
      exact (not_lt_of_ge (hseparation.trans (hSlo (l + m) hout))) hlow
    have hcut (z : OwnershipInteractionPacketIndex) (hz : z ∈ P) (second : Bool) :
        (ownershipInputPacketModes (if second then z.2.2 else z.2.1) ∩
          annularCutoffModes ((cutoff * Real.sqrt scale) * scale)).Nonempty := by
      cases second with
      | false => exact ((hP z hz).2).meets_both_inputs.1
      | true => exact ((hP z hz).2).meets_both_inputs.2
    obtain ⟨second, Q, hQP, hQfloor, hQmass, x, hx, hxQ, hxparent, hxfreq⟩ :=
      hparents r s le_rfl hrs hsh P ((cutoff * Real.sqrt scale) * scale) hPU hhigh hcut hmass
    exact ⟨P, hPne, hP, hmass, p, hp, heq, hfirst, htest,
      second, Q, hQP, hQmass, hQfloor, x, hx, hxQ, hxparent, hxfreq⟩

end NavierStokes
