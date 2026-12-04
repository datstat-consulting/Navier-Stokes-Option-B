import AffineBandClusterStrictParent

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

/-- The normalized full-convection pairing agrees with the affine-band
    detector pairing used in the moving detector equation. -/
theorem normalizedConvectionPairing_eq_periodicBandPairing
    (S : Finset WaveVector) (scale origin : ℝ) (u : Velocity)
    (G : ℝ → WaveVector → ComplexVelocity) (τ : ℝ) :
    normalizedConvectionPairing S scale origin u G τ =
      periodicBandPairing S (G τ)
        (fullProjectedConvection (velocityFourierCoeff (fun x => u (x, physicalTime scale origin τ)))
          (velocityFourierCoeff (fun x => u (x, physicalTime scale origin τ)))) := by
  unfold normalizedConvectionPairing fourierOutputPairing periodicBandPairing
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro i hi
  exact mul_comm _ _

/-- A single unmasked detector is the one-sector ownership cluster. -/
theorem maskedOutputCluster_singleton
    (G : ℝ → WaveVector → ComplexVelocity) (τ : ℝ) (k : WaveVector) :
    maskedOutputCluster ({()} : Finset Unit) ({()} : Finset Unit) (fun _ => Set.univ)
      (fun _ => (1 : ℂ)) (fun _ _ => G) τ k = G τ k := by
  classical
  simp [maskedOutputCluster]


set_option maxHeartbeats 15000000 in
/-- A first drop of a moving affine-band detector either has a residence
    payment, or its first nonlinear charge yields a fixed physical payment
    or a preassigned strict input-cluster parent. -/
theorem SolvesOn.exists_uniform_affineBand_firstDrop_strictParent
    {T ν r horizon cutoff duration radius frameBound inputProfile lower b : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν)
    (hmean : velocityFourierCoeff u₀ 0 = 0) (hr : r ∈ Ico 0 T) (hhorizon : horizon < T)
    (hduration : 0 < duration) (hRadius : 1 ≤ radius) (hframeBound : 0 < frameBound)
    (hinputProfile : 0 < inputProfile) (hlower : 0 < lower) (hb : 0 < b)
    (hcutoff : 2 * radius ≤ cutoff) :
    let d := 3 * b / 8
    let profile := 12 * frameBound * inputProfile
    let sourceC := Real.sqrt (360 * radius) * profile
    let C := Real.sqrt ((5 * radius) ^ 3) * profile
    let sectors : Finset Unit := {()}
    let sourceBound := (sectors.card : ℝ) * sourceC * Real.sqrt (1 : ℕ)
    let charge := (d / 2) / (2 * (sourceBound * Real.sqrt duration))
    let frontier := charge / (4 * Real.sqrt duration)
    let K := (sectors.card : ℝ) * C * Real.sqrt (1 : ℕ)
    ∃ level > (0 : ℝ), ∃ Λ ≥ (1 : ℝ), ∀ scale ≥ Λ,
    ∃ Jsource : Finset OwnershipSpatialSourceIndex, ∃ events : Finset FloorTaylorEvent,
    (∀ x ∈ events, r < x.2 ∧ ∀ n ∈ ownershipInputClusterModes x.1,
      RecurrentBlockBandExit.heatInputFloor scale ≤ frequencyMagnitude n) ∧
    ∀ {s : ℝ}, r < s → s ≤ horizon → ∀ (origin : ℝ) (base : Space) (S : Finset WaveVector),
    (0 : WaveVector) ∉ S →
    (∀ k ∈ S, lower * scale ≤ frequencyMagnitude k) →
    (∀ k ∈ S, frequencyMagnitude k ≤ radius * scale) →
    scale ^ 2 * (s - r) ≤ duration →
    ∀ (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space) (v : ℝ → WaveVector → ComplexVelocity)
      (F' : ℝ → Space →L[ℝ] Space) (center' : ℝ → Space) (v' : ℝ → WaveVector → ComplexVelocity),
    let A := normalizedTime scale origin r
    let Z := normalizedTime scale origin s
    let I := Icc A Z
    let c (τ : ℝ) := velocityFourierCoeff (fun x => u (x, physicalTime scale origin τ))
    let q (τ : ℝ) := affineBandTest (F τ).toContinuousLinearMap (center τ) (v τ)
    let q' (τ : ℝ) := affineBandTestDerivative (F τ).toContinuousLinearMap (F' τ) (center τ) (center' τ) (v τ) (v' τ)
    let Y (τ : ℝ) := periodicBandPairing S (v τ)
      (affineBandModeIntegral scale (center τ) (F τ) (fun x => u (x, physicalTime scale origin τ)))
    let L (τ : ℝ) := (scale : ℂ) ^ 2 * periodicBandPairing S (q' τ) (c τ) -
      periodicBandPairing S (q τ) (fun k => (viscousRate ν k : ℂ) • c τ k)
    let W (τ : ℝ) := periodicBandPairing S (q τ) (fun k => fullProjectedConvection (c τ) (c τ) k)
    let run (τ : ℝ) := (∫ t in A..τ, W t).re
    (∀ τ ∈ I, LinearMap.det (F τ).toLinearEquiv.toLinearMap = 1) →
    (∀ τ ∈ I, HasDerivAt (fun t => (F t).toContinuousLinearMap) (F' τ) τ) →
    (∀ τ ∈ I, HasDerivAt center (center' τ) τ) →
    (∀ τ ∈ I, ∀ k, HasDerivAt (fun t => v t k) (v' τ k) τ) →
    (∀ τ ∈ I, (∀ i j, |F τ (basis j) i| ≤ frameBound) ∧
      scale ^ 3 * (∑ k ∈ S, ‖v τ k‖ ^ 2) ≤ inputProfile ^ 2) →
    IntervalIntegrable L volume A Z →
    (∀ τ ∈ I, |(∫ t in A..τ, L t).re| ≤ b / 8) → b ≤ (Y A).re →
    ((∀ τ ∈ I, b / 2 ≤ (Y τ).re) ∧
      (ν * (Z - A) / (9 * profile ^ 2 / (lower ^ 2 * (b / 2) ^ 2))) * scale⁻¹ ≤
        (dissipationMeasure T ν base u (Ioc r s)).toReal) ∨
      ∃ t ∈ Ioc r s, (Y (normalizedTime scale origin t)).re = b / 2 ∧
        (∀ τ ∈ Ico A (normalizedTime scale origin t), b / 2 < (Y τ).re) ∧
        ∃ t₁ ∈ Ioc r t, run (normalizedTime scale origin t₁) = d ∧
          (∀ τ ∈ Ico A (normalizedTime scale origin t₁), run τ < d) ∧
          (ν * d / Real.sqrt (360 * radius * profile ^ 2)) * scale⁻¹ ≤
            (dissipationMeasure T ν base u (Ioc r t₁)).toReal ∧
          (ν * d * cutoff ^ 2 / (288 * radius * K) ≤
              (dissipationMeasure T ν base u (Ioc r t₁)).toReal ∨
            ∃ P : Finset OwnershipInteractionPacketIndex,
              P.Nonempty ∧
              (∀ z ∈ P, z.2 ∈ Jsource ∧ z.2.MeetsConvectionSupport
                (annularCutoffModes ((cutoff * Real.sqrt scale) * scale)) S) ∧
              charge ^ 2 ≤ affineBundleChargeSq hu r t₁ P ∧
              ∃ second : Bool, ∃ Q ⊆ P,
                charge ^ 2 / 2 ≤ affineBundleChargeSq hu r t₁ Q ∧
                ∃ x ∈ events, x.1 = Q.image (fun z => if second then z.2.2 else z.2.1) ∧
                  AffineStrictParentAtLevel hu r t₁ level x ∧
                  ∀ n ∈ ownershipInputClusterModes x.1,
                    frequencyMagnitude n ≤ 4 * ((cutoff * Real.sqrt scale) * scale)) := by
  classical
  intro d profile sourceC C sectors sourceBound charge frontier K
  have hd : 0 < d := by dsimp only [d]; positivity
  obtain ⟨level, hlevel, Λ, hΛ, hparents⟩ :=
    hu.exists_uniform_affineBandCluster_strictParent (ι := Unit) (ρ := Unit) (cutoff := cutoff)
      hν hmean hr hhorizon sectors (by simp [sectors]) 1 (by omega)
      hd hduration hRadius hframeBound hinputProfile hlower hcutoff
  refine ⟨level, hlevel, Λ, hΛ, ?_⟩
  intro scale hscale
  have hscale₀ : 0 < scale := zero_lt_one.trans_le (hΛ.trans hscale)
  obtain ⟨Jsource, events, hevents, hparents⟩ := hparents scale hscale
  refine ⟨Jsource, events, hevents, ?_⟩
  intro s hrs hsh origin base S hS₀ hSlo hS hlen F center v F' center' v'
    A Z I c q q' Y L W run hdet hF hcenter hv hprofile hL hallow hstart
  rcases hu.affineBand_residence_or_firstDrop_payment hν hmean hscale₀ hr.1 hrs.le
      (hsh.trans_lt hhorizon) base hlower (zero_lt_one.trans_le hRadius) hframeBound hinputProfile hb
      S hS₀ hSlo hS F center v F' center' v'
      hdet hF hcenter hv hprofile hL hallow hstart with hres | hdrop
  · exact Or.inl hres
  · right
    obtain ⟨t, ht, hY, hYfirst, t₁, ht₁, hrun, hrunfirst, hrootpay, _⟩ := hdrop
    refine ⟨t, ht, hY, hYfirst, t₁, ht₁, hrun, hrunfirst, hrootpay, ?_⟩
    have ht₁s : t₁ ≤ s := ht₁.2.trans ht.2
    have ht₁h : t₁ ≤ horizon := ht₁s.trans hsh
    have hnormtime : A ≤ normalizedTime scale origin t₁ :=
      normalizedTime_monotone scale origin ht₁.1.le
    have hsub : Icc A (normalizedTime scale origin t₁) ⊆ I :=
      Icc_subset_Icc_right (normalizedTime_monotone scale origin ht₁s)
    have hlen₁ : scale ^ 2 * (t₁ - r) ≤ duration :=
      (mul_le_mul_of_nonneg_left (sub_le_sub_right ht₁s r) (sq_nonneg scale)).trans hlen
    let G (_i _j : Unit) (τ : ℝ) := q τ
    let H := maskedOutputCluster ({()} : Finset Unit) sectors (fun _ => Set.univ)
      (fun _ => (1 : ℂ)) G
    have hpoint (τ : ℝ) : normalizedConvectionPairing S scale origin u H τ = W τ := by
      rw [normalizedConvectionPairing_eq_periodicBandPairing]
      have heq : H τ = q τ := by
        funext k
        exact maskedOutputCluster_singleton q τ k
      rw [heq]
    have hchargeW : d ≤ ‖∫ τ in Ioc A (normalizedTime scale origin t₁), W τ‖ := by
      have hrun' : (∫ τ in Ioc A (normalizedTime scale origin t₁), W τ).re = d := by
        rw [← intervalIntegral.integral_of_le hnormtime]
        exact hrun
      exact hrun'.symm.le.trans (Complex.re_le_norm _)
    have hwork : d ≤ ‖∫ τ in Ioc A (normalizedTime scale origin t₁),
        normalizedConvectionPairing S scale origin u H τ‖ := by
      have heq : (∫ τ in Ioc A (normalizedTime scale origin t₁),
          normalizedConvectionPairing S scale origin u H τ) = ∫ τ in Ioc A (normalizedTime scale origin t₁), W τ := by
        exact integral_congr_ae (Filter.Eventually.of_forall hpoint)
      rw [heq]
      exact hchargeW
    have hderiv (i : Unit) (_hi : i ∈ ({()} : Finset Unit)) (j : Unit) (_hj : j ∈ sectors)
        (τ : ℝ) (hτ : τ ∈ Icc A (normalizedTime scale origin t₁)) :
        HasDerivWithinAt (fun t => (F t).toContinuousLinearMap) (F' τ) (Icc A (normalizedTime scale origin t₁)) τ ∧
        HasDerivWithinAt center (center' τ) (Icc A (normalizedTime scale origin t₁)) τ ∧
        ∀ k, HasDerivWithinAt (fun t => v t k) (v' τ k) (Icc A (normalizedTime scale origin t₁)) τ :=
      ⟨(hF τ (hsub hτ)).hasDerivWithinAt, (hcenter τ (hsub hτ)).hasDerivWithinAt,
        fun k => (hv τ (hsub hτ) k).hasDerivWithinAt⟩
    have hoverlap (τ : ℝ) (_hτ : τ ∈ Icc A (normalizedTime scale origin t₁)) :
        (({()} : Finset Unit).filter (fun _ => τ ∈ (Set.univ : Set ℝ))).card ≤ 1 := by simp
    have henergy (τ : ℝ) (hτ : τ ∈ Icc A (normalizedTime scale origin t₁))
        (i : Unit) (_hi : i ∈ ({()} : Finset Unit)) (_hti : τ ∈ (Set.univ : Set ℝ))
        (j : Unit) (_hj : j ∈ sectors) :
        (∀ a b, |F τ (basis b) a| ≤ frameBound) ∧
          scale ^ 3 * (∑ k ∈ S, ‖v τ k‖ ^ 2) ≤ inputProfile ^ 2 := hprofile τ (hsub hτ)
    have hresult := hparents ht₁.1 ht₁h origin base S hS₀ hS hSlo ({()} : Finset Unit)
      (fun _ => Set.univ) (fun _ => (1 : ℂ))
      (fun _ _ τ => (F τ).toContinuousLinearMap) (fun _ _ => F')
      (fun _ _ => center) (fun _ _ => center') (fun _ _ => v) (fun _ _ => v')
      (by intro i hi; exact MeasurableSet.univ) hderiv (by simp)
      (by intro τ hτ; simp) henergy hlen₁ hwork
    rcases hresult with hpay | ⟨P, hPne, hP, hmass, p, hp, heq, hfirst, htest,
      second, Q, hQP, hQmass, hQfloor, x, hx, hxQ, hxparent, hxfreq⟩
    · exact Or.inl hpay
    · exact Or.inr ⟨P, hPne, hP, hmass, second, Q, hQP, hQmass, x, hx, hxQ, hxparent, hxfreq⟩

end NavierStokes
