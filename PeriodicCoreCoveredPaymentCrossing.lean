import PeriodicCoreSourceCoverage
import PeriodicCoreQuadraticResidual
import PeriodicCoreCoveredCrossing

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

set_option maxHeartbeats 12000000 in
/-- A covered core crossing retains its active source parent and has a
    physical payment even when one of the grouped residuals is charged. -/
theorem SolvesOn.exists_periodic_core_backward_crossing_with_coveredSource_and_payment
    {T ν scale origin r s ρ R frontier cap M S level current : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hν : 0 < ν) (hscale : 0 < scale) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T)
    (hρ : 0 < ρ) (hR : 0 < R) (hfrontier : 0 < frontier) (hcap : 0 < cap) (hM : 0 ≤ M) (hS : 0 < S)
    (hwindow : Real.log (2 * cap / frontier) / (ν * ρ ^ 2) ≤ S)
    (O : Finset WaveVector) (hO : 0 ∉ O)
    (hlo : ∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k) (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale)
    (p₀ p₂ p'₀ p'₂ : ℝ → WaveVector → ℝ)
    (Q C : ℝ → PeriodicSignalL2 →L[ℂ] PeriodicSignalL2) (Q' C' : ℝ → PeriodicSignalL2 →L[ℝ] PeriodicSignalL2)
    (φ : PeriodicCoreEnergySpace O) (hφ : ‖φ‖ = 1) (base : Space)
    (J : Finset OwnershipSpatialSourceIndex) (events active : Finset FloorTaylorEvent) :
    let a := normalizedTime scale origin r
    let b := normalizedTime scale origin s
    let I := Icc a b
    let Qℝ (t : ℝ) := (Q t).restrictScalars ℝ
    let Cℝ (t : ℝ) := (C t).restrictScalars ℝ
    let G (t : ℝ) := periodicCoreSignalFilter O (p₀ t) (p₂ t) (Qℝ t) (Cℝ t)
    let G' (t : ℝ) := periodicCoreSignalFilter O (p₀ t) (p'₂ t) (Qℝ t) (Cℝ t) +
      periodicCoreSignalFilter O (p₀ t) (p₂ t) (Q' t) (Cℝ t) + periodicCoreSignalFilter O (p₀ t) (p₂ t) (Qℝ t) (C' t) +
      periodicCoreSignalFilter O (p'₀ t) (p₂ t) (Qℝ t) (Cℝ t)
    let P (t : ℝ) := periodicCoreModeFilter O (G t)
    let P' (t : ℝ) := periodicCoreModeFilter O (G' t)
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, physicalTime scale origin t))
    let E := periodicCoreEnergyTransport O scale
    let y (t : ℝ) := E (P t (fun k => c t k))
    let f (t : ℝ) := E (periodicCoreQuadraticModes scale (P t) (c t))
    let res (j : Fin 8) (t : ℝ) := E (periodicCoreResidualModes ν scale (P t) (P' t) (c t) j)
    let A := periodicCoreEnergyViscosity O ν scale
    let κ := ν * ρ ^ 2
    let K := Real.sqrt ((R / ρ) ^ 4 * (360 * R))
    let pay := periodicCoreCrossingPayment ν ρ R frontier M S
    CoreBackwardSourceCoverage (reset := r) (scale := scale) (ρ := ρ) (charge := frontier / 4)
      (K := K) (S := S) (level := level) hu O J events active current → s ≤ current →
    (∀ t ∈ I, ∀ k ∈ O, HasDerivWithinAt (fun q => p₀ q k) (p'₀ t k) I t ∧
      HasDerivWithinAt (fun q => p₂ q k) (p'₂ t k) I t) →
    (∀ t ∈ I, HasDerivWithinAt Qℝ (Q' t) I t ∧ HasDerivWithinAt Cℝ (C' t) I t) →
    ContinuousOn P' I → (∀ t ∈ I, ‖periodicCoreComplexFilter O (p₀ t) (p₂ t) (Q t) (C t)‖ ≤ 1) →
    (∀ t ∈ I, ‖periodicCoreEnergyMap O (P' t)‖ ≤ M) →
    (∀ t ∈ I, ‖y t‖ ≤ cap) → frontier ≤ |⟪y b, φ⟫_ℝ| →
    ∃ z : ℝ → PeriodicCoreEnergySpace O, z b = φ ∧
      (∀ t ∈ I, HasDerivWithinAt z (A.adjoint (z t)) I t) ∧
      (∀ t ∈ I, ‖z t‖ ≤ Real.exp (-κ * (b - t))) ∧ (∫ t in a..b, ‖z t‖ ^ 2) ≤ 1 / (2 * κ) ∧
      (frontier / 2 ≤ |⟪y a, z a⟫_ℝ| ∨ ∃ q ∈ Ioo a b, |⟪y q, z q⟫_ℝ| = frontier / 2 ∧
        (∀ t ∈ Ioc q b, frontier / 2 < |⟪y t, z t⟫_ℝ|) ∧ b - q ≤ S ∧
        0 < pay ∧ pay * scale⁻¹ ≤ (dissipationMeasure T ν base u (Ioc (physicalTime scale origin q) s)).toReal ∧
        ((frontier / 4 ≤ |∫ t in q..b, ⟪f t, z t⟫_ℝ| ∧ (ν * (frontier / 4) / K) * scale⁻¹ ≤
          (dissipationMeasure T ν base u (Ioc (physicalTime scale origin q) s)).toReal ∧
          frontier / 4 ≤ |∫ t in Ioc (physicalTime scale origin q) s,
            (⟪periodicCorePhysicalSourceTest O scale origin p₀ p₂ Q C z t,
              normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re| ∧
          (∀ t ∈ Icc (physicalTime scale origin q) s,
            ‖periodicCorePhysicalSourceTest O scale origin p₀ p₂ Q C z t‖ ≤ scale * K) ∧
          ∃ packets : Finset OwnershipInteractionPacketIndex,
            (∀ j ∈ packets, j.2 ∈ J ∧ (ownershipInputPacketModes j.2.1 ∩ O).Nonempty ∧
              (ownershipInputPacketModes j.2.2 ∩ O).Nonempty) ∧
            ((frontier / 4) / (2 * (K * Real.sqrt S))) ^ 2 ≤
              affineBundleChargeSq hu (physicalTime scale origin q) s packets ∧
            ∃ second : Bool, ∃ V ⊆ packets,
              ((frontier / 4) / (2 * (K * Real.sqrt S))) ^ 2 / 2 ≤
                affineBundleChargeSq hu (physicalTime scale origin q) s V ∧
              ∃ x ∈ events, x ∈ active ∧ x.1 = V.image (fun j => if second then j.2.2 else j.2.1) ∧
                AffineStrictParentAtLevel hu r s level x) ∨
          ∃ j, frontier / 32 ≤ |∫ t in q..b, ⟪res j t, z t⟫_ℝ|)) := by
  intro a b I Qℝ Cℝ G G' P P' c E y f res A κ K pay hcoverage hcurrent hp hQC hP' hfilter hP'bound hsize hhit
  have hpaypos : 0 < pay := periodicCoreCrossingPayment_pos hν hρ hR hfrontier hM hS
  obtain ⟨z, hterm, hder, hdec, hsq, hcross⟩ :=
    hu.exists_periodic_core_backward_crossing_with_coveredSource hν hscale hr hrs hs hρ hR hfrontier hcap hwindow
      O hO hlo hhi p₀ p₂ p'₀ p'₂ Q C Q' C' φ hφ base J events active
      hcoverage hcurrent hp hQC hP' hfilter hsize hhit
  have hP : ContinuousOn P I := by
    intro t ht
    exact (hasDerivWithinAt_periodicCoreModeFilter O (hasDerivWithinAt_periodicCoreSignalFilter O
      (fun k hk => (hp t ht k hk).1) (fun k hk => (hp t ht k hk).2)
      (hQC t ht).1 (hQC t ht).2)).continuousWithinAt
  have hz : ContinuousOn z I := fun t ht => (hder t ht).continuousWithinAt
  have hbound (t : ℝ) (ht : t ∈ I) :
      ‖periodicCoreEnergyMap O (P t)‖ ≤ 1 ∧ ‖periodicCoreEnergyMap O (P' t)‖ ≤ M := by
    refine ⟨?_, hP'bound t ht⟩
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    have h := (periodicCoreComplexFilter O (p₀ t) (p₂ t) (Q t) (C t)).le_opNorm x
    rw [periodicCoreComplexFilter_apply] at h
    change ‖periodicCoreEnergyMap O (P t) x‖ ≤ _ at h
    exact h.trans (mul_le_of_le_one_left (norm_nonneg _) (hfilter t ht))
  refine ⟨z, hterm, hder, hdec, hsq, hcross.imp_right ?_⟩
  rintro ⟨q, hq, hhalf, hafter, hlength, hbranch⟩
  have hpayment : pay * scale⁻¹ ≤
      (dissipationMeasure T ν base u (Ioc (physicalTime scale origin q) s)).toReal := by
    have hinv : 0 ≤ scale⁻¹ := inv_nonneg.mpr hscale.le
    rcases hbranch with hcore | hres
    · have hmin : pay ≤ ν * (frontier / 4) / K := by
        dsimp only [pay, periodicCoreCrossingPayment, K]
        exact min_le_left _ _
      exact (mul_le_mul_of_nonneg_right hmin hinv).trans hcore.2.1
    · have hrespay := hu.root_payment_of_periodicCoreResidual_at_crossing hmean hν hscale hr hs
        hρ hR hM (show 0 < frontier / 32 by positivity) O hO hlo hhi P P' z base
        hq hlength hP hP' hz hbound hdec hres
      have hmin : pay ≤ min
          (ν * (frontier / 32) ^ 2 / (S * ((M + 2 * (ν * R ^ 2)) ^ 2 / ρ ^ 2)))
          (ν * (frontier / 32) / (2 * (Real.sqrt (17280 * R) * (1 + 4 * (R / ρ) ^ 2)))) := by
        dsimp only [pay, periodicCoreCrossingPayment]
        exact min_le_right _ _
      exact (mul_le_mul_of_nonneg_right hmin hinv).trans hrespay
  exact ⟨q, hq, hhalf, hafter, hlength, hpaypos, hpayment, hbranch⟩

end NavierStokes
