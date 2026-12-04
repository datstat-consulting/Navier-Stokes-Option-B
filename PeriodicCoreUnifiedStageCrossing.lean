import PeriodicCoreCommonRegistryCrossing
import PeriodicSourceCoverageRestriction

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

set_option maxHeartbeats 12000000 in
/-- The core crossing uses the single registry and parent resolution returned
    by unified saturation for its supported and unrestricted branches. -/
theorem SolvesOn.exists_periodic_core_backward_crossing_from_unified_saturation
    {T ν scale origin r s ρ R frontier cap M S sourceCharge level current horizon : ℝ}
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
    (J : Finset OwnershipSpatialSourceIndex) (events active : Finset FloorTaylorEvent)
    (budget : ℝ) (hbudget : 0 < budget)
    (hsourceChargeEq : sourceCharge = (frontier / 32) / 4)
    (hcurrentHorizon : current ≤ horizon)
    (hfloor : RecurrentBlockBandExit.heatInputFloor scale ≤ ρ * scale / 16)
    (hcoreBudget : (2 * Real.sqrt ((R / ρ) ^ 4 * (360 * R))) * Real.sqrt S ≤ budget)
    (hexteriorBudget : 360 * R * S ≤ budget ^ 2)
    (hlinearBudget : (360 * R) * (ν * ρ ^ 2)⁻¹ ^ 2 * (M + 2 * (ν * R ^ 2)) ^ 2 * S ≤ budget ^ 2)
    (hsource : SupportedPhysicalL2SourceCoverage hu horizon sourceCharge budget J)
    (hresolution : RegisteredHighWindowResolution (reset := r) (scale := scale)
      (d := (sourceCharge / (4 * budget)) / Real.sqrt 2) (level := level) hu J events active current)
    (hregistered : UnrestrictedPhysicalL2SourceCoverage hu horizon sourceCharge budget J) :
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
    s ≤ current →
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
          CoreActivePacketParent (reset := r) (d := (sourceCharge / (4 * budget)) / Real.sqrt 2) (level := level)
            (start := physicalTime scale origin q) (finish := s) hu O J events active) ∨
          (frontier / 32 ≤ |∫ t in q..b, ⟪res 2 t, z t⟫_ℝ| ∧
            CoreActivePacketParent (reset := r) (d := (sourceCharge / (4 * budget)) / Real.sqrt 2) (level := level)
              (start := physicalTime scale origin q) (finish := s) hu O J events active) ∨
          (∃ i : Fin 3, frontier / 32 ≤ |∫ t in q..b, ⟪res (periodicCoreMixedResidualIndex i) t, z t⟫_ℝ| ∧
            CoreActivePacketParent (reset := r) (d := (sourceCharge / (4 * budget)) / Real.sqrt 2) (level := level)
              (start := physicalTime scale origin q) (finish := s) hu O J events active) ∨
          (∃ i : Fin 2, frontier / 32 ≤ |∫ t in q..b, ⟪res (periodicCoreLinearResidualIndex i) t, z t⟫_ℝ| ∧
            ∃ v : ℝ → PeriodicCoreEnergySpace O, v b = 0 ∧
              (∀ t ∈ Icc q b, HasDerivWithinAt v
                (A.adjoint (v t) - (periodicCoreLinearResidualOperator O ν scale (P t) (P' t) i).adjoint (z t)) (Icc q b) t) ∧
              (∀ t ∈ Icc q b, ‖v t‖ ^ 2 ≤ κ⁻¹ * (M + 2 * (ν * R ^ 2)) ^ 2 * ∫ t in q..b, ‖z t‖ ^ 2) ∧
              (sourceCharge ≤ |⟪E (fun k => c q k), v q⟫_ℝ| ∨
                ∃ packets : Finset OwnershipInteractionPacketIndex,
                  (∀ k ∈ packets, k.2 ∈ J) ∧
                    (sourceCharge / (4 * budget)) ^ 2 ≤
                      affineBundleChargeSq hu (physicalTime scale origin q) s packets)) ∨
          ∃ j : Fin 8, (j = 6 ∨ j = 7) ∧
            frontier / 32 ≤ |∫ t in q..b, ⟪res j t, z t⟫_ℝ| ∧
            ∃ packets : Finset OwnershipInteractionPacketIndex,
              (∀ k ∈ packets, k.2 ∈ J) ∧
                (sourceCharge / (4 * budget)) ^ 2 ≤
                  affineBundleChargeSq hu (physicalTime scale origin q) s packets)) := by
  intro a b I Qℝ Cℝ G G' P P' c E y f res A κ K pay hcurrent hp hQC hP' hfilter hP'bound hsize hhit
  have hcharge : 0 < sourceCharge := by rw [hsourceChargeEq]; positivity
  have hchargeBound : 2 * sourceCharge ≤ frontier / 32 := by rw [hsourceChargeEq]; linarith
  have hregisteredS : UnrestrictedPhysicalL2SourceCoverage hu s sourceCharge budget J :=
    hregistered.mono_horizon (hcurrent.trans hcurrentHorizon)
  have hcore := hu.coreSupportedSourceCoverageAt_of_unified (reset := r) (scale := scale) (ρ := ρ)
    (K := 2 * K) (S := S) hr hscale hρ hcharge (by positivity) hS.le hbudget hcurrentHorizon hfloor hcoreBudget
      O J events active hsource hresolution
  have hcore' : CoreSupportedSourceCoverageAt (reset := r) (scale := scale) (ρ := ρ)
      (charge := (frontier / 32) / 4) (K := 2 * K) (S := S)
      (d := (sourceCharge / (4 * budget)) / Real.sqrt 2) (level := level) hu O J events active current := by
    rw [← hsourceChargeEq]
    exact hcore
  exact hu.exists_periodic_core_backward_crossing_with_common_registry (d := (sourceCharge / (4 * budget)) / Real.sqrt 2)
    (sourceCharge := sourceCharge) hmean hν hscale hr hrs hs hρ hR hfrontier hcap hM hS hwindow
    O hO hlo hhi p₀ p₂ p'₀ p'₂ Q C Q' C' φ hφ base J events active J budget hbudget.le
    hcharge hchargeBound hexteriorBudget hlinearBudget hregisteredS hcore' hcurrent hp hQC hP' hfilter hP'bound hsize hhit

end NavierStokes
