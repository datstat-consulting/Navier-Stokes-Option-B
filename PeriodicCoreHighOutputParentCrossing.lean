import PeriodicCoreFlexibleAllCrossing
import PeriodicCoreExteriorHighOutputPackets
import PeriodicCoreLinearHighOutputPackets
import PeriodicHighOutputSaturationSupport
import PeriodicSourceCoverageRestriction
import PeriodicCoreRegisteredParentAtCrossing


open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

set_option maxHeartbeats 6000000 in
/-- A charged exterior residual on a backward crossing selects packets from
    the common preassigned spatial list. -/
theorem SolvesOn.periodicCoreExteriorResidual_at_crossing_highOutput_packets
    {T ν scale origin r s horizon q δ R S bound floor ρ : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hscale : 0 < scale) (hr : 0 ≤ r) (hs : s < T) (hshorizon : s ≤ horizon)
    (hfloor : 0 < floor) (hgap : 8 * floor ≤ ρ * scale)
    (hR : 0 ≤ R) (hS : 0 ≤ S) (hbound : 0 ≤ bound) (hbudgetBound : 360 * R * S ≤ bound ^ 2)
    (O : Finset WaveVector) (hO : 0 ∉ O) (hlo : ∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k) (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale)
    (P P' : ℝ → ModeState O →L[ℝ] ModeState O) (z : ℝ → PeriodicCoreEnergySpace O) (j : Fin 8)
    (J : Finset OwnershipSpatialSourceIndex) (hcoverage : HighOutputPhysicalL2SourceCoverage hu horizon δ bound J) :
    let a := normalizedTime scale origin r
    let b := normalizedTime scale origin s
    let I := Icc a b
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, physicalTime scale origin t))
    let E := periodicCoreEnergyTransport O scale
    q ∈ Ioo a b → (j = 6 ∨ j = 7) → ContinuousOn P I → ContinuousOn z I →
    (∀ t ∈ I, ‖periodicCoreEnergyMap O (P t)‖ ≤ 1) → (∫ t in q..b, ‖z t‖ ^ 2) ≤ S →
    δ ≤ |∫ t in q..b, ⟪E (periodicCoreResidualModes ν scale (P t) (P' t) (c t) j), z t⟫_ℝ| →
    ∃ packets : Finset OwnershipInteractionPacketIndex,
      (∀ k ∈ packets, k.2 ∈ J ∧ (ownershipInputPacketAboveFloor floor k.2.1 ∨
        ownershipInputPacketAboveFloor floor k.2.2)) ∧ (δ / (4 * bound)) ^ 2 ≤
        affineBundleChargeSq hu (physicalTime scale origin q) s packets := by
  intro a b I c E hq hj hP hz hboundP hbudget hcharge
  let start := physicalTime scale origin q
  have hstart : 0 ≤ start := hr.trans ((physicalTime_normalizedTime hscale.ne' origin r).symm.trans_le
    (physicalTime_monotone scale origin hq.1.le))
  have hstarts : start < s := by
    have hfactor : 0 < scale⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hscale)
    calc
      start < physicalTime scale origin b := by
        dsimp only [start, physicalTime]
        linarith [mul_lt_mul_of_pos_left hq.2 hfactor]
      _ = s := physicalTime_normalizedTime hscale.ne' origin s
  have hclock : normalizedTime scale origin start = q := by
    dsimp only [start, normalizedTime, physicalTime]
    field_simp [hscale.ne']
    <;> ring
  have hsub : Icc q b ⊆ I := Icc_subset_Icc_left hq.1.le
  have hPsub : ContinuousOn P (Icc (normalizedTime scale origin start) b) := by
    rw [hclock]
    exact hP.mono hsub
  have hzsub : ContinuousOn z (Icc (normalizedTime scale origin start) b) := by
    rw [hclock]
    exact hz.mono hsub
  have hboundsub : ∀ t ∈ Icc (normalizedTime scale origin start) b,
      ‖periodicCoreEnergyMap O (P t)‖ ≤ 1 := by
    rw [hclock]
    exact fun t ht => hboundP t (hsub ht)
  have hbudgetsub : (∫ t in (normalizedTime scale origin start)..b, ‖z t‖ ^ 2) ≤ S := by
    rw [hclock]
    exact hbudget
  rcases hj with rfl | rfl
  · have hc : δ ≤ |∫ t in (normalizedTime scale origin start)..b,
        ⟪E (periodicCoreResidualModes ν scale (P t) (P' t) (c t) 6), z t⟫_ℝ| := by
      rw [hclock]
      exact hcharge
    exact hu.periodicCoreExteriorSix_emits_highOutput_packets (origin := origin)
      hν hmean hscale hstart hstarts hs hshorizon hfloor hgap hR hS hbound hbudgetBound O hO hlo hhi P P' z J hcoverage
        hPsub hzsub hboundsub hbudgetsub hc
  · have hc : δ ≤ |∫ t in (normalizedTime scale origin start)..b,
        ⟪E (periodicCoreResidualModes ν scale (P t) (P' t) (c t) 7), z t⟫_ℝ| := by
      rw [hclock]
      exact hcharge
    exact hu.periodicCoreExteriorSeven_emits_highOutput_packets (origin := origin)
      hν hmean hscale hstart hstarts hs hshorizon hfloor hgap hR hS hbound hbudgetBound O hO hlo hhi P P' z J hcoverage
        hPsub hzsub hboundsub hbudgetsub hc

set_option maxHeartbeats 6000000 in
/-- The linear residual on a backward crossing gives a reset endpoint or
    packets from the common preassigned spatial list. -/
theorem SolvesOn.periodicCoreLinearResidual_at_crossing_highOutput_packets
    {T ν scale origin r s horizon q δ ρ R M S bound floor : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hscale : 0 < scale) (hr : 0 ≤ r) (hs : s < T) (hshorizon : s ≤ horizon)
    (hfloor : 0 < floor) (hgap : 8 * floor ≤ ρ * scale)
    (hδ : 0 < δ) (hρ : 0 < ρ) (hR : 0 ≤ R) (hM : 0 ≤ M) (hS : 0 ≤ S) (hbound : 0 ≤ bound)
    (hbudgetBound : (360 * R) * (ν * ρ ^ 2)⁻¹ ^ 2 * (M + 2 * (ν * R ^ 2)) ^ 2 * S ≤ bound ^ 2)
    (O : Finset WaveVector) (hO : 0 ∉ O)
    (hlo : ∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k) (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale)
    (P P' : ℝ → ModeState O →L[ℝ] ModeState O) (φ : ℝ → PeriodicCoreEnergySpace O) (j : Fin 2)
    (J : Finset OwnershipSpatialSourceIndex) (hcoverage : HighOutputPhysicalL2SourceCoverage hu horizon (δ / 2) bound J) :
    let a := normalizedTime scale origin r
    let b := normalizedTime scale origin s
    let I := Icc a b
    let W := Icc q b
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, physicalTime scale origin t))
    let E := periodicCoreEnergyTransport O scale
    let A := periodicCoreEnergyViscosity O ν scale
    let x (t : ℝ) := E (fun k => c t k)
    let B (t : ℝ) := periodicCoreLinearResidualOperator O ν scale (P t) (P' t) j
    let g (t : ℝ) := (B t).adjoint (φ t)
    let Rj (t : ℝ) := E (periodicCoreResidualModes ν scale (P t) (P' t) (c t)
      (periodicCoreLinearResidualIndex j))
    let κ := ν * ρ ^ 2
    let C := M + 2 * (ν * R ^ 2)
    q ∈ Ioo a b → ContinuousOn P I → ContinuousOn P' I → ContinuousOn φ I →
    (∀ t ∈ I, ‖periodicCoreEnergyMap O (P t)‖ ≤ 1 ∧ ‖periodicCoreEnergyMap O (P' t)‖ ≤ M) →
    (∫ t in q..b, ‖φ t‖ ^ 2) ≤ S → δ ≤ |∫ t in q..b, ⟪Rj t, φ t⟫_ℝ| →
    ∃ z : ℝ → PeriodicCoreEnergySpace O,
      z b = 0 ∧ (∀ t ∈ W, HasDerivWithinAt z (A.adjoint (z t) - g t) W t) ∧
      (∀ t ∈ W, ‖z t‖ ^ 2 ≤ κ⁻¹ * C ^ 2 * ∫ v in q..b, ‖φ v‖ ^ 2) ∧
      (δ / 2 ≤ |⟪x q, z q⟫_ℝ| ∨
        ∃ packets : Finset OwnershipInteractionPacketIndex,
          (∀ k ∈ packets, k.2 ∈ J ∧ (ownershipInputPacketAboveFloor floor k.2.1 ∨
        ownershipInputPacketAboveFloor floor k.2.2)) ∧ ((δ / 2) / (4 * bound)) ^ 2 ≤
            affineBundleChargeSq hu (physicalTime scale origin q) s packets) := by
  intro a b I W c E A x B g Rj κ C hq hP hP' hφ hboundP hbudget hcharge
  let start := physicalTime scale origin q
  have hstart : 0 ≤ start := hr.trans ((physicalTime_normalizedTime hscale.ne' origin r).symm.trans_le
    (physicalTime_monotone scale origin hq.1.le))
  have hstarts : start < s := by
    have hfactor : 0 < scale⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hscale)
    calc
      start < physicalTime scale origin b := by
        dsimp only [start, physicalTime]
        linarith [mul_lt_mul_of_pos_left hq.2 hfactor]
      _ = s := physicalTime_normalizedTime hscale.ne' origin s
  have hclock : normalizedTime scale origin start = q := by
    dsimp only [start, normalizedTime, physicalTime]
    field_simp [hscale.ne']
    <;> ring
  have hsub : W ⊆ I := Icc_subset_Icc_left hq.1.le
  have hPsub : ContinuousOn P (Icc (normalizedTime scale origin start) b) := by
    rw [hclock]
    exact hP.mono hsub
  have hP'sub : ContinuousOn P' (Icc (normalizedTime scale origin start) b) := by
    rw [hclock]
    exact hP'.mono hsub
  have hφsub : ContinuousOn φ (Icc (normalizedTime scale origin start) b) := by
    rw [hclock]
    exact hφ.mono hsub
  have hboundsub : ∀ t ∈ Icc (normalizedTime scale origin start) b,
      ‖periodicCoreEnergyMap O (P t)‖ ≤ 1 ∧ ‖periodicCoreEnergyMap O (P' t)‖ ≤ M := by
    rw [hclock]
    exact fun t ht => hboundP t (hsub ht)
  have hbudgetsub : (∫ t in (normalizedTime scale origin start)..b, ‖φ t‖ ^ 2) ≤ S := by
    rw [hclock]
    exact hbudget
  have hchargesub : δ ≤ |∫ t in (normalizedTime scale origin start)..b, ⟪Rj t, φ t⟫_ℝ| := by
    rw [hclock]
    exact hcharge
  have h := hu.periodicCoreLinearResidual_endpoint_or_highOutput_packets (origin := origin)
    hν hmean hscale hstart hstarts hs hshorizon hfloor hgap hδ hρ hR hM hS hbound hbudgetBound
      O hO hlo hhi P P' φ j J hcoverage hPsub hP'sub hφsub hboundsub hbudgetsub hchargesub
  simpa only [hclock] using h

end NavierStokes


open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

set_option maxHeartbeats 12000000 in
/-- All grouped finite-core crossing channels are converted, and the linear
    and exterior packet branches use one preassigned spatial registry. -/
theorem SolvesOn.exists_periodic_core_backward_crossing_with_highOutput_registry
    {T ν scale origin r s ρ R frontier cap M S d sourceCharge level current : ℝ}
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
    (registered : Finset OwnershipSpatialSourceIndex) (budget : ℝ) (hbudget₀ : 0 ≤ budget)
    (hsourceCharge : 0 < sourceCharge) (hsourceChargeBound : 2 * sourceCharge ≤ frontier / 32)
    (hexteriorBudget : 360 * R * S ≤ budget ^ 2)
    (hlinearBudget : (360 * R) * (ν * ρ ^ 2)⁻¹ ^ 2 * (M + 2 * (ν * R ^ 2)) ^ 2 * S ≤ budget ^ 2)
    (hregistered : UnrestrictedPhysicalL2SourceCoverage hu s sourceCharge budget registered)
    (hhighOutput : HighOutputPhysicalL2SourceCoverage hu s sourceCharge budget registered)
    (hfloor : 0 < RecurrentBlockBandExit.heatInputFloor scale)
    (hgap : 8 * RecurrentBlockBandExit.heatInputFloor scale ≤ ρ * scale) :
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
    CoreSupportedSourceCoverageAt (reset := r) (scale := scale) (ρ := ρ) (charge := (frontier / 32) / 4)
      (K := 2 * K) (S := S) (d := d) (level := level) hu O J events active current → s ≤ current →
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
          CoreActivePacketParent (reset := r) (d := d) (level := level)
            (start := physicalTime scale origin q) (finish := s) hu O J events active) ∨
          (frontier / 32 ≤ |∫ t in q..b, ⟪res 2 t, z t⟫_ℝ| ∧
            CoreActivePacketParent (reset := r) (d := d) (level := level)
              (start := physicalTime scale origin q) (finish := s) hu O J events active) ∨
          (∃ i : Fin 3, frontier / 32 ≤ |∫ t in q..b, ⟪res (periodicCoreMixedResidualIndex i) t, z t⟫_ℝ| ∧
            CoreActivePacketParent (reset := r) (d := d) (level := level)
              (start := physicalTime scale origin q) (finish := s) hu O J events active) ∨
          (∃ i : Fin 2, frontier / 32 ≤ |∫ t in q..b, ⟪res (periodicCoreLinearResidualIndex i) t, z t⟫_ℝ| ∧
            ∃ v : ℝ → PeriodicCoreEnergySpace O, v b = 0 ∧
              (∀ t ∈ Icc q b, HasDerivWithinAt v
                (A.adjoint (v t) - (periodicCoreLinearResidualOperator O ν scale (P t) (P' t) i).adjoint (z t)) (Icc q b) t) ∧
              (∀ t ∈ Icc q b, ‖v t‖ ^ 2 ≤ κ⁻¹ * (M + 2 * (ν * R ^ 2)) ^ 2 * ∫ t in q..b, ‖z t‖ ^ 2) ∧
              (sourceCharge ≤ |⟪E (fun k => c q k), v q⟫_ℝ| ∨
                ∃ packets : Finset OwnershipInteractionPacketIndex,
                  (∀ k ∈ packets, k.2 ∈ registered ∧
                    (ownershipInputPacketAboveFloor (RecurrentBlockBandExit.heatInputFloor scale) k.2.1 ∨
                      ownershipInputPacketAboveFloor (RecurrentBlockBandExit.heatInputFloor scale) k.2.2)) ∧
                    (sourceCharge / (4 * budget)) ^ 2 ≤
                      affineBundleChargeSq hu (physicalTime scale origin q) s packets)) ∨
          ∃ j : Fin 8, (j = 6 ∨ j = 7) ∧
            frontier / 32 ≤ |∫ t in q..b, ⟪res j t, z t⟫_ℝ| ∧
            ∃ packets : Finset OwnershipInteractionPacketIndex,
              (∀ k ∈ packets, k.2 ∈ registered ∧
                    (ownershipInputPacketAboveFloor (RecurrentBlockBandExit.heatInputFloor scale) k.2.1 ∨
                      ownershipInputPacketAboveFloor (RecurrentBlockBandExit.heatInputFloor scale) k.2.2)) ∧
                (sourceCharge / (4 * budget)) ^ 2 ≤
                  affineBundleChargeSq hu (physicalTime scale origin q) s packets)) := by
  intro a b I Qℝ Cℝ G G' P P' c E y f res A κ K pay hcoverage hcurrent hp hQC hP' hfilter hP'bound hsize hhit
  obtain ⟨z, hterm, hder, hdec, hsq, hcross⟩ :=
    hu.exists_periodic_core_backward_crossing_with_flexible_packet_conversions hmean hν hscale hr hrs hs hρ hR hfrontier hcap hM hS
      hwindow O hO hlo hhi p₀ p₂ p'₀ p'₂ Q C Q' C' φ hφ base J events active
      hcoverage hcurrent hp hQC hP' hfilter hP'bound hsize hhit
  refine ⟨z, hterm, hder, hdec, hsq, hcross.imp_right ?_⟩
  rintro ⟨q, hq, hhalf, hafter, hwidth, hpaypos, hpayment, hbranch⟩
  refine ⟨q, hq, hhalf, hafter, hwidth, hpaypos, hpayment, ?_⟩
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
  have hsub : Icc q b ⊆ I := Icc_subset_Icc_left hq.1.le
  have hzunit (t : ℝ) (ht : t ∈ I) : ‖z t‖ ≤ 1 := by
    have hκ : 0 ≤ κ := by dsimp only [κ]; positivity
    exact (hdec t ht).trans (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ) (sub_nonneg.mpr ht.2)))
  have hbudget : (∫ t in q..b, ‖z t‖ ^ 2) ≤ S := by
    calc
      _ ≤ ∫ _t in q..b, (1 : ℝ) := by
        apply intervalIntegral.integral_mono_on hq.2.le
          (((hz.mono hsub).norm.pow 2).intervalIntegrable_of_Icc hq.2.le) intervalIntegrable_const
        intro t ht
        simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hzunit t (hsub ht)) 2
      _ = b - q := by simp
      _ ≤ S := hwidth
  rcases hbranch with hcore | hfilterdefect | hmixed | ⟨i, hi, _v, _hterm, _hder, _hbound, _hchoice⟩ |
    ⟨j, hjext, hj, _packets, _hp⟩
  · exact Or.inl hcore
  · exact Or.inr (Or.inl hfilterdefect)
  · exact Or.inr (Or.inr (Or.inl hmixed))
  · have hhalf : (2 * sourceCharge) / 2 = sourceCharge := by ring
    have hregistered' : HighOutputPhysicalL2SourceCoverage hu s ((2 * sourceCharge) / 2) budget registered := by
      rw [hhalf]
      exact hhighOutput
    have hsmall : 2 * sourceCharge ≤ |∫ t in q..b, ⟪res (periodicCoreLinearResidualIndex i) t, z t⟫_ℝ| :=
      hsourceChargeBound.trans hi
    have hlinear := hu.periodicCoreLinearResidual_at_crossing_highOutput_packets (origin := origin)
      hν hmean hscale hr hs le_rfl hfloor hgap (show 0 < 2 * sourceCharge by positivity) hρ hR.le hM hS.le hbudget₀ hlinearBudget
      O hO hlo hhi P P' z i registered hregistered' hq hP hP' hz hbound hbudget hsmall
    rw [hhalf] at hlinear
    obtain ⟨v, hvterm, hvder, hvbound, hvchoice⟩ := hlinear
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, v, hvterm, hvder, hvbound, hvchoice⟩)))
  · have hsmall : sourceCharge ≤ |∫ t in q..b, ⟪res j t, z t⟫_ℝ| := by linarith
    obtain ⟨packets, hlabels, hp⟩ := hu.periodicCoreExteriorResidual_at_crossing_highOutput_packets (origin := origin)
      hν hmean hscale hr hs le_rfl hfloor hgap hR.le hS.le hbudget₀ hexteriorBudget O hO hlo hhi P P' z j registered hhighOutput
      hq hjext hP hz (fun t ht => (hbound t ht).1) hbudget hsmall
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hjext, hj, packets, hlabels, hp⟩)))

end NavierStokes


open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

set_option maxHeartbeats 12000000 in
/-- The core crossing uses the single registry and parent resolution returned
    by unified saturation for its supported and unrestricted branches. -/
theorem SolvesOn.exists_periodic_core_backward_crossing_from_highOutput_saturation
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
    (hregistered : UnrestrictedPhysicalL2SourceCoverage hu horizon sourceCharge budget J)
    (hhighOutput : HighOutputPhysicalL2SourceCoverage hu horizon sourceCharge budget J) :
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
                  (∀ k ∈ packets, k.2 ∈ J ∧
                    (ownershipInputPacketAboveFloor (RecurrentBlockBandExit.heatInputFloor scale) k.2.1 ∨
                      ownershipInputPacketAboveFloor (RecurrentBlockBandExit.heatInputFloor scale) k.2.2)) ∧
                    (sourceCharge / (4 * budget)) ^ 2 ≤
                      affineBundleChargeSq hu (physicalTime scale origin q) s packets)) ∨
          ∃ j : Fin 8, (j = 6 ∨ j = 7) ∧
            frontier / 32 ≤ |∫ t in q..b, ⟪res j t, z t⟫_ℝ| ∧
            ∃ packets : Finset OwnershipInteractionPacketIndex,
              (∀ k ∈ packets, k.2 ∈ J ∧
                    (ownershipInputPacketAboveFloor (RecurrentBlockBandExit.heatInputFloor scale) k.2.1 ∨
                      ownershipInputPacketAboveFloor (RecurrentBlockBandExit.heatInputFloor scale) k.2.2)) ∧
                (sourceCharge / (4 * budget)) ^ 2 ≤
                  affineBundleChargeSq hu (physicalTime scale origin q) s packets)) := by
  intro a b I Qℝ Cℝ G G' P P' c E y f res A κ K pay hcurrent hp hQC hP' hfilter hP'bound hsize hhit
  have hcharge : 0 < sourceCharge := by rw [hsourceChargeEq]; positivity
  have hchargeBound : 2 * sourceCharge ≤ frontier / 32 := by rw [hsourceChargeEq]; linarith
  have hregisteredS : UnrestrictedPhysicalL2SourceCoverage hu s sourceCharge budget J :=
    hregistered.mono_horizon (hcurrent.trans hcurrentHorizon)
  have hhighS : HighOutputPhysicalL2SourceCoverage hu s sourceCharge budget J :=
    hhighOutput.mono_horizon (hcurrent.trans hcurrentHorizon)
  have hfloorPos : 0 < RecurrentBlockBandExit.heatInputFloor scale := by
    dsimp only [RecurrentBlockBandExit.heatInputFloor]; positivity
  have hgap : 8 * RecurrentBlockBandExit.heatInputFloor scale ≤ ρ * scale := by
    have hpositive := mul_pos hρ hscale
    linarith
  have hcore := hu.coreSupportedSourceCoverageAt_of_unified (reset := r) (scale := scale) (ρ := ρ)
    (K := 2 * K) (S := S) hr hscale hρ hcharge (by positivity) hS.le hbudget hcurrentHorizon hfloor hcoreBudget
      O J events active hsource hresolution
  have hcore' : CoreSupportedSourceCoverageAt (reset := r) (scale := scale) (ρ := ρ)
      (charge := (frontier / 32) / 4) (K := 2 * K) (S := S)
      (d := (sourceCharge / (4 * budget)) / Real.sqrt 2) (level := level) hu O J events active current := by
    rw [← hsourceChargeEq]
    exact hcore
  exact hu.exists_periodic_core_backward_crossing_with_highOutput_registry (d := (sourceCharge / (4 * budget)) / Real.sqrt 2)
    (sourceCharge := sourceCharge) hmean hν hscale hr hrs hs hρ hR hfrontier hcap hM hS hwindow
    O hO hlo hhi p₀ p₂ p'₀ p'₂ Q C Q' C' φ hφ base J events active J budget hbudget.le
    hcharge hchargeBound hexteriorBudget hlinearBudget hregisteredS hhighS hfloorPos hgap hcore' hcurrent hp hQC hP' hfilter hP'bound hsize hhit

end NavierStokes


open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

set_option maxHeartbeats 12000000 in
/-- Output-separated source tests convert the registered packet branches
    of a unified saturated crossing to active strict parents. -/
theorem SolvesOn.exists_periodic_core_backward_crossing_with_highOutput_parents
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
    (hregistered : UnrestrictedPhysicalL2SourceCoverage hu horizon sourceCharge budget J)
    (hhighOutput : HighOutputPhysicalL2SourceCoverage hu horizon sourceCharge budget J) :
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
    let d₀ := sourceCharge / (4 * budget)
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
                  (∀ k ∈ packets, k.2 ∈ J) ∧ d₀ ^ 2 ≤ affineBundleChargeSq hu (physicalTime scale origin q) s packets ∧
                  (∃ second : Bool, ∃ P ⊆ packets,
                      d₀ ^ 2 / 4 ≤ affineBundleChargeSq hu (physicalTime scale origin q) s P ∧
                      ∃ x ∈ events, x ∈ active ∧ x.1 = P.image (fun j => if second then j.2.2 else j.2.1) ∧
                        AffineStrictParentAtLevel hu r s level x))) ∨
          ∃ j : Fin 8, (j = 6 ∨ j = 7) ∧
            frontier / 32 ≤ |∫ t in q..b, ⟪res j t, z t⟫_ℝ| ∧
            ∃ packets : Finset OwnershipInteractionPacketIndex,
              (∀ k ∈ packets, k.2 ∈ J) ∧ d₀ ^ 2 ≤ affineBundleChargeSq hu (physicalTime scale origin q) s packets ∧
              (∃ second : Bool, ∃ P ⊆ packets,
                  d₀ ^ 2 / 4 ≤ affineBundleChargeSq hu (physicalTime scale origin q) s P ∧
                  ∃ x ∈ events, x ∈ active ∧ x.1 = P.image (fun j => if second then j.2.2 else j.2.1) ∧
                    AffineStrictParentAtLevel hu r s level x))) := by
  intro a b I Qℝ Cℝ G G' P P' c E y f res A κ K pay d₀ hcurrent hp hQC hP' hfilter hP'bound hsize hhit
  have hd₀ : 0 < d₀ := by dsimp only [d₀]; rw [hsourceChargeEq]; positivity
  obtain ⟨z, hterm, hder, hdec, hsq, hcross⟩ :=
    hu.exists_periodic_core_backward_crossing_from_highOutput_saturation hmean hν hscale hr hrs hs hρ hR hfrontier hcap hM hS
      hwindow O hO hlo hhi p₀ p₂ p'₀ p'₂ Q C Q' C' φ hφ base J events active budget hbudget
      hsourceChargeEq hcurrentHorizon hfloor hcoreBudget hexteriorBudget hlinearBudget hsource hresolution hregistered hhighOutput
      hcurrent hp hQC hP' hfilter hP'bound hsize hhit
  refine ⟨z, hterm, hder, hdec, hsq, hcross.imp_right ?_⟩
  rintro ⟨q, hq, hhalf, hafter, hwidth, hpaypos, hpayment, hbranch⟩
  refine ⟨q, hq, hhalf, hafter, hwidth, hpaypos, hpayment, ?_⟩
  rcases hbranch with hcore | hfilterdefect | hmixed | ⟨i, hi, v, hvterm, hvder, hvbound, hvchoice⟩ |
    ⟨j, hjext, hj, packets, hlabels, hmass⟩
  · exact Or.inl hcore
  · exact Or.inr (Or.inl hfilterdefect)
  · exact Or.inr (Or.inr (Or.inl hmixed))
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, v, hvterm, hvder, hvbound, ?_⟩)))
    rcases hvchoice with hreset | ⟨packets, hlabels, hmass⟩
    · exact Or.inl hreset
    · right
      refine ⟨packets, (fun k hk => (hlabels k hk).1), hmass, ?_⟩
      have hcharge : 0 < sourceCharge := by rw [hsourceChargeEq]; positivity
      exact hu.highOutputPackets_at_crossing_have_active_parent hscale hcharge hbudget hcurrent
        J events active hresolution hq packets hlabels hmass
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hjext, hj, packets, (fun k hk => (hlabels k hk).1), hmass, ?_⟩)))
    have hcharge : 0 < sourceCharge := by rw [hsourceChargeEq]; positivity
    exact hu.highOutputPackets_at_crossing_have_active_parent hscale hcharge hbudget hcurrent
      J events active hresolution hq packets hlabels hmass

end NavierStokes
