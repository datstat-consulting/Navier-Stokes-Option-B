import PeriodicCoreSevenChannelCrossing
import PeriodicCoreExteriorCrossingConversion

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

set_option maxHeartbeats 12000000 in
/-- The saturated core crossing converts both exterior charges to finite
    source packets, as well as retaining the previously converted channels. -/
theorem SolvesOn.exists_periodic_core_backward_crossing_with_all_packet_conversions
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
    let d := ((frontier / 32) / 4) / (2 * ((2 * K) * Real.sqrt S))
    CoreSupportedSourceCoverage (reset := r) (scale := scale) (ρ := ρ) (charge := (frontier / 32) / 4)
      (K := 2 * K) (S := S) (level := level) hu O J events active current → s ≤ current →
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
              ((frontier / 32) / 2 ≤ |⟪E (fun k => c q k), v q⟫_ℝ| ∨
                ∃ packets : Finset OwnershipInteractionPacketIndex,
                  ((frontier / 32) / 2) ^ 2 / 2 ≤
                    (Real.sqrt (360 * R) * κ⁻¹ * (M + 2 * (ν * R ^ 2)) * Real.sqrt S) ^ 2 *
                      affineBundleChargeSq hu (physicalTime scale origin q) s packets)) ∨
          ∃ j : Fin 8, (j = 6 ∨ j = 7) ∧
            frontier / 32 ≤ |∫ t in q..b, ⟪res j t, z t⟫_ℝ| ∧
            ∃ packets : Finset OwnershipInteractionPacketIndex,
              (frontier / 32) ^ 2 / 2 ≤ (360 * R * S) *
                affineBundleChargeSq hu (physicalTime scale origin q) s packets)) := by
  intro a b I Qℝ Cℝ G G' P P' c E y f res A κ K pay d hcoverage hcurrent hp hQC hP' hfilter hP'bound hsize hhit
  obtain ⟨z, hterm, hder, hdec, hsq, hcross⟩ :=
    hu.exists_periodic_core_backward_crossing_with_linear_conversion hmean hν hscale hr hrs hs hρ hR hfrontier hcap hM hS
      hwindow O hO hlo hhi p₀ p₂ p'₀ p'₂ Q C Q' C' φ hφ base J events active
      hcoverage hcurrent hp hQC hP' hfilter hP'bound hsize hhit
  refine ⟨z, hterm, hder, hdec, hsq, hcross.imp_right ?_⟩
  rintro ⟨q, hq, hhalf, hafter, hwidth, hpaypos, hpayment, hbranch⟩
  refine ⟨q, hq, hhalf, hafter, hwidth, hpaypos, hpayment, ?_⟩
  rcases hbranch with hcore | hfilterdefect | hmixed | hlinear | ⟨j, hjtwo, hmix, hlin, hj⟩
  · exact Or.inl hcore
  · exact Or.inr (Or.inl hfilterdefect)
  · exact Or.inr (Or.inr (Or.inl hmixed))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hlinear)))
  · right
    right
    right
    right
    have hjext : j = 6 ∨ j = 7 := by
      fin_cases j
      · exact (hlin 0 (by decide)).elim
      · exact (hlin 1 (by decide)).elim
      · exact (hjtwo (by decide)).elim
      · exact (hmix 0 (by decide)).elim
      · exact (hmix 1 (by decide)).elim
      · exact (hmix 2 (by decide)).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hP : ContinuousOn P I := by
      intro t ht
      exact (hasDerivWithinAt_periodicCoreModeFilter O (hasDerivWithinAt_periodicCoreSignalFilter O
        (fun k hk => (hp t ht k hk).1) (fun k hk => (hp t ht k hk).2)
        (hQC t ht).1 (hQC t ht).2)).continuousWithinAt
    have hz : ContinuousOn z I := fun t ht => (hder t ht).continuousWithinAt
    have hbound (t : ℝ) (ht : t ∈ I) : ‖periodicCoreEnergyMap O (P t)‖ ≤ 1 := by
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
    obtain ⟨packets, hp⟩ := hu.periodicCoreExteriorResidual_at_crossing_packets (origin := origin)
      hν hmean hscale hr hs (show 0 < frontier / 32 by positivity) hR.le hS.le O hO hhi P P' z j
      hq hjext hP hz hbound hbudget hj
    exact ⟨j, hjext, hj, packets, hp⟩

end NavierStokes
