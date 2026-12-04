import PeriodicHighFirstInputSourceRegistry
import PeriodicRegisteredDynamicSaturation

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

set_option maxRecDepth 4096 in
set_option maxHeartbeats 9000000 in
/-- A high-convection source first hit determines a strictly earlier
    event from a registry chosen before the chart and test. The charged
    ownership prefix is the one in the dynamic saturation witness. -/
theorem SolvesOn.exists_ownedAffineHighSource_strictParentRegistry
    {T ν reset charge bound : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hreset : reset ∈ Ico 0 T)
    (hcharge : 0 < charge) (hbound : 0 < bound) :
    let d := charge / (4 * bound)
    ∃ level > (0 : ℝ), ∃ Λ ≥ (1 : ℝ), ∀ rootScale ≥ Λ, ∀ horizon < T,
    ∃ J : Finset OwnershipSpatialSourceIndex, ∃ events : Finset FloorTaylorEvent,
      HighFirstInputPhysicalL2SourceCoverage hu horizon charge bound J ∧
      (∀ x ∈ events, reset < x.2 ∧ ∀ n ∈ ownershipInputClusterModes x.1,
        RecurrentBlockBandExit.heatInputFloor rootScale ≤ frequencyMagnitude n) ∧
    ∀ (scale : ℝˣ) {origin a q b t current lower : ℝ},
      let clock := physicalTime scale origin
      clock a = reset → a ≤ q → t ∈ Ioo (clock q) (clock b) →
      clock b ≤ current → clock b ≤ horizon →
      4 * RecurrentBlockBandExit.heatInputFloor rootScale ≤ lower →
      ∀ (g : ℝ → PhysicalPeriodicSource) (k : ℝ), 1 ≤ k →
      let G (x : ℝ) := k • ((((scale : ℝ) : ℂ) ^ 2) • g (normalizedTime scale origin x))
      ∀ hG : MemLp G 2 (ownershipTimeMeasure (clock q) t), ‖hG.toLp G‖ = bound →
      (∀ x ∈ Ioc (clock q) t, ∀ m : PeriodicSourceIndex, frequencyMagnitude m.1.1 < lower →
        physicalPeriodicSourceBasis.repr (G x) m = 0) →
      |∫ x in clock q..t, (⟪G x, normalizedFourierSourceAt hu zero_lt_one 0 x⟫_ℂ).re| = k * charge →
      ∃ x ∈ events, AffineStrictParentAtLevel hu reset t level x ∧
        RegisteredWindowParentWitness (reset := reset) (rootScale := rootScale)
          (d := d / Real.sqrt 2) (level := level) hu J events current x := by
  intro d
  have hd : 0 < d := div_pos hcharge (by positivity)
  have hsmall : 0 < d / Real.sqrt 2 := div_pos hd (by positivity)
  obtain ⟨level, hlevel, Λ, hΛ, hparents⟩ := hu.exists_uniform_strict_registered_packet_parents hν hreset hsmall
  refine ⟨level, hlevel, Λ, hΛ, ?_⟩
  intro rootScale hroot horizon hhorizon
  obtain ⟨J, _, _, hsource⟩ := hu.exists_highFirstInputPhysicalSourceCoverage hhorizon hcharge hbound
  obtain ⟨events, hevents, hparent⟩ := hparents rootScale hroot horizon hhorizon J
  refine ⟨J, events, hsource, hevents, ?_⟩
  intro scale origin a q b t current lower clock hstart ha ht hcurrent hfinish hgap g k hk G hG hnorm hsupport hHit
  have hfloor : 0 < RecurrentBlockBandExit.heatInputFloor rootScale := by
    have hroot₀ : 0 < rootScale := zero_lt_one.trans_le (hΛ.trans hroot)
    unfold RecurrentBlockBandExit.heatInputFloor
    positivity
  have hqReset : reset ≤ clock q := hstart ▸ physicalTime_monotone _ _ ha
  have htHorizon := ht.2.le.trans hfinish
  have htCurrent := ht.2.le.trans hcurrent
  have hwork : charge ≤ |∫ x in Ioc (clock q) t,
      (⟪G x, normalizedFourierSourceAt hu zero_lt_one 0 x⟫_ℂ).re| := by
    rw [← intervalIntegral.integral_of_le ht.1.le, hHit]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hk hcharge.le
  obtain ⟨packets, hlabels, hmass⟩ := hsource (hreset.1.trans hqReset) ht.1 htHorizon hfloor hgap G hG
    hnorm.le hsupport hwork
  have hmass' : (d / Real.sqrt 2) ^ 2 ≤ affineBundleChargeSq hu (clock q) t packets := by
    apply le_trans _ hmass
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    nlinarith only [sq_nonneg d]
  have hlabels' (j : OwnershipInteractionPacketIndex) (hj : j ∈ packets) := (hlabels j hj).1
  have hinputs (j : OwnershipInteractionPacketIndex) (hj : j ∈ packets) :
      ownershipInputPacketAboveFloor (RecurrentBlockBandExit.heatInputFloor rootScale) j.2.1 ∨
      ownershipInputPacketAboveFloor (RecurrentBlockBandExit.heatInputFloor rootScale) j.2.2 :=
    Or.inl (hlabels j hj).2
  obtain ⟨second, P, hsub, _, hPmass, x, hx, hcluster, hstrict⟩ :=
    hparent (clock q) t hqReset ht.1 htHorizon packets hlabels' hinputs hmass'
  refine ⟨x, hx, hstrict, ?_⟩
  exact ⟨⟨hstrict.2.1.1.le, hstrict.2.1.2.trans_le htCurrent⟩,
    clock q, t, hqReset, ht.1, htCurrent, packets, hlabels', hinputs, hmass',
    second, P, hsub, hPmass, hx, hcluster, hstrict⟩

#print axioms SolvesOn.exists_ownedAffineHighSource_strictParentRegistry

end NavierStokes
