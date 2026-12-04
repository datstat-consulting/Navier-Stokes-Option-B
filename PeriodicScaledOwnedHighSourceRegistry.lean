import PeriodicScaledHighFirstActivity
import PeriodicAffineOwnedHighSourceRegistry
import PeriodicAffineStrictParentCutoff

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Classical Topology

namespace NavierStokes

set_option maxRecDepth 4096 in
set_option maxHeartbeats 9000000 in
/-- The exact short physical source hit has a preassigned strict parent
    at a gradient-power level proportional to the chart scale. The
    registered witness uses the same charged interval as the source test. -/
theorem SolvesOn.exists_scaled_ownedAffineHighSource_strictParentRegistry
    {T ν reset charge bound duration ratio : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hreset : reset ∈ Ico 0 T)
    (hcharge : 0 < charge) (hbound : 0 < bound) (hduration : 0 < duration) (hratio : 0 ≤ ratio) :
    let d := charge / (4 * bound)
    ∃ frontier > (0 : ℝ), ∃ Λ ≥ (1 : ℝ), ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) →
    ∀ rootScale > (0 : ℝ), rootScale ≤ ratio * (scale : ℝ) → ∀ horizon < T,
    ∃ J : Finset OwnershipSpatialSourceIndex, ∃ events : Finset FloorTaylorEvent,
      HighFirstInputPhysicalL2SourceCoverage hu horizon charge bound J ∧
      (∀ x ∈ events, reset < x.2 ∧ ∀ n ∈ ownershipInputClusterModes x.1,
        RecurrentBlockBandExit.heatInputFloor rootScale ≤ frequencyMagnitude n) ∧
    ∀ {origin a q b t current lower : ℝ},
      let clock := physicalTime scale origin
      clock a = reset → a ≤ q → t ∈ Ioo (clock q) (clock b) → b - q ≤ duration →
      clock b ≤ current → clock b ≤ horizon →
      4 * RecurrentBlockBandExit.heatInputFloor rootScale ≤ lower →
      ∀ (g : ℝ → PhysicalPeriodicSource) (k : ℝ), 1 ≤ k →
      let G (x : ℝ) := k • ((((scale : ℝ) : ℂ) ^ 2) • g (normalizedTime scale origin x))
      ∀ hG : MemLp G 2 (ownershipTimeMeasure (clock q) t), ‖hG.toLp G‖ = bound →
      (∀ x ∈ Ioc (clock q) t, ∀ m : PeriodicSourceIndex, frequencyMagnitude m.1.1 < lower →
        physicalPeriodicSourceBasis.repr (G x) m = 0) →
      |∫ x in clock q..t, (⟪G x, normalizedFourierSourceAt hu zero_lt_one 0 x⟫_ℂ).re| = k * charge →
      ∃ x ∈ events, AffineStrictParentAtLevel hu reset t ((scale : ℝ) * frontier) x ∧
        RegisteredWindowParentWitness (reset := reset) (rootScale := rootScale)
          (d := d) (level := (scale : ℝ) * frontier) hu J events current x := by
  classical
  intro d
  have hd : 0 < d := div_pos hcharge (by positivity)
  obtain ⟨frontier, hfrontier, hforce⟩ := hu.exists_scaled_activity_of_short_highFirst_bundle
    hν hd hduration hratio
  let resetPower := cellIntegral 0 (gradientSquared (fun x => u (x, reset)))
  let Λ := max 1 ((resetPower + 1) / frontier)
  have hΛ : 1 ≤ Λ := le_max_left _ _
  refine ⟨frontier, hfrontier, Λ, hΛ, ?_⟩
  intro scale hscale rootScale hroot hratioScale horizon hhorizon
  have hscale₀ : 0 < (scale : ℝ) := zero_lt_one.trans_le (hΛ.trans hscale)
  let level := (scale : ℝ) * frontier
  have hlevel : 0 < level := mul_pos hscale₀ hfrontier
  have hresetLevel : resetPower < level := by
    have hΛ' : (resetPower + 1) / frontier ≤ (scale : ℝ) := (le_max_right _ _).trans hscale
    exact (lt_add_one resetPower).trans_le ((div_le_iff₀ hfrontier).mp hΛ')
  obtain ⟨J, _, _, hsource⟩ := hu.exists_highFirstInputPhysicalSourceCoverage hhorizon hcharge hbound
  let U := ownershipRegistryInputLabels J
  obtain ⟨records, _, hrecords, hfind⟩ := hu.exists_finite_input_cluster_crossing_registry
    (frontier := level) hreset.1 hhorizon U
  let floor := RecurrentBlockBandExit.heatInputFloor rootScale
  have hfloor : 0 < floor := by dsimp only [floor, RecurrentBlockBandExit.heatInputFloor]; positivity
  let events := records.filter (fun x => ∀ n ∈ ownershipInputClusterModes x.1, floor ≤ frequencyMagnitude n)
  have hevents (x : FloorTaylorEvent) (hx : x ∈ events) : reset < x.2 ∧
      ∀ n ∈ ownershipInputClusterModes x.1, floor ≤ frequencyMagnitude n :=
    ⟨(hrecords x (Finset.mem_filter.mp hx).1).2.1.1, (Finset.mem_filter.mp hx).2⟩
  refine ⟨J, events, hsource, hevents, ?_⟩
  intro origin a q b t current lower clock hstart ha ht hlength hcurrent hfinish hgap g k hk G hG hnorm hsupport hHit
  have hqReset : reset ≤ clock q := hstart ▸ physicalTime_monotone _ _ ha
  have hq₀ : 0 ≤ clock q := hreset.1.trans hqReset
  have htHorizon := ht.2.le.trans hfinish
  have htCurrent := ht.2.le.trans hcurrent
  have htT := htHorizon.trans_lt hhorizon
  have hClockLength : clock b - clock q = (scale : ℝ)⁻¹ ^ 2 * (b - q) := by
    dsimp only [clock, physicalTime]
    ring
  have hwindow : (scale : ℝ) ^ 2 * (t - clock q) ≤ duration := by
    calc
      _ ≤ (scale : ℝ) ^ 2 * (clock b - clock q) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2.le _) (sq_nonneg _)
      _ = b - q := by
        rw [hClockLength]
        field_simp [scale.ne_zero]
      _ ≤ duration := hlength
  have hwork : charge ≤ |∫ x in Ioc (clock q) t,
      (⟪G x, normalizedFourierSourceAt hu zero_lt_one 0 x⟫_ℂ).re| := by
    rw [← intervalIntegral.integral_of_le ht.1.le, hHit]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hk hcharge.le
  obtain ⟨packets, hlabels, hmass⟩ := hsource hq₀ ht.1 htHorizon hfloor hgap G hG hnorm.le hsupport hwork
  obtain ⟨second, P, hPsub, hPmass, hPfloor, w, hw, hwlevel⟩ :=
    hforce hscale₀ hroot hratioScale hq₀ ht.1 htT hwindow packets (fun j hj => (hlabels j hj).2) hmass
  let H := P.image (fun j => if second then j.2.2 else j.2.1)
  have hHU : H ⊆ U := by
    intro j hj
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hj
    have hzJ := (hlabels z (hPsub hz)).1
    cases second
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hzJ)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hzJ)
  have hHfloor (n : WaveVector) (hn : n ∈ ownershipInputClusterModes H) : floor ≤ frequencyMagnitude n := by
    obtain ⟨j, hj, hn⟩ := Finset.mem_biUnion.mp hn
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hj
    exact hPfloor z hz n hn
  have hHreset : hu.ownershipInputClusterPower H reset < level :=
    (hu.ownershipInputClusterPower_le_gradientSquared hreset H 0).trans_lt hresetLevel
  have hwHorizon : w ∈ Ioc reset horizon := ⟨hqReset.trans_lt hw.1, hw.2.le.trans htHorizon⟩
  obtain ⟨v, hv, hrecord⟩ := hfind H hHU w hwHorizon hHreset hwlevel
  have hvT : v < T := hv.2.trans_lt (hw.2.trans htT)
  obtain ⟨_, _, hvalue, hfirst⟩ := hrecords (H, v) hrecord
  have hne : H.Nonempty := by
    by_contra h
    change level ≤ hu.ownershipInputClusterPower H w at hwlevel
    rw [Finset.not_nonempty_iff_eq_empty.mp h, SolvesOn.ownershipInputClusterPower, Finset.sum_empty] at hwlevel
    exact hlevel.not_ge hwlevel
  let cutoff := max 1 (∑ n ∈ ownershipInputClusterModes H, frequencyMagnitude n)
  have hcutoff : 1 ≤ cutoff := le_max_left _ _
  have hband (n : WaveVector) (hn : n ∈ ownershipInputClusterModes H) : frequencyMagnitude n ≤ 4 * cutoff := by
    have hn' := Finset.single_le_sum (fun j _ => frequencyMagnitude_nonneg j) hn
    have hcut : (∑ j ∈ ownershipInputClusterModes H, frequencyMagnitude j) ≤ cutoff := le_max_right _ _
    linarith only [hn', hcut, hcutoff]
  obtain ⟨test, htestSupp, htestSol, hunit, htest, htestFirst⟩ :=
    hu.exists_velocity_test_at_input_cluster_first_crossing hreset.1 hv.1.le hvT hlevel
      (mul_pos (by norm_num : (0 : ℝ) < 4) (zero_lt_one.trans_le hcutoff)) H hband hvalue hfirst
  have hParent : HeatInputVelocityParent u reset v cutoff level H := by
    refine ⟨hband, ?_, test, htestSupp, htestSol, hunit, htest, htestFirst⟩
    exact hvalue.ge.trans (hu.ownershipInputClusterPower_le_bandGradient ⟨hreset.1.trans hv.1.le, hvT⟩ H)
  have hx : (H, v) ∈ events := Finset.mem_filter.mpr ⟨hrecord, hHfloor⟩
  have hstrict : AffineStrictParentAtLevel hu reset t level (H, v) :=
    ⟨hne, ⟨hv.1, hv.2.trans_lt hw.2⟩, hlevel, hvalue, hfirst, cutoff, hcutoff, hParent⟩
  refine ⟨(H, v), hx, hstrict, ?_⟩
  exact ⟨⟨hv.1.le, (hv.2.trans_lt hw.2).trans_le htCurrent⟩, clock q, t, hqReset, ht.1, htCurrent,
    packets, fun j hj => (hlabels j hj).1, fun j hj => Or.inl (hlabels j hj).2, hmass,
    second, P, hPsub, hPmass, hx, rfl, hstrict⟩

#print axioms SolvesOn.exists_scaled_ownedAffineHighSource_strictParentRegistry

/-- A scaled strict record and a comparable upper frequency cutoff
    give a fixed parabolically normalized terminal Fourier coefficient. -/
theorem AffineStrictParentAtLevel.exists_normalized_terminal_at_scaled_level
    {T ν reset hit scale frontier ratio : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} {x : FloorTaylorEvent}
    (h : AffineStrictParentAtLevel hu reset hit (scale * frontier) x)
    (hreset : 0 ≤ reset) (hhit : hit < T) (hscale : 0 < scale) (hratio : 0 < ratio)
    (hband : ∀ n ∈ ownershipInputClusterModes x.1, frequencyMagnitude n ≤ 4 * (ratio * scale)) :
    let D := ownershipInputClusterModes x.1
    let c (t : ℝ) := velocityFourierCoeff (fun y => u (y, t))
    ∃ v : WaveVector → ComplexVelocity, (∀ n ∉ D, v n = 0) ∧ (∀ n, waveDot n (v n) = 0) ∧
      (∑ n ∈ D, ∑ i : Fin 3, ‖v n i‖ ^ 2) = 1 ∧
      (∀ t ∈ Ico reset x.2, ‖periodicBandPairing D v (c t)‖ < (periodicBandPairing D v (c x.2)).re) ∧
      Real.sqrt frontier / (4 * ratio) ≤ Real.sqrt scale * (periodicBandPairing D v (c x.2)).re := by
  intro D c
  obtain ⟨_, _, v, hv, hsol, hunit, hterm, hfirst⟩ :=
    h.heatInputVelocityParent_of_cutoff hreset hhit (mul_pos hratio hscale) hband
  refine ⟨v, hv, hsol, hunit, hfirst, ?_⟩
  calc
    _ = Real.sqrt scale * (Real.sqrt (scale * frontier) / (4 * (ratio * scale))) := by
      rw [Real.sqrt_mul hscale.le, ← mul_div_assoc, ← mul_assoc, ← sq, Real.sq_sqrt hscale.le]
      field_simp [hscale.ne', hratio.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hterm (Real.sqrt_nonneg _)

#print axioms AffineStrictParentAtLevel.exists_normalized_terminal_at_scaled_level

end NavierStokes
