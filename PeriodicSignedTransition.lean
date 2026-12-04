import PeriodicMarkedSourceRegistry
import PeriodicUnmarkedRegistry

/-!
# Signed transition crossings and physical dissipation

At the first crossing of an actual transition cell, split its signed
source work using the spatial pairs whose two inputs are already marked.
An excess in the marked work costs dissipation. An excess in the
remainder gives an earlier event made entirely of unmarked labels.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

local notation "Phase" => PeriodicFramePhase
local notation "PacketPoint" => PacketTorus × WaveVector
local notation "CellLabel" => Bool × (WaveVector × WaveVector × WaveVector)

/-- Signed work restricted to marked spatial pairs pays dissipation on
    the physical interval with the same source-test norm bound. -/
theorem SolvesOn.dissipation_of_markedPacketWork {T ν r q B b : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hr : 0 ≤ r) (hrq : r ≤ q) (hq : q < T) (hB : 0 < B)
    (marked : Finset OwnershipSpatialSourceIndex) (G : ℝ → PhysicalPeriodicSource)
    (hG : ContinuousOn G (Icc r q)) (hbound : ∀ t ∈ Icc r q, ‖G t‖ ≤ B)
    (hcharge : b ≤ |ownershipMarkedPacketWork r q marked G (normalizedFourierSourceAt hu zero_lt_one 0)|) :
    ν * b / B ≤ (dissipationMeasure T ν 0 u (Ioc r q)).toReal := by
  let F := normalizedFourierSourceAt hu zero_lt_one 0
  have hF : ContinuousOn F (Icc r q) :=
    (hu.continuousOn_physicalPeriodicSource hq).mono (Icc_subset_Icc_left hr)
  have hwork := hcharge.trans (abs_ownershipMarkedPacketWork_le hrq marked G F hG hF hbound)
  have hdiv : b / B ≤ ∫ t in r..q, ‖F t‖ :=
    (div_le_iff₀ hB).mpr (hwork.trans_eq (mul_comm _ _))
  rw [dissipationMeasure_Ioc hu.velocitySmooth hν.le hr hrq hq]
  calc
    _ = ν * (b / B) := by ring
    _ ≤ ν * (∫ t in r..q, ‖F t‖) := mul_le_mul_of_nonneg_left hdiv hν.le
    _ = _ := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hrq] at ht
      have ht' : t ∈ Ico 0 T := ⟨hr.trans ht.1, ht.2.trans_lt hq⟩
      have htime : physicalTime 1 0 t = t := by simp [physicalTime]
      dsimp only [F]
      rw [normalizedFourierSourceAt, dif_pos (show physicalTime 1 0 t ∈ Ico 0 T by rwa [htime]),
        norm_normalizedFourierSource _ _ zero_lt_one 0, inv_one, one_mul, htime,
        dissipationDensity_slice (hu.velocitySmooth.differentiableOn (by simp)) ht']

set_option maxHeartbeats 2200000 in
/-- One finite packet registry handles every charged mixed test below the
    specified shell cutoff. Work in already marked pairs pays dissipation.
    Otherwise the test yields an earlier record for unmarked inputs. -/
theorem SolvesOn.exists_lowMixedRegistry_marked_payment_or_input_crossing {T ν r s minimumCharge : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hr : 0 ≤ r) (hrs : r < s) (hs : s < T) (hmin : 0 < minimumCharge) (N : ℕ) :
    ∃ B > (0 : ℝ), ∃ frontier > (0 : ℝ), ∃ J : Finset OwnershipSpatialSourceIndex,
      let labels := ownershipRegistryInputLabels J
      ∃ records : Finset (Finset OwnershipInputPacketIndex × ℝ), records.card ≤ 2 ^ labels.card ∧
        (∀ x ∈ records, x.1 ⊆ labels ∧ x.2 ∈ Ioc r s ∧ hu.ownershipInputClusterPower x.1 x.2 = frontier ∧
          ∀ t ∈ Ico r x.2, hu.ownershipInputClusterPower x.1 t < frontier) ∧
        ∀ (K : Finset ℤ) (S : Finset ℕ), (∀ k ∈ S, k < N) →
        ∀ (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E),
        (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) → (∀ k ∈ S, periodicDyadicBandModes (k : ℤ) ⊆ E) →
        ∀ (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
        (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
        ∀ (second : Bool) (w : ℕ → ℕ → ℕ → (PacketPoint × PacketPoint × PacketPoint) → ℂ),
        (∀ k l m, Measurable (w k l m)) → (∀ k l m z, ‖w k l m z‖ ≤ 1) →
        ∀ (marked : Finset OwnershipInputPacketIndex) {q b : ℝ}, q ∈ Ioc r s → minimumCharge ≤ b →
        let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
        let f (t : ℝ) := periodicSolenoidalSectionSignal E hE₀ (c t)
        let v (t : ℝ) := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ (c t)
        b ≤ |∫ t in r..q, (periodicDyadicConvectionAnalysisSum S (periodicMixedConvectionSignals (f t) (v t) second) w).re| →
        ν * (b / 2) / B ≤ (dissipationMeasure T ν 0 u (Ioc r q)).toReal ∨
          ∃ P ⊆ labels, P.Nonempty ∧
            (∀ j ∈ P, j ∉ marked ∧ (ownershipInputPacketModes j ∩ retainedRegistryInputModes N E).Nonempty) ∧
            (frontier ≤ hu.ownershipInputClusterPower P r ∨ ∃ t ∈ Ioo r q, (P, t) ∈ records) := by
  obtain ⟨B, hB, hTest⟩ := hu.exists_uniform_lowMixedRegistrySourceTest_bound hν.le N
  let U := annularCutoffModes (4 * periodicDyadicScale (N : ℤ))
  have hhalf : 0 < minimumCharge / 2 := half_pos hmin
  obtain ⟨J, hpacket⟩ := hu.exists_finiteSupportedSource_spatial_packet_registry_of_unmarked_charge hs hhalf hB U
  obtain ⟨frontier, hfrontier, records, hcard, hrec, hinput⟩ :=
    hu.exists_unmarked_registry_input_crossing_records hr hrs hs hhalf hB J
  refine ⟨B, hB, frontier, hfrontier, J, records, hcard, hrec, ?_⟩
  intro K S hN E hE₀ hK hS a ha ha₁ haK second w hw hw₁ marked q b hq hb c f v hcharge
  let G (t : ℝ) := periodicLowMixedRegistrySourceTest S N E hE₀ a ha ha₁ second w (c t)
  let F := normalizedFourierSourceAt hu zero_lt_one 0
  let Pmarked := ownershipMarkedInputPairs J marked
  let spent := ownershipMarkedPacketWork r q Pmarked G F
  let D := retainedRegistryInputModes N E
  have hqT : q < T := hq.2.trans_lt hs
  have hc (n : WaveVector) : ContinuousOn (fun t => c t n) (Icc 0 s) := hu.continuousOn_velocityFourierCoeff hs n
  have hG : ContinuousOn G (Icc 0 s) :=
    continuousOn_periodicLowMixedRegistrySourceTest S N E hE₀ a ha ha₁ second w hw hw₁ c hc
  have hGnorm (t : ℝ) (ht : t ∈ Icc r q) : ‖G t‖ ≤ B :=
    hTest t ⟨hr.trans ht.1, ht.2.trans_lt hqT⟩ K S E hE₀ hK hN a ha ha₁ haK second w hw₁
  by_cases hspent : b / 2 ≤ |spent|
  · exact Or.inl (hu.dissipation_of_markedPacketWork hν hr hq.1.le hqT hB Pmarked G
      (hG.mono fun _ ht => ⟨hr.trans ht.1, ht.2.trans hq.2⟩) hGnorm hspent)
  · have hwork : (∫ t in r..q, (⟪G t, F t⟫_ℂ).re) =
        ∫ t in r..q, (periodicDyadicConvectionAnalysisSum S (periodicMixedConvectionSignals (f t) (v t) second) w).re := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hq.1.le] at ht
      exact congrArg Complex.re (hu.lowMixedRegistrySourceTest_pairing
        ⟨hr.trans ht.1, ht.2.trans_lt hqT⟩ K S N hN E hE₀ hK hS a ha ha₁ haK second w hw hw₁)
    rw [← hwork] at hcharge
    have hd : minimumCharge / 2 ≤ b / 2 := div_le_div_of_nonneg_right hb (by norm_num)
    have hrest : b / 2 ≤ |(∫ t in r..q, (⟪G t, F t⟫_ℂ).re) - spent| := by
      linarith only [hcharge, abs_sub_abs_le_abs_sub (∫ t in r..q, (⟪G t, F t⟫_ℂ).re) spent, lt_of_not_ge hspent]
    obtain ⟨Q, hQ, hmass⟩ := hpacket D (retainedRegistryInputModes_subset_cutoff N E hE₀) Pmarked G hG hr hq hd
      (fun t ht => hGnorm t ⟨ht.1.le, ht.2⟩)
      (fun t _ z hz => finitePeriodicSourceTest_one_repr_eq_zero_of_notMem _ _ z hz) hrest
    exact Or.inr (hinput D marked hq hd Q hQ hmass)

set_option maxHeartbeats 2200000 in
/-- The finite input records for actual signed transition cells can be
    fixed before the masks. At the first crossing, either the already
    marked pairs pay or an earlier entirely unmarked cluster is found. -/
theorem SolvesOn.exists_signedTransition_crossing_registry {T ν r s minimumCharge : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hr : 0 ≤ r) (hrs : r < s) (hs : s < T) (hmin : 0 < minimumCharge) (N : ℕ) :
    ∃ B > (0 : ℝ), ∃ frontier > (0 : ℝ), ∃ J : Finset OwnershipSpatialSourceIndex,
      let labels := ownershipRegistryInputLabels J
      ∃ records : Finset (Finset OwnershipInputPacketIndex × ℝ), records.card ≤ 2 ^ labels.card ∧
        (∀ x ∈ records, x.1 ⊆ labels ∧ x.2 ∈ Ioc r s ∧ hu.ownershipInputClusterPower x.1 x.2 = frontier ∧
          ∀ t ∈ Ico r x.2, hu.ownershipInputClusterPower x.1 t < frontier) ∧
        ∀ (K : Finset ℤ) (S : Finset ℕ), (∀ k ∈ S, k < N) →
        ∀ (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E),
        (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) → (∀ k ∈ S, periodicDyadicBandModes (k : ℤ) ⊆ E) →
        ∀ (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
        (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) → ∀ L : ℝ,
        ∀ (core exterior : Set Phase) (hcore : MeasurableSet core) (hexterior : MeasurableSet exterior),
        let cells := periodicTransitionLabels L N
        let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
        let f (t : ℝ) := periodicSolenoidalSectionSignal E hE₀ (c t)
        let v (t : ℝ) := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ (c t)
        let run := periodicTransitionCellRun r L S f v core exterior hcore hexterior
        ∀ (τ : CellLabel → ℝ), (∀ i ∈ cells, minimumCharge ≤ τ i) →
        ∀ (marked : Finset OwnershipInputPacketIndex) {stop : ℝ}, stop ∈ Ioc r s →
        (∃ i ∈ cells, τ i < |run i stop|) →
        ∃ i ∈ cells, ∃ q ∈ Ioo r stop, |run i q| = τ i ∧ (∀ j ∈ cells, ∀ t ∈ Ico r q, |run j t| < τ j) ∧
          (ν * (τ i / 2) / B ≤ (dissipationMeasure T ν 0 u (Ioc r q)).toReal ∨
            ∃ P ⊆ labels, P.Nonempty ∧
              (∀ j ∈ P, j ∉ marked ∧ (ownershipInputPacketModes j ∩ retainedRegistryInputModes N E).Nonempty) ∧
              (frontier ≤ hu.ownershipInputClusterPower P r ∨ ∃ t ∈ Ioo r q, (P, t) ∈ records)) := by
  obtain ⟨B, hB, frontier, hfrontier, J, records, hcard, hrec, hwork⟩ :=
    hu.exists_lowMixedRegistry_marked_payment_or_input_crossing hν hr hrs hs hmin N
  refine ⟨B, hB, frontier, hfrontier, J, records, hcard, hrec, ?_⟩
  intro K S hN E hE₀ hK hS a ha ha₁ haK L core exterior hcore hexterior cells c f v run τ hτ marked stop hstop hbad
  have hc (n : WaveVector) : ContinuousOn (fun t => c t n) (Icc 0 s) := hu.continuousOn_velocityFourierCoeff hs n
  have hsub : Icc r stop ⊆ Icc 0 s := fun t ht => ⟨hr.trans ht.1, ht.2.trans hstop.2⟩
  have hf := continuousOn_periodicSolenoidalSectionSignal E hE₀ c (fun n => (hc n).mono hsub)
  have hv := continuousOn_periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ c (fun n => (hc n).mono hsub)
  obtain ⟨i, hi, q, hq, hhit, hfirst⟩ := exists_first_registry_crossing_of_strict_terminal hstop.1.le cells run τ
    (fun i hi => hmin.trans_le (hτ i hi))
    (fun i _ => continuousOn_periodicTransitionCellRun hstop.1.le S f v hf hv core exterior hcore hexterior i)
    (fun _ _ => intervalIntegral.integral_same) hbad
  refine ⟨i, hi, q, hq, hhit, hfirst, ?_⟩
  let cell := periodicTransitionCell L core exterior hcore hexterior i
  let w (k l m : ℕ) := (cell k l m).indicator (fun _ => (1 : ℂ))
  have hw k l m : Measurable (w k l m) := measurable_const.indicator
    (measurableSet_periodicTransitionCell L core exterior hcore hexterior i k l m)
  have hw₁ k l m z : ‖w k l m z‖ ≤ 1 := by
    classical
    dsimp only [w]
    rw [Set.indicator_apply]
    split <;> simp
  have hq' : q ∈ Ioc r s := ⟨hq.1, hq.2.le.trans hstop.2⟩
  exact hwork K S hN E hE₀ hK hS a ha ha₁ haK i.1 w hw hw₁ marked hq' (hτ i hi) hhit.ge

end NavierStokes
