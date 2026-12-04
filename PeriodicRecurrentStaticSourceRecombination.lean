import PeriodicFlexibleReceiverFloorDecay

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

local notation "Coefficients" => WaveVector → ComplexVelocity

private noncomputable def PeriodicRetainedTransitionTest.inputPairSourceTest
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L : ℝ} (test : PeriodicRetainedTransitionTest K N E L)
    (J : Finset PeriodicSourceIndex) (c : Coefficients) : PhysicalPeriodicSource :=
  let D := retainedRegistryInputModes N E
  let d (n : WaveVector) := if n ∈ D then c n else 0
  let v := periodicLerayLocalizedSectionSignal E test.zeroNotMem test.mask test.maskMeasurable test.maskBound d
  finitePeriodicSourceTest 1 J (periodicMixedSourceKernel test.shells E test.zeroNotMem test.mask
    test.maskMeasurable test.maskBound v test.second test.selector)

private theorem PeriodicRetainedTransitionTest.continuousOn_inputPairSourceTest
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L : ℝ} {I : Set ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) (J : Finset PeriodicSourceIndex)
    (c : ℝ → Coefficients) (hc : ∀ n, ContinuousOn (fun t => c t n) I) :
    ContinuousOn (fun t => test.inputPairSourceTest J (c t)) I := by
  classical
  let D := retainedRegistryInputModes N E
  let d (t : ℝ) (n : WaveVector) := if n ∈ D then c t n else 0
  have hd (n : WaveVector) : ContinuousOn (fun t => d t n) I := by
    by_cases hn : n ∈ D
    · simpa only [d, if_pos hn] using hc n
    · simpa only [d, if_neg hn] using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ComplexVelocity)) I)
  apply continuousOn_finitePeriodicSourceTest_one
  intro z _
  unfold periodicMixedSourceKernel
  apply continuousOn_periodicDyadicConvectionAnalysisSum
  · intro i j
    fin_cases i
    · exact continuousOn_const
    · exact continuousOn_const
    · exact continuousOn_periodicLerayLocalizedSectionSignal E test.zeroNotMem test.mask
        test.maskMeasurable test.maskBound d hd j
  · exact test.selectorMeasurable
  · exact test.selectorBound

/-- Restrict both original inputs to the high modes while keeping the
    output of the actual static mask on all its retained modes. -/
noncomputable def PeriodicRetainedTransitionTest.highInputSourceWithRetainedOutput
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) (M : ℝ) (c : Coefficients) : PhysicalPeriodicSource :=
  test.inputPairSourceTest (sourceInputPairs ((retainedRegistryInputModes N E).filter
    fun n => M < frequencyMagnitude n)) c

private theorem PeriodicRetainedTransitionTest.static_registry_source_split
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) (M : ℝ) (c : Coefficients) :
    periodicLowMixedRegistrySourceTest test.shells N E test.zeroNotMem test.mask test.maskMeasurable
      test.maskBound test.second test.selector c =
      test.highInputSourceWithRetainedOutput M c +
        periodicFloorMixedRegistrySourceTest M test.shells N E test.zeroNotMem test.mask test.maskMeasurable
          test.maskBound test.second test.selector c := by
  classical
  let D := retainedRegistryInputModes N E
  let J := sourceInputPairs D
  let low (z : PeriodicSourceIndex) := frequencyMagnitude z.1.1 ≤ M ∨ frequencyMagnitude z.2.1 ≤ M
  have hJ : J.filter (fun z => ¬ low z) = sourceInputPairs (D.filter fun n => M < frequencyMagnitude n) := by
    ext z
    simp only [J, Finset.mem_filter, mem_sourceInputPairs, low, not_or, not_le]
    tauto
  change test.inputPairSourceTest J c =
    test.inputPairSourceTest (sourceInputPairs (D.filter fun n => M < frequencyMagnitude n)) c +
      test.inputPairSourceTest (J.filter low) c
  rw [← hJ]
  simp only [PeriodicRetainedTransitionTest.inputPairSourceTest, finitePeriodicSourceTest_one_eq_sum]
  rw [add_comm]
  exact (Finset.sum_filter_add_sum_filter_not J low _).symm

set_option maxHeartbeats 2300000 in
/-- The signed physical registry splits at an arbitrary input cutoff
    if its output remains the retained output of the original mask. -/
theorem PeriodicRetainedTransitionTest.runningWork_eq_static_source_pairings
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν r q M : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (test : PeriodicRetainedTransitionTest K N E L)
    (hu : SolvesOn (before T) ν u₀ u p) (hr : 0 ≤ r) (hrq : r ≤ q) (hq : q < T) :
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    let F := normalizedFourierSourceAt hu zero_lt_one 0
    let G (t : ℝ) := periodicFloorMixedRegistrySourceTest M test.shells N E test.zeroNotMem test.mask
      test.maskMeasurable test.maskBound test.second test.selector (c t)
    test.runningWork u r q =
      (∫ t in r..q, (⟪test.highInputSourceWithRetainedOutput M (c t), F t⟫_ℂ).re) +
        ∫ t in r..q, (⟪G t, F t⟫_ℂ).re := by
  classical
  intro c F G
  have hc (n : WaveVector) : ContinuousOn (fun t => c t n) (Icc r q) :=
    (hu.continuousOn_velocityFourierCoeff hq n).mono (Icc_subset_Icc_left hr)
  have hF := (hu.continuousOn_physicalPeriodicSource hq).mono (Icc_subset_Icc_left hr)
  have hhigh : ContinuousOn (fun t => test.highInputSourceWithRetainedOutput M (c t)) (Icc r q) :=
    test.continuousOn_inputPairSourceTest _ c hc
  have hlow : ContinuousOn G (Icc r q) := test.continuousOn_inputPairSourceTest _ c hc
  have hih : IntervalIntegrable (fun t => (⟪test.highInputSourceWithRetainedOutput M (c t), F t⟫_ℂ).re) volume r q :=
    (Complex.continuous_re.comp_continuousOn (hhigh.inner hF)).intervalIntegrable_of_Icc hrq
  have hil : IntervalIntegrable (fun t => (⟪G t, F t⟫_ℂ).re) volume r q :=
    (Complex.continuous_re.comp_continuousOn (hlow.inner hF)).intervalIntegrable_of_Icc hrq
  rw [← intervalIntegral.integral_add hih hil]
  unfold PeriodicRetainedTransitionTest.runningWork
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc r q := by simpa only [uIcc_of_le hrq] using ht
  have hreg : t ∈ Ico 0 T := ⟨hr.trans ht'.1, ht'.2.trans_lt hq⟩
  have hpair := hu.lowMixedRegistrySourceTest_pairing hreg K test.shells N test.shellsBelow E test.zeroNotMem
    test.sectionCovered test.shellsCovered test.mask test.maskMeasurable test.maskBound test.maskSupported
    test.second test.selector test.selectorMeasurable test.selectorBound
  dsimp only
  rw [← hpair, test.static_registry_source_split, inner_add_left, Complex.add_re]

/-- Decompose the physical two-low work of a retained transition into
    the affine term, core Taylor pairing and exterior term. The same
    mask, frequencies and selector occur in all three integrals. -/
theorem PeriodicRetainedTransitionTest.floorLowLowWork_eq_physical_chart_parts
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν r s M radius a b : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (test : PeriodicRetainedTransitionTest K N E L)
    (hu : SolvesOn (before T) ν u₀ u p) (chart : FloorTaylorChart r s radius)
    (hν : 0 ≤ ν) (hr : 0 ≤ r) (ha : r ≤ a) (hab : a ≤ b) (hb : b ≤ s) (hs : s < T) (hM : 1 ≤ M) :
    test.floorLowLowWork hu M a b =
      test.floorChartWork .affine M u chart.center chart.cutoff a b +
        periodicFloorTaylorRunningWork M test.shells N E test.zeroNotMem test.mask test.maskMeasurable
          test.maskBound test.selector u chart.center chart.cutoff a b +
        test.floorChartWork .exterior M u chart.center chart.cutoff a b := by
  have hsub : Icc a s ⊆ Icc r s := Icc_subset_Icc_left ha
  obtain ⟨_, hsplit⟩ := hu.floorLowLow_running_eq_affine_add_taylor_add_exterior hν (hr.trans ha)
    (hab.trans hb) hs M hM test.shells N E test.zeroNotMem test.mask test.maskMeasurable
    test.maskBound test.selector test.selectorMeasurable test.selectorBound
    chart.center (chart.centerContinuous.mono hsub) chart.cutoff
    (chart.cutoffContinuous.mono fun _ ht => ⟨hsub ht.1, ht.2⟩)
  exact hsplit b ⟨hab, hb⟩

namespace RecurrentBlockBandExit.RegeneratedRetest

local notation "Register" => Finset FloorTaylorEvent
local notation "CellLabel" => Bool × (WaveVector × WaveVector × WaveVector)

variable {T ν r s scale B floor charge detector testConstant aboveTestConstant b payment : ℝ}
variable {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
variable {seeds : Finset WaveVector}
variable {e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
variable {regs : e.RegeneratedInputRegistries b payment} {basePoint : Space}

/-- The signed cell on a padded expanded receiver has the physical
    high, transport and low-frequency decomposition at the reset floor.
    This identity holds at the selected endpoint of the same stage. -/
theorem receiverSignedStage_run_eq_static_chart_work
    (ret : RegeneratedRetest regs basePoint) {N : ℕ} {A q radius : ℝ}
    (extra active : Register) (hA : 0 ≤ A) (S : Finset ℕ) (hS : S ⊆ Finset.range N) (i : CellLabel)
    (chart : FloorTaylorChart r s radius) (hν : 0 ≤ ν) (hr : 0 ≤ r) (hs : s < T) (hq : q ∈ Icc r s)
    (hM : 1 ≤ min floor (heatInputFloor scale / 4) / 2) :
    let M := min floor (heatInputFloor scale / 4) / 2
    let test := ret.receiverCellTestAt N extra active A hA S hS i
    let run := (ret.receiverSignedStage extra active A hA N S hS).run
      (ret.zero_notMem_receiverSignedSection N) u r ret.width
    run i q = test.highInputWork hu M r q + test.floorTransportResidualWork M u r q +
      (if test.second then 0 else
        test.floorChartWork .affine M u chart.center chart.cutoff r q +
          periodicFloorTaylorRunningWork M test.shells N (ret.receiverSignedSection N) test.zeroNotMem
            test.mask test.maskMeasurable test.maskBound test.selector u chart.center chart.cutoff r q +
          test.floorChartWork .exterior M u chart.center chart.cutoff r q) := by
  intro M test run
  have hsplit := hu.retainedTransitionWork_eq_high_add_floor_terms hr hq.1 (hq.2.trans_lt hs)
    (fun _ hk => ret.shell_scale_ge hk) test
  have hparts := test.floorLowLowWork_eq_physical_chart_parts hu chart hν hr le_rfl hq.1 hq.2 hs hM
  have hrun : test.runningWork u r q = run i q :=
    ret.receiverCellTestAt_runningWork N extra active A hA S hS i q
  rw [← hrun, hsplit, hparts]

/-- A charged signed cell provides a high-input or floor-input physical
    pairing on that same prefix, preserving the original output mask. -/
theorem receiverSignedStage_static_source_charge
    (ret : RegeneratedRetest regs basePoint) {N : ℕ} {A q M σ : ℝ}
    (extra active : Register) (hA : 0 ≤ A) (S : Finset ℕ) (hS : S ⊆ Finset.range N) (i : CellLabel)
    (hr : 0 ≤ r) (hq : q ∈ Icc r s) (hs : s < T) :
    let test := ret.receiverCellTestAt N extra active A hA S hS i
    let run := (ret.receiverSignedStage extra active A hA N S hS).run
      (ret.zero_notMem_receiverSignedSection N) u r ret.width
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    let F := normalizedFourierSourceAt hu zero_lt_one 0
    let G (t : ℝ) := periodicFloorMixedRegistrySourceTest M test.shells N (ret.receiverSignedSection N)
      test.zeroNotMem test.mask test.maskMeasurable test.maskBound test.second test.selector (c t)
    σ ≤ |run i q| →
      σ / 2 ≤ |∫ t in r..q, (⟪test.highInputSourceWithRetainedOutput M (c t), F t⟫_ℂ).re| ∨
      σ / 2 ≤ |∫ t in r..q, (⟪G t, F t⟫_ℂ).re| := by
  intro test run c F G hcharge
  have heq : run i q = test.runningWork u r q :=
    (ret.receiverCellTestAt_runningWork N extra active A hA S hS i q).symm
  rw [heq, test.runningWork_eq_static_source_pairings (M := M) hu hr hq.1 (hq.2.trans_lt hs)] at hcharge
  have hsum := hcharge.trans (abs_add_le _ _)
  by_contra! hsmall
  linarith only [hsum, hsmall.1, hsmall.2]

#print axioms PeriodicRetainedTransitionTest.floorLowLowWork_eq_physical_chart_parts
#print axioms receiverSignedStage_run_eq_static_chart_work
#print axioms PeriodicRetainedTransitionTest.runningWork_eq_static_source_pairings
#print axioms receiverSignedStage_static_source_charge

end RecurrentBlockBandExit.RegeneratedRetest
end NavierStokes
