import PeriodicAffineCollarSaturationTrace
import PeriodicAffineReceiverRootAnchor
import PeriodicAffineComplexMovingWeak
import PeriodicDynamicWitnessedHistory
import PeriodicDiscreteSmoothConvectionBound

open MeasureTheory Set
open scoped Classical ENNReal

namespace NavierStokes

local notation "Register" => Finset FloorTaylorEvent
local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize
local notation "CellLabel" => Bool × (WaveVector × WaveVector × WaveVector)
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- The fixed Fourier section and sampled collars for one marked label. -/
structure AffineSampledCollarSection where
  modes : Finset WaveVector
  inputBands : Finset ℤ
  outputBands : Finset ℤ
  samples : Finset GridPhase
  phaseRadius : ℝ
  anchorRadius : ℝ
  receiverReach : ℝ

noncomputable def AffineSampledCollarSection.symbols (E : AffineSampledCollarSection) :=
  periodicSmoothConvectionMultipliers ![E.inputBands, E.inputBands, E.outputBands]

/-- The actual owned chart of a marked test on a given active hull. -/
structure AffineSampledCollarChart where
  origin : ℝ
  left : ℝ
  right : ℝ
  cell : Space
  frame : ℝ → Space ≃L[ℝ] Space
  center : ℝ → Space
  receiver : V × ℝ → C³

noncomputable def AffineSampledCollarChart.clock (d : AffineSampledCollarChart) (scale : ℝ) :=
  physicalTime scale d.origin

noncomputable def AffineSampledCollarSection.outputAnchors (E : AffineSampledCollarSection)
    (d : AffineSampledCollarChart) (scale t : ℝ) : Finset GridPhase :=
  let A := periodicConvectionActiveGridLabels (E.symbols 2) E.samples
  A \ periodicReceiverRootFarLabels scale E.receiverReach E.anchorRadius (d.center t) A

noncomputable def AffineSampledCollarSection.inputCollar (E : AffineSampledCollarSection)
    (d : AffineSampledCollarChart) (scale : ℝ) (second : Bool) (t : ℝ) : Finset GridPhase :=
  let A (i : Fin 3) := periodicConvectionActiveGridLabels (E.symbols i) E.samples
  (E.outputAnchors d scale t).biUnion (fun z =>
    periodicDiscreteConvectionInputCollar E.phaseRadius z (if second then A 1 else A 0))

noncomputable def AffineSampledCollarChart.highWork (d : AffineSampledCollarChart)
    (E : AffineSampledCollarSection) (u : Velocity) (χ : Space → ℝ) (scale t : ℝ) : ℝ :=
  let θ (y : Space) := χ y • complexPacketRealVelocity (d.receiver (chart.symm y, t))
  let v (n : WaveVector) := periodicDyadicOutputMultiplier E.inputBands n • velocityFourierCoeff
    (fun x => u (x, d.clock scale t)) n
  let out := affineHighOutputReceiver scale (d.frame t) (d.center t) θ
  (periodicConvectionWork E.modes v v
    (fun n => periodicDyadicOutputMultiplier E.outputBands n • lerayMode n (out n))).re

/-- The normalized window lies before the receiver hit and carries the
    half-charge of its exact high work under its own dissipation cap. -/
def AffineSampledCollarChart.IsCharged (d : AffineSampledCollarChart)
    (E : AffineSampledCollarSection) (u : Velocity) (χ : Space → ℝ)
    (T ν scale reset hit δ budget : ℝ) : Prop :=
  reset ≤ d.clock scale d.left ∧ d.left < d.right ∧ d.clock scale d.right ≤ hit ∧
  scale * (dissipationMeasure T ν d.cell u (Ioc (d.clock scale d.left) (d.clock scale d.right))).toReal ≤ budget ∧
  δ / 2 ≤ |∫ t in Ioc d.left d.right, d.highWork E u χ scale t|

/-- The registered strict parent uses the identical input cluster selected
    by the sampled output anchors on this owned chart. -/
def AffineSampledCollarChart.ParentAt {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (d : AffineSampledCollarChart) (E : AffineSampledCollarSection) (hu : SolvesOn (before T) ν u₀ u p)
    (events : Register) (scale reset level R : ℝ) (x : FloorTaylorEvent) : Prop :=
  x ∈ events ∧ ∃ t ∈ Ioo d.left d.right, ∃ second : Bool,
    x.1 = periodicConvectionGridOwnershipInputs (E.inputCollar d scale second t) ∧
    x.2 ∈ Ioc reset (d.clock scale t) ∧
    AffineStrictParentAtLevel hu reset (d.clock scale d.right) level x ∧
    HeatInputVelocityParent u reset x.2 (4 * R) level x.1

/-- Record the parent returned by the charged chart without changing its
    selected input collar, activity time or velocity test. -/
theorem AffineSampledCollarChart.exists_parentAt_of_selected
    {T ν scale reset level R : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} (d : AffineSampledCollarChart) (E : AffineSampledCollarSection)
    (events : Register)
    (h : ∃ t ∈ Ioo d.left d.right, ∃ second : Bool, ∃ v ∈ Ioc reset (d.clock scale t),
      let P := periodicConvectionGridOwnershipInputs (E.inputCollar d scale second t)
      (P, v) ∈ events ∧ AffineStrictParentAtLevel hu reset (d.clock scale d.right) level (P, v) ∧
        HeatInputVelocityParent u reset v (4 * R) level P) :
    ∃ x, d.ParentAt E hu events scale reset level R x := by
  obtain ⟨t, ht, second, v, hv, hEvent, hStrict, hVelocity⟩ := h
  exact ⟨_, hEvent, t, ht, second, rfl, hv, hStrict, hVelocity⟩

namespace RecurrentBlockBandExit.RegeneratedRetest

variable {T ν r s scale B floor charge detector testConstant aboveTestConstant b payment : ℝ}
variable {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
variable {seeds : Finset WaveVector}
variable {e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
variable {regs : e.RegeneratedInputRegistries b payment} {basePoint : Space}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5400000 in
/-- Dynamic saturation retains an active strict parent on the sampled input
    collar of every charged marked label. The signed floor steps retain
    their original tests, tolerances and side-resolution conditions. -/
theorem exists_sampledInputCollar_dynamic_saturation_with_witnesses
    (ret : RegeneratedRetest regs basePoint) {N : ℕ} {M radius τ level R δ budget : ℝ}
    (hr : 0 ≤ r) (hs : s < T) (hM : 0 < M) (hτ : 0 < τ)
    (hFloor : heatInputFloor scale ≤ M / 16) (hHeat : 0 < heatInputFloor scale)
    {ι : Type*} (marked : Register → ℝ → Finset ι) (sections : ι → AffineSampledCollarSection)
    (owned : Register → ℝ → ι → AffineSampledCollarChart) (χ : Space → ℝ) (events : Register)
    (hSupport : ∀ (i : ι) (second : Bool) (n : WaveVector),
      (sections i).symbols (if second then 1 else 0) n ≠ 0 →
      M < frequencyMagnitude n ∧ frequencyMagnitude n ≤ 4 * R)
    {queue : FlexibleFloorWorkRegistries hu r s M radius τ N}
    (split : FlexibleFloorWorkSplitRegistry queue) (taylorChart : FloorTaylorChart r s radius)
    (A : ℝ) (hA : 0 ≤ A) (S : Register → Finset ℕ) (hS : ∀ active, S active ⊆ Finset.range N)
    (cells : Finset CellLabel) (hit : Register → CellLabel → ℝ → Prop) :
    let extra := events.filter (fun x => ∀ n ∈ ownershipInputClusterModes x.1,
      heatInputFloor scale ≤ frequencyMagnitude n ∧ frequencyMagnitude n ≤ 16 * R)
    let augmented := (ret.addSourceEvents extra).addSourceEvents split.expandedEvents
    ∀ (L : ℝ) (hL : augmented.width ≤ L),
    let wide := augmented.widenReceiverTraces L hL
    let all := wide.events ∪ split.expandedEvents
    let charged (active : Register) (q : ℝ) (i : ι) :=
      (owned active q i).IsCharged (sections i) u χ T ν scale r q δ budget
    let parent (active : Register) (q : ℝ) (i : ι) (x : FloorTaylorEvent) :=
      (owned active q i).ParentAt (sections i) hu events scale r level R x
    let frequencyBounds (x : FloorTaylorEvent) := ∀ n ∈ ownershipInputClusterModes x.1,
      heatInputFloor scale ≤ frequencyMagnitude n ∧ frequencyMagnitude n < 16 * R
    let reason (active : Register) (q : ℝ) (x : FloorTaylorEvent) :=
      ∃ i ∈ marked active q, charged active q i ∧ parent active q i x ∧ frequencyBounds x
    (∀ active ⊆ all, ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit active i q) →
    (∀ active ⊆ all, ∀ q ∈ Ioo r s, ∀ i ∈ marked active q,
      charged active q i → ∃ x, parent active q i x) →
    ∀ initial ⊆ all,
    ∃ final : Register, initial ⊆ final ∧ final ⊆ all ∧
      split.DynamicWitnessedHistory wide taylorChart A hA S hS cells hit (heatInputFloor scale) reason initial final ∧
      ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit final i q ∧
        (∀ j ∈ periodicTransitionLabels wide.width N, ∀ part : Option FloorChartContribution, ∀ t ∈ Icc r q,
          |queue.work taylorChart (wide.receiverCellTestAt N split.expandedEvents final A hA (S final) (hS final) j)
            final part t| ≤ τ) ∧
        (∀ x ∈ final, x ∈ queue.contactEvents → x.2 ∈ Ico r q → split.SideResolved (heatInputFloor scale) final x q) ∧
        ∀ i ∈ marked final q, charged final q i →
          ∃ x ∈ final, parent final q i x ∧ frequencyBounds x ∧
            ∀ j ∈ x.1, ∀ n ∈ ownershipInputPacketModes j, n ≠ 0 →
              ∀ k, n ∈ periodicDyadicBandModes k → k ∈ wide.shells ∧ Sum.inr x ∈ wide.hull final k := by
  intro extra augmented L hL wide all charged parent frequencyBounds reason hFind hParent initial hInitial
  let good (active : Register) (q : ℝ) :=
    ∀ i ∈ marked active q, charged active q i → ∃ x ∈ active, parent active q i x ∧ frequencyBounds x
  have hEntry (active : Register) (hActive : active ⊆ all) (q : ℝ) (hq : q ∈ Ioo r s)
      (i : ι) (hi : i ∈ marked active q) (hCharged : charged active q i) :
      ∃ x, parent active q i x ∧ frequencyBounds x ∧
        (x ∈ active ∨ (x ∈ wide.events ∧ x ∉ active ∧ x.2 ∈ Ico r q)) := by
    obtain ⟨x, hx⟩ := hParent active hActive q hq i hi hCharged
    let d := owned active q i
    let E := sections i
    have hFinish : d.clock scale d.right ≤ q := hCharged.2.2.1
    obtain ⟨hxEvent, t, ht, second, hCluster, htEvent, hStrict, hVelocity⟩ := hx
    let w := E.symbols (if second then 1 else 0)
    let Z := E.outputAnchors d scale t
    let G := Z.biUnion (fun z => periodicDiscreteConvectionInputCollar E.phaseRadius z
      (periodicConvectionActiveGridLabels w E.samples))
    have hG : G = E.inputCollar d scale second t := by cases second <;> rfl
    have hCanonical : (periodicConvectionGridOwnershipInputs G, x.2) = x :=
      Prod.ext ((congrArg periodicConvectionGridOwnershipInputs hG).trans hCluster.symm) rfl
    have hF (n : WaveVector) (hn : n ∈ ownershipInputClusterModes x.1) :
        heatInputFloor scale ≤ frequencyMagnitude n ∧ frequencyMagnitude n < 16 * R := by
      rw [hCluster, ← hG] at hn
      obtain ⟨hlo, hhi⟩ := periodicSampledInputCollarParent_modes (L := E.phaseRadius)
        hM.le w (hSupport i second) E.samples Z n hn
      exact ⟨hFloor.trans hlo.le, hhi⟩
    have hInsert := ret.sampledInputCollarParent_active_or_insertable (L := E.phaseRadius) (q := x.2) (level := level)
      hM.le hFloor w (hSupport i second) E.samples Z events active hFinish
    change (periodicConvectionGridOwnershipInputs G, x.2) ∈ events →
      AffineStrictParentAtLevel hu r (d.clock scale d.right) level (periodicConvectionGridOwnershipInputs G, x.2) →
      (periodicConvectionGridOwnershipInputs G, x.2) ∈ active ∨
        ((periodicConvectionGridOwnershipInputs G, x.2) ∈ (ret.addSourceEvents extra).events ∧
          (periodicConvectionGridOwnershipInputs G, x.2) ∉ active ∧ x.2 ∈ Ico r q) at hInsert
    rw [hCanonical] at hInsert
    refine ⟨x, ⟨hxEvent, t, ht, second, hCluster, htEvent, hStrict, hVelocity⟩, hF, ?_⟩
    rcases hInsert hxEvent hStrict with hxActive | ⟨hxExpanded, hxFresh, hxTime⟩
    · exact Or.inl hxActive
    · exact Or.inr ⟨(ret.addSourceEvents extra).events_subset_addSourceEvents split.expandedEvents hxExpanded,
        hxFresh, hxTime⟩
  have hResolve (active : Register) (hActive : active ⊆ all) (q : ℝ) (hq : q ∈ Ioo r s) :
      good active q ∨ ∃ x ∈ wide.events, x ∉ active ∧ x.2 ∈ Ico r q ∧ reason active q x := by
    by_cases hGood : good active q
    · exact Or.inl hGood
    · right
      change ¬ (∀ i ∈ marked active q, charged active q i → ∃ x ∈ active, parent active q i x ∧ frequencyBounds x) at hGood
      push Not at hGood
      obtain ⟨i, hi, hCharged, hMissing⟩ := hGood
      obtain ⟨x, hx, hFreq, hStatus⟩ := hEntry active hActive q hq i hi hCharged
      rcases hStatus with hxActive | ⟨hxWide, hxFresh, hxTime⟩
      · exact (hMissing x hxActive hx hFreq).elim
      · exact ⟨x, hxWide, hxFresh, hxTime, i, hi, hCharged, hx, hFreq⟩
  obtain ⟨final, hInitialFinal, hFinal, hHistory, i, hi, q, hq, hHit, hWork, hSide, hGood⟩ :=
    split.exists_dynamic_signed_saturation_with_witnesses (ret := wide) taylorChart A hA S hS cells hit
      (heatInputFloor scale) hr hs hHeat hM hτ hFind good reason hResolve initial hInitial
  refine ⟨final, hInitialFinal, hFinal, hHistory, i, hi, q, hq, hHit, hWork, hSide, ?_⟩
  intro j hj hCharged
  obtain ⟨x, hxActive, hx, hFreq⟩ := hGood j hj hCharged
  refine ⟨x, hxActive, hx, hFreq, ?_⟩
  have hxExtra : x ∈ extra := Finset.mem_filter.mpr ⟨hx.1, fun n hn => ⟨(hFreq n hn).1, (hFreq n hn).2.le⟩⟩
  have hxAdmitted : x ∈ (ret.addSourceEvents extra).admittedHeatEvents := by
    rcases ret.addSourceEvents_admitted_or_below extra hxExtra with h | ⟨n, hn, hBelow⟩
    · exact h
    · exact (hBelow.not_ge (hFreq n hn).1).elim
  have hxWide : x ∈ wide.admittedHeatEvents :=
    (ret.addSourceEvents extra).admittedHeatEvents_subset_addSourceEvents split.expandedEvents hxAdmitted
  intro g hg n hn hn₀ k hk
  exact wide.heatEvent_band_has_trace hxWide hxActive hg hn hn₀ hk

end RecurrentBlockBandExit.RegeneratedRetest
end NavierStokes
