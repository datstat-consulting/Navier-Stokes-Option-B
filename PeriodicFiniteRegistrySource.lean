import PeriodicRecurrentRegistryCrossing
import PeriodicRecurrentHullFloor

/-!
# Finite spatial registries for the retained mixed work

The retained shell cutoff fixes a finite Fourier source section before the
static hull is chosen. A uniform test bound and the ownership packet tail
estimate then put a fixed fraction of every charged test on a common finite
list of spatial packet pairs.
-/

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

local notation "Phase" => PeriodicFramePhase
local notation "PacketPoint" => PacketTorus × WaveVector
local notation "PacketTriple" => PacketPoint × PacketPoint × PacketPoint

noncomputable def retainedRegistryInputModes (N : ℕ) (E : Finset WaveVector) : Finset WaveVector :=
  E.filter (fun n => frequencyMagnitude n ≤ 4 * periodicDyadicScale (N : ℤ))

abbrev sourceInputPairs (D : Finset WaveVector) : Finset PeriodicSourceIndex :=
  let A := D.product (Finset.univ : Finset (Fin 3))
  A.product A

theorem mem_sourceInputPairs {D : Finset WaveVector} {z : PeriodicSourceIndex} :
    z ∈ sourceInputPairs D ↔ z.1.1 ∈ D ∧ z.2.1 ∈ D := by
  simp [sourceInputPairs]

/-- The physical source test with both inputs restricted by the retained
    shell cutoff. Its output is obtained from the same restricted velocity. -/
noncomputable def periodicLowMixedRegistrySourceTest (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector)
    (hE₀ : (0 : WaveVector) ∉ E) (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (second : Bool) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (c : WaveVector → ComplexVelocity) : PhysicalPeriodicSource :=
  let D := retainedRegistryInputModes N E
  let d (n : WaveVector) := if n ∈ D then c n else 0
  let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
  finitePeriodicSourceTest 1 (sourceInputPairs D) (periodicMixedSourceKernel S E hE₀ a ha ha₁ v second w)

private theorem continuousOn_finiteMixedRegistrySourceTest {I : Set ℝ} (S : Finset ℕ) (E D : Finset WaveVector)
    (J : Finset PeriodicSourceIndex)
    (hE₀ : (0 : WaveVector) ∉ E) (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (second : Bool) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ k l m, Measurable (w k l m))
    (hw₁ : ∀ k l m z, ‖w k l m z‖ ≤ 1) (c : ℝ → WaveVector → ComplexVelocity)
    (hc : ∀ n, ContinuousOn (fun t => c t n) I) :
    ContinuousOn (fun t => finitePeriodicSourceTest 1 J (periodicMixedSourceKernel S E hE₀ a ha ha₁
      (periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ (fun n => if n ∈ D then c t n else 0))
      second w)) I := by
  classical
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
    · exact continuousOn_periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d hd j
  · exact hw
  · exact hw₁

theorem continuousOn_periodicLowMixedRegistrySourceTest {I : Set ℝ}
    (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector)
    (hE₀ : (0 : WaveVector) ∉ E) (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (second : Bool) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ k l m, Measurable (w k l m))
    (hw₁ : ∀ k l m z, ‖w k l m z‖ ≤ 1) (c : ℝ → WaveVector → ComplexVelocity)
    (hc : ∀ n, ContinuousOn (fun t => c t n) I) :
    ContinuousOn (fun t => periodicLowMixedRegistrySourceTest S N E hE₀ a ha ha₁ second w (c t)) I :=
  continuousOn_finiteMixedRegistrySourceTest S E _ _ hE₀ a ha ha₁ second w hw hw₁ c hc

theorem SolvesOn.lowMixedRegistrySourceTest_pairing {T ν t : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (ht : t ∈ Ico 0 T) (K : Finset ℤ) (S : Finset ℕ) (N : ℕ) (hN : ∀ k ∈ S, k < N)
    (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (hK : ∀ k ∈ K, periodicDyadicBandModes k ⊆ E) (hS : ∀ k ∈ S, periodicDyadicBandModes (k : ℤ) ⊆ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (haK : ∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) (second : Bool)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ k l m, Measurable (w k l m))
    (hw₁ : ∀ k l m z, ‖w k l m z‖ ≤ 1) :
    let c := velocityFourierCoeff (fun x => u (x, t))
    let f := periodicSolenoidalSectionSignal E hE₀ c
    let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ c
    ⟪periodicLowMixedRegistrySourceTest S N E hE₀ a ha ha₁ second w c,
      normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ =
      periodicDyadicConvectionAnalysisSum S (periodicMixedConvectionSignals f v second) w := by
  intro c f v
  have hclock : physicalTime 1 0 t = t := by simp [physicalTime]
  have ht' : physicalTime 1 0 t ∈ Ico 0 T := by rwa [hclock]
  have hreg := hu.smoothPeriodicSolenoidal_slice ht
  have h := periodicMixedConvectionAnalysisSum_eq_inner_low_frequency_source hreg.1 hreg.2.1
    K S N hN E hE₀ hK hS a ha ha₁ haK second w hw hw₁
  rw [normalizedFourierSourceAt, dif_pos ht']
  simpa only [periodicLowMixedRegistrySourceTest, retainedRegistryInputModes, sourceInputPairs, hclock] using h.symm

theorem retainedRegistryInputModes_subset_cutoff (N : ℕ) (E : Finset WaveVector)
    (hE₀ : (0 : WaveVector) ∉ E) :
    retainedRegistryInputModes N E ⊆ annularCutoffModes (4 * periodicDyadicScale (N : ℤ)) := by
  intro n hn
  obtain ⟨hnE, hnR⟩ := Finset.mem_filter.mp hn
  exact mem_annularCutoffModes.mpr ⟨fun h => hE₀ (h ▸ hnE), hnR⟩

/-- The retained registry with both original Fourier inputs strictly above
    the hull floor. The output test uses the same cutoff on its input. -/
noncomputable def periodicHighMixedRegistrySourceTest (M : ℝ) (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector)
    (hE₀ : (0 : WaveVector) ∉ E) (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (second : Bool) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (c : WaveVector → ComplexVelocity) : PhysicalPeriodicSource :=
  let D := (retainedRegistryInputModes N E).filter (fun n => M < frequencyMagnitude n)
  let d (n : WaveVector) := if n ∈ D then c n else 0
  let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
  finitePeriodicSourceTest 1 (sourceInputPairs D) (periodicMixedSourceKernel S E hE₀ a ha ha₁ v second w)

theorem continuousOn_periodicHighMixedRegistrySourceTest {I : Set ℝ}
    (M : ℝ) (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector)
    (hE₀ : (0 : WaveVector) ∉ E) (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (second : Bool) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ k l m, Measurable (w k l m))
    (hw₁ : ∀ k l m z, ‖w k l m z‖ ≤ 1) (c : ℝ → WaveVector → ComplexVelocity)
    (hc : ∀ n, ContinuousOn (fun t => c t n) I) :
    ContinuousOn (fun t => periodicHighMixedRegistrySourceTest M S N E hE₀ a ha ha₁ second w (c t)) I :=
  continuousOn_finiteMixedRegistrySourceTest S E _ _ hE₀ a ha ha₁ second w hw hw₁ c hc

/-- The part of the retained registry testing pairs with at least one input
    at or below the hull floor. It keeps the original localized output. -/
noncomputable def periodicFloorMixedRegistrySourceTest (M : ℝ) (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector)
    (hE₀ : (0 : WaveVector) ∉ E) (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (second : Bool) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (c : WaveVector → ComplexVelocity) : PhysicalPeriodicSource :=
  let D := retainedRegistryInputModes N E
  let d (n : WaveVector) := if n ∈ D then c n else 0
  let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
  let J := (sourceInputPairs D).filter (fun z => frequencyMagnitude z.1.1 ≤ M ∨ frequencyMagnitude z.2.1 ≤ M)
  finitePeriodicSourceTest 1 J (periodicMixedSourceKernel S E hE₀ a ha ha₁ v second w)

set_option maxHeartbeats 800000 in
/-- Splitting the retained registry at the floor leaves its localized
    output and selector intact. The two tests have disjoint input support. -/
theorem periodicLowMixedRegistrySourceTest_eq_high_add_floor
    (K : Finset ℤ) (M : ℝ) (hM : ∀ k ∈ K, M ≤ periodicDyadicScale k)
    (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector)
    (hE₀ : (0 : WaveVector) ∉ E) (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (haK : ∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0)
    (second : Bool) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (c : WaveVector → ComplexVelocity) :
    periodicLowMixedRegistrySourceTest S N E hE₀ a ha ha₁ second w c =
      periodicHighMixedRegistrySourceTest M S N E hE₀ a ha ha₁ second w c +
        periodicFloorMixedRegistrySourceTest M S N E hE₀ a ha ha₁ second w c := by
  classical
  let D := retainedRegistryInputModes N E
  let Dhi := D.filter (fun n => M < frequencyMagnitude n)
  let d (n : WaveVector) := if n ∈ D then c n else 0
  let dhi (n : WaveVector) := if n ∈ Dhi then c n else 0
  let lo (z : PeriodicSourceIndex) := frequencyMagnitude z.1.1 ≤ M ∨ frequencyMagnitude z.2.1 ≤ M
  let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
  let vhi := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ dhi
  let H := periodicMixedSourceKernel S E hE₀ a ha ha₁ v second w
  have hdhi : (fun n => if frequencyMagnitude n ≤ M then 0 else d n) = dhi := by
    funext n
    by_cases hn : frequencyMagnitude n ≤ M <;>
      simp [dhi, d, Dhi, hn, not_lt.mpr, lt_of_not_ge]
  have hv : v = vhi := by
    simpa only [v, vhi, hdhi] using
      periodicLerayLocalizedSectionSignal_eq_remove_low_input K E hE₀ M hM a ha ha₁ haK d
  have hJ : (sourceInputPairs D).filter (fun z => ¬ lo z) = sourceInputPairs Dhi := by
    ext z
    simp only [Finset.mem_filter, mem_sourceInputPairs, Dhi, lo, not_or, not_le]
    tauto
  change finitePeriodicSourceTest 1 (sourceInputPairs D) H =
    finitePeriodicSourceTest 1 (sourceInputPairs Dhi)
      (periodicMixedSourceKernel S E hE₀ a ha ha₁ vhi second w) +
      finitePeriodicSourceTest 1 ((sourceInputPairs D).filter lo) H
  rw [← hv, ← hJ]
  simp only [finitePeriodicSourceTest_one_eq_sum, add_comm
    (∑ z ∈ (sourceInputPairs D).filter (fun z => ¬ lo z), _)]
  exact (Finset.sum_filter_add_sum_filter_not (sourceInputPairs D) lo _).symm

set_option maxHeartbeats 950000 in
/-- Pairing the high input test with the physical source gives the mixed
    form on precisely the retained modes above the hull floor. -/
theorem SolvesOn.highMixedRegistrySourceTest_pairing {T ν t : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (ht : t ∈ Ico 0 T) (M : ℝ) (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector)
    (hE₀ : (0 : WaveVector) ∉ E) (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (second : Bool) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ k l m, Measurable (w k l m))
    (hw₁ : ∀ k l m z, ‖w k l m z‖ ≤ 1) :
    let c := velocityFourierCoeff (fun x => u (x, t))
    let D := (retainedRegistryInputModes N E).filter (fun n => M < frequencyMagnitude n)
    let d (n : WaveVector) := if n ∈ D then c n else 0
    let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
    ⟪periodicHighMixedRegistrySourceTest M S N E hE₀ a ha ha₁ second w c,
      normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ =
      periodicDyadicConvectionAnalysisSum S (periodicMixedInputSignals E hE₀ a ha ha₁ d d v second) w := by
  classical
  intro c D d v
  let H := periodicMixedSourceKernel S E hE₀ a ha ha₁ v second w
  have hDE : D ⊆ E := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hzero (z : PeriodicSourceIndex) (hz : z ∈ sourceInputPairs D) : z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 := by
    obtain ⟨h₀, h₁⟩ := mem_sourceInputPairs.mp hz
    exact ⟨fun h => hE₀ (h ▸ hDE h₀), fun h => hE₀ (h ▸ hDE h₁)⟩
  have hclock : physicalTime 1 0 t = t := by simp [physicalTime]
  have ht' : physicalTime 1 0 t ∈ Ico 0 T := by rwa [hclock]
  have hd (n : WaveVector) (hn : n ∉ D) : d n = 0 := if_neg hn
  change ⟪finitePeriodicSourceTest 1 (sourceInputPairs D) H, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ = _
  rw [hu.inner_finitePeriodicSourceTest_normalizedFourierSourceAt zero_lt_one ht' _ hzero H, hclock,
    periodicMixedInputAnalysisSum_eq_sum_sourceKernel S E hE₀ a ha ha₁ D d d hd hd v second w hw hw₁]
  change (∑ z ∈ sourceInputPairs D, c z.1.1 z.1.2 * c z.2.1 z.2.2 * H z) =
    ∑ z ∈ sourceInputPairs D, d z.1.1 z.1.2 * d z.2.1 z.2.2 * H z
  exact Finset.sum_congr rfl fun z hz => by
    obtain ⟨h₀, h₁⟩ := mem_sourceInputPairs.mp hz
    simp only [d, if_pos h₀, if_pos h₁]

set_option maxHeartbeats 950000 in
/-- The floor test pairs with the low first input and all second inputs,
    plus the high first input and the low second input. Every pair is
    counted once and the two terms share the localized output. -/
theorem SolvesOn.floorMixedRegistrySourceTest_pairing {T ν t : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (ht : t ∈ Ico 0 T) (M : ℝ) (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector)
    (hE₀ : (0 : WaveVector) ∉ E) (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (second : Bool) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ k l m, Measurable (w k l m))
    (hw₁ : ∀ k l m z, ‖w k l m z‖ ≤ 1) :
    let c := velocityFourierCoeff (fun x => u (x, t))
    let D := retainedRegistryInputModes N E
    let d (n : WaveVector) := if n ∈ D then c n else 0
    let lo (n : WaveVector) := if frequencyMagnitude n ≤ M then d n else 0
    let hi (n : WaveVector) := if frequencyMagnitude n ≤ M then 0 else d n
    let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
    ⟪periodicFloorMixedRegistrySourceTest M S N E hE₀ a ha ha₁ second w c,
      normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ =
      periodicDyadicConvectionAnalysisSum S (periodicMixedInputSignals E hE₀ a ha ha₁ lo d v second) w +
        periodicDyadicConvectionAnalysisSum S (periodicMixedInputSignals E hE₀ a ha ha₁ hi lo v second) w := by
  classical
  intro c D d lo hi v
  let P := sourceInputPairs D
  let lowPair (z : PeriodicSourceIndex) := frequencyMagnitude z.1.1 ≤ M ∨ frequencyMagnitude z.2.1 ≤ M
  let H := periodicMixedSourceKernel S E hE₀ a ha ha₁ v second w
  have hDE : D ⊆ E := Finset.filter_subset _ _
  have hzero (z : PeriodicSourceIndex) (hz : z ∈ P.filter lowPair) : z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 := by
    obtain ⟨h₀, h₁⟩ := mem_sourceInputPairs.mp ((Finset.mem_filter.mp hz).1)
    exact ⟨fun h => hE₀ (h ▸ hDE h₀), fun h => hE₀ (h ▸ hDE h₁)⟩
  have hclock : physicalTime 1 0 t = t := by simp [physicalTime]
  have ht' : physicalTime 1 0 t ∈ Ico 0 T := by rwa [hclock]
  have hd (n : WaveVector) (hn : n ∉ D) : d n = 0 := if_neg hn
  have hlo (n : WaveVector) (hn : n ∉ D) : lo n = 0 := by simp [lo, hd n hn]
  have hhi (n : WaveVector) (hn : n ∉ D) : hi n = 0 := by simp [hi, hd n hn]
  change ⟪finitePeriodicSourceTest 1 (P.filter lowPair) H, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ = _
  rw [hu.inner_finitePeriodicSourceTest_normalizedFourierSourceAt zero_lt_one ht' _ hzero H, hclock,
    periodicMixedInputAnalysisSum_eq_sum_sourceKernel S E hE₀ a ha ha₁ D lo d hlo hd v second w hw hw₁,
    periodicMixedInputAnalysisSum_eq_sum_sourceKernel S E hE₀ a ha ha₁ D hi lo hhi hlo v second w hw hw₁]
  change (∑ z ∈ P.filter lowPair, c z.1.1 z.1.2 * c z.2.1 z.2.2 * H z) =
    (∑ z ∈ P, lo z.1.1 z.1.2 * d z.2.1 z.2.2 * H z) +
      (∑ z ∈ P, hi z.1.1 z.1.2 * lo z.2.1 z.2.2 * H z)
  rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z hz
  obtain ⟨h₀, h₁⟩ := mem_sourceInputPairs.mp hz
  by_cases hz₀ : frequencyMagnitude z.1.1 ≤ M <;> by_cases hz₁ : frequencyMagnitude z.2.1 ≤ M <;>
    simp [lo, hi, d, h₀, h₁, hz₀, hz₁]

/-- When the first slot is localized, only the low second input survives
    in the floor contribution to the physical source pairing. -/
theorem SolvesOn.floorMixedRegistrySourceTest_pairing_low_second {T ν t : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (ht : t ∈ Ico 0 T) (K : Finset ℤ) (M : ℝ) (hM : ∀ k ∈ K, M ≤ periodicDyadicScale k)
    (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (haK : ∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ k l m, Measurable (w k l m))
    (hw₁ : ∀ k l m z, ‖w k l m z‖ ≤ 1) :
    let c := velocityFourierCoeff (fun x => u (x, t))
    let D := retainedRegistryInputModes N E
    let d (n : WaveVector) := if n ∈ D then c n else 0
    let lo (n : WaveVector) := if frequencyMagnitude n ≤ M then d n else 0
    let hi (n : WaveVector) := if frequencyMagnitude n ≤ M then 0 else d n
    let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
    ⟪periodicFloorMixedRegistrySourceTest M S N E hE₀ a ha ha₁ true w c,
      normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ =
      periodicDyadicConvectionAnalysisSum S (periodicMixedInputSignals E hE₀ a ha ha₁ hi lo v true) w := by
  intro c D d lo hi v
  have hlo (n : WaveVector) (hn : M < frequencyMagnitude n) : lo n = 0 := if_neg hn.not_ge
  have hzero := periodicMixedInputAnalysisSum_eq_zero_of_low_localized_input K E hE₀ M hM
    a ha ha₁ haK lo d hlo v S w hw₁
  have h := hu.floorMixedRegistrySourceTest_pairing ht M S N E hE₀ a ha ha₁ true w hw hw₁
  change _ = periodicDyadicConvectionAnalysisSum S (periodicMixedInputSignals E hE₀ a ha ha₁ lo d v true) w +
    periodicDyadicConvectionAnalysisSum S (periodicMixedInputSignals E hE₀ a ha ha₁ hi lo v true) w at h
  rw [hzero, zero_add] at h
  exact h

/-- The actual signed mixed work splits into high-input work and a source
    pairing confined to the low strip of the two-input lattice. -/
theorem SolvesOn.mixedRegistryWork_eq_high_add_floor {T ν t : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (ht : t ∈ Ico 0 T) (K : Finset ℤ) (M : ℝ) (hM : ∀ k ∈ K, M ≤ periodicDyadicScale k)
    (S : Finset ℕ) (N : ℕ) (hN : ∀ k ∈ S, k < N)
    (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (hK : ∀ k ∈ K, periodicDyadicBandModes k ⊆ E) (hS : ∀ k ∈ S, periodicDyadicBandModes (k : ℤ) ⊆ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (haK : ∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) (second : Bool)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ k l m, Measurable (w k l m))
    (hw₁ : ∀ k l m z, ‖w k l m z‖ ≤ 1) :
    let c := velocityFourierCoeff (fun x => u (x, t))
    let D := (retainedRegistryInputModes N E).filter (fun n => M < frequencyMagnitude n)
    let d (n : WaveVector) := if n ∈ D then c n else 0
    let f := periodicSolenoidalSectionSignal E hE₀ c
    let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ c
    let vhi := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
    periodicDyadicConvectionAnalysisSum S (periodicMixedConvectionSignals f v second) w =
      periodicDyadicConvectionAnalysisSum S (periodicMixedInputSignals E hE₀ a ha ha₁ d d vhi second) w +
        ⟪periodicFloorMixedRegistrySourceTest M S N E hE₀ a ha ha₁ second w c,
          normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ := by
  intro c D d f v vhi
  rw [← hu.lowMixedRegistrySourceTest_pairing ht K S N hN E hE₀ hK hS a ha ha₁ haK second w hw hw₁,
    periodicLowMixedRegistrySourceTest_eq_high_add_floor K M hM S N E hE₀ a ha ha₁ haK second w,
    inner_add_left, hu.highMixedRegistrySourceTest_pairing ht M S N E hE₀ a ha ha₁ second w hw hw₁]

set_option maxHeartbeats 900000 in
/-- The two cutoff tests split the running signed work on every regular
    interval, without adding a boundary term. -/
theorem SolvesOn.mixedRegistryIntegral_eq_high_add_floor {T ν r q : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hr : 0 ≤ r) (hrq : r ≤ q) (hq : q < T)
    (K : Finset ℤ) (M : ℝ) (hM : ∀ k ∈ K, M ≤ periodicDyadicScale k)
    (S : Finset ℕ) (N : ℕ) (hN : ∀ k ∈ S, k < N)
    (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (hK : ∀ k ∈ K, periodicDyadicBandModes k ⊆ E) (hS : ∀ k ∈ S, periodicDyadicBandModes (k : ℤ) ⊆ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (haK : ∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) (second : Bool)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ k l m, Measurable (w k l m))
    (hw₁ : ∀ k l m z, ‖w k l m z‖ ≤ 1) :
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    let f (t : ℝ) := periodicSolenoidalSectionSignal E hE₀ (c t)
    let v (t : ℝ) := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ (c t)
    let F := normalizedFourierSourceAt hu zero_lt_one 0
    let high (t : ℝ) := periodicHighMixedRegistrySourceTest M S N E hE₀ a ha ha₁ second w (c t)
    let floor (t : ℝ) := periodicFloorMixedRegistrySourceTest M S N E hE₀ a ha ha₁ second w (c t)
    (∫ t in r..q, (periodicDyadicConvectionAnalysisSum S (periodicMixedConvectionSignals (f t) (v t) second) w).re) =
      (∫ t in r..q, (⟪high t, F t⟫_ℂ).re) + (∫ t in r..q, (⟪floor t, F t⟫_ℂ).re) := by
  intro c f v F high floor
  have hc (n : WaveVector) : ContinuousOn (fun t => c t n) (Icc 0 q) :=
    hu.continuousOn_velocityFourierCoeff hq n
  have hhigh : ContinuousOn high (Icc 0 q) :=
    continuousOn_finiteMixedRegistrySourceTest S E _ _ hE₀ a ha ha₁ second w hw hw₁ c hc
  have hfloor : ContinuousOn floor (Icc 0 q) :=
    continuousOn_finiteMixedRegistrySourceTest S E _ _ hE₀ a ha ha₁ second w hw hw₁ c hc
  have hF : ContinuousOn F (Icc 0 q) := hu.continuousOn_physicalPeriodicSource hq
  have hsub : Icc r q ⊆ Icc 0 q := Icc_subset_Icc_left hr
  have hiHigh : IntervalIntegrable (fun t => (⟪high t, F t⟫_ℂ).re) volume r q :=
    ((Complex.continuous_re.comp_continuousOn (hhigh.inner hF)).mono hsub).intervalIntegrable_of_Icc hrq
  have hiFloor : IntervalIntegrable (fun t => (⟪floor t, F t⟫_ℂ).re) volume r q :=
    ((Complex.continuous_re.comp_continuousOn (hfloor.inner hF)).mono hsub).intervalIntegrable_of_Icc hrq
  rw [← intervalIntegral.integral_add hiHigh hiFloor]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hrq] at ht
  have ht' : t ∈ Ico 0 T := ⟨hr.trans ht.1, ht.2.trans_lt hq⟩
  have h := hu.lowMixedRegistrySourceTest_pairing ht' K S N hN E hE₀ hK hS a ha ha₁ haK second w hw hw₁
  dsimp only at h
  rw [periodicLowMixedRegistrySourceTest_eq_high_add_floor K M hM S N E hE₀ a ha ha₁ haK second w,
    inner_add_left] at h
  exact (congrArg Complex.re h.symm).trans (Complex.add_re _ _)

theorem SolvesOn.norm_cutSolenoidalSection_le_initial {T ν t : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (ht : t ∈ Ico 0 T) (D E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (hDE : D ⊆ E) (j : Fin 3) :
    let cut (n : WaveVector) := if n ∈ D then velocityFourierCoeff (fun x => u (x, t)) n else 0
    ‖periodicSolenoidalSectionSignal E hE₀ cut j‖ ≤ Real.sqrt (cellEnergy 0 u₀) := by
  intro cut
  let c := velocityFourierCoeff (fun x => u (x, t))
  have hreg := hu.smoothPeriodicSolenoidal_slice ht
  have henergy := velocityModeEnergy_hasSum hreg.1.continuous hreg.2.1 0
  have hD : (∑ n ∈ D, velocityModeEnergy (fun x => u (x, t)) n) ≤ cellEnergy 0 u₀ :=
    (henergy.summable.sum_le_tsum D (fun n _ => velocityModeEnergy_nonneg _ n)).trans
      (henergy.tsum_eq.trans_le (cellEnergy_le_initial hu hν ht 0))
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  change ‖periodicModeSynthesis E (fun n => lerayMode n (cut n) j)‖ ^ 2 ≤ Real.sqrt (cellEnergy 0 u₀) ^ 2
  rw [norm_sq_periodicModeSynthesis, Real.sq_sqrt (cellEnergy_nonneg 0 u₀)]
  calc
    _ = ∑ n ∈ D, ‖lerayMode n (cut n) j‖ ^ 2 :=
      (Finset.sum_subset hDE (fun n _ hn => by simp [cut, hn])).symm
    _ ≤ ∑ n ∈ D, velocityModeEnergy (fun x => u (x, t)) n := by
      apply Finset.sum_le_sum
      intro n hn
      change ‖lerayMode n (cut n) j‖ ^ 2 ≤ ∑ i : Fin 3, ‖c n i‖ ^ 2
      rw [show cut n = c n from if_pos hn, lerayMode_of_solenoidal (velocityFourierCoeff_solenoidal hreg n)]
      exact Finset.single_le_sum (fun i _ => sq_nonneg (‖c n i‖)) (Finset.mem_univ j)
    _ ≤ _ := hD

set_option maxHeartbeats 850000 in
/-- A bound for the retained registry source test can be fixed before the
    hull, selector and time interval. Only the retained cutoff and initial
    energy enter it. -/
private theorem SolvesOn.exists_uniform_cutMixedRegistrySourceTest_bound_pow {T ν : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ), ∀ t ∈ Ico 0 T, ∀ (K : Finset ℤ) (S : Finset ℕ) (E : Finset WaveVector)
      (hE₀ : (0 : WaveVector) ∉ E), (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) → (∀ l ∈ S, l < N) →
      ∀ (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
      (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
      ∀ (second : Bool) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ), (∀ k l m z, ‖w k l m z‖ ≤ 1) →
      ∀ D ⊆ retainedRegistryInputModes N E,
      let d (n : WaveVector) := if n ∈ D then velocityFourierCoeff (fun x => u (x, t)) n else 0
      let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
      ‖finitePeriodicSourceTest 1 (sourceInputPairs D) (periodicMixedSourceKernel S E hE₀ a ha ha₁ v second w)‖ ≤
        C * periodicDyadicScale (N : ℤ) ^ 5 := by
  classical
  obtain ⟨C₀, hC₀, hkernel⟩ := exists_norm_periodicMixedSourceKernel_le_pow
  obtain ⟨C₁, hC₁, hloc⟩ := exists_norm_periodicLerayLocalizedSectionSignal_le
  let B := Real.sqrt (cellEnergy 0 u₀)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  let C := 1 + 24 * C₀ * (C₁ * B)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro N t ht K S E hE₀ hK hN a ha ha₁ haK second w hw D hD c v
  let R := periodicDyadicScale (N : ℤ)
  have hR : 0 < R := periodicDyadicScale_pos _
  have hR₁ : 1 ≤ R := by simpa only [R, periodicDyadicScale, zpow_natCast] using
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := N))
  let U := annularCutoffModes (4 * R)
  let W (z : PeriodicSourceIndex) := (frequencyMagnitude z.1.1 ^ 2 * frequencyMagnitude z.2.1 ^ 2)⁻¹
  let Z := ∑ z ∈ sourceInputPairs U, W z
  let A := C₀ * R ^ 4 * (C₁ * B)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun _ _ => by dsimp only [W]; positivity
  let weight (n : WaveVector) := (frequencyMagnitude n ^ 2)⁻¹
  let modes := U ×ˢ (Finset.univ : Finset (Fin 3))
  have hZfactor : Z = (∑ z ∈ modes, weight z.1) ^ 2 := by
    change (∑ z ∈ modes ×ˢ modes, (frequencyMagnitude z.1.1 ^ 2 * frequencyMagnitude z.2.1 ^ 2)⁻¹) = _
    rw [Finset.sum_product, pow_two]
    simp_rw [mul_inv_rev, ← Finset.sum_mul]
    rw [← Finset.mul_sum]
  have hmodeSum : (∑ z ∈ modes, weight z.1) = 3 * ∑ n ∈ U, weight n := by
    rw [Finset.mul_sum]
    simp [modes, Finset.sum_product, nsmul_eq_mul]
  have hroot : Real.sqrt Z ≤ 24 * R := by
    have hsum := sum_inv_frequency_sq_le_of_radius U (show 1 ≤ 4 * R by linarith only [hR₁])
      (fun n hn => (mem_annularCutoffModes.mp hn).2)
    rw [hZfactor, Real.sqrt_sq (Finset.sum_nonneg fun _ _ => by dsimp only [weight]; positivity), hmodeSum]
    linarith only [hsum]
  let H := periodicMixedSourceKernel S E hE₀ a ha ha₁ v second w
  have hDE : D ⊆ E := hD.trans (Finset.filter_subset _ _)
  have hDU : D ⊆ U := hD.trans (retainedRegistryInputModes_subset_cutoff N E hE₀)
  have hv (j : Fin 3) : ‖v j‖ ≤ C₁ * B := hloc K E hE₀ hK a ha ha₁ haK c B hB
    (fun i => hu.norm_cutSolenoidalSection_le_initial hν ht D E hE₀ hDE i) j
  have hH (z : PeriodicSourceIndex) : ‖H z‖ ≤ A :=
    by simpa only [A, R, periodicDyadicScale, zpow_natCast] using
      hkernel N K S E hE₀ hK (fun l hl => (hN l hl).le) a ha ha₁ haK v second w hw _ (mul_nonneg hC₁ hB) hv z
  have hpair₀ (z : PeriodicSourceIndex) (hz : z ∈ sourceInputPairs D) : z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 := by
    obtain ⟨h₁, h₂⟩ := mem_sourceInputPairs.mp hz
    exact ⟨fun h => hE₀ (h ▸ hDE h₁), fun h => hE₀ (h ▸ hDE h₂)⟩
  have hsubset : sourceInputPairs D ⊆ sourceInputPairs U := fun z hz =>
    mem_sourceInputPairs.mpr ⟨hDU (mem_sourceInputPairs.mp hz).1, hDU (mem_sourceInputPairs.mp hz).2⟩
  change ‖finitePeriodicSourceTest 1 (sourceInputPairs D) H‖ ≤ C * R ^ 5
  have hcut : A * Real.sqrt Z ≤ C * R ^ 5 := calc
    _ ≤ A * (24 * R) := mul_le_mul_of_nonneg_left hroot hA
    _ = (24 * C₀ * (C₁ * B)) * R ^ 5 := by dsimp only [A]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) (by positivity)
  suffices hsq : ‖finitePeriodicSourceTest 1 (sourceInputPairs D) H‖ ^ 2 ≤ (A * Real.sqrt Z) ^ 2 by
    exact (le_of_sq_le_sq hsq (by positivity)).trans hcut
  rw [norm_sq_finitePeriodicSourceTest zero_lt_one _ hpair₀, one_pow, one_mul, mul_pow, Real.sq_sqrt hZ]
  calc
    _ ≤ ∑ z ∈ sourceInputPairs D, A ^ 2 * W z := by
      apply Finset.sum_le_sum
      intro z _
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hH z) 2)
        (inv_nonneg.mpr (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    _ ≤ ∑ z ∈ sourceInputPairs U, A ^ 2 * W z :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun z _ _ => by dsimp only [W]; positivity)
    _ = _ := (Finset.mul_sum _ _ _).symm

theorem SolvesOn.exists_uniform_lowMixedRegistrySourceTest_bound_pow {T ν : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ), ∀ t ∈ Ico 0 T, ∀ (K : Finset ℤ) (S : Finset ℕ) (E : Finset WaveVector)
      (hE₀ : (0 : WaveVector) ∉ E), (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) → (∀ l ∈ S, l < N) →
      ∀ (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
      (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
      ∀ (second : Bool) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ), (∀ k l m z, ‖w k l m z‖ ≤ 1) →
      ‖periodicLowMixedRegistrySourceTest S N E hE₀ a ha ha₁ second w
        (velocityFourierCoeff (fun x => u (x, t)))‖ ≤ C * periodicDyadicScale (N : ℤ) ^ 5 := by
  obtain ⟨C, hC, htest⟩ := hu.exists_uniform_cutMixedRegistrySourceTest_bound_pow hν
  exact ⟨C, hC, fun N t ht K S E hE₀ hK hN a ha ha₁ haK second w hw =>
    htest N t ht K S E hE₀ hK hN a ha ha₁ haK second w hw _ Finset.Subset.rfl⟩

/-- Restricting both inputs above the floor keeps the same uniform
    fifth-power estimate on the finite source test. -/
theorem SolvesOn.exists_uniform_highMixedRegistrySourceTest_bound_pow {T ν : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ), ∀ t ∈ Ico 0 T, ∀ (K : Finset ℤ) (S : Finset ℕ) (E : Finset WaveVector)
      (hE₀ : (0 : WaveVector) ∉ E), (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) → (∀ l ∈ S, l < N) →
      ∀ (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
      (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
      ∀ (second : Bool) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ), (∀ k l m z, ‖w k l m z‖ ≤ 1) → ∀ M : ℝ,
      ‖periodicHighMixedRegistrySourceTest M S N E hE₀ a ha ha₁ second w
        (velocityFourierCoeff (fun x => u (x, t)))‖ ≤ C * periodicDyadicScale (N : ℤ) ^ 5 := by
  obtain ⟨C, hC, htest⟩ := hu.exists_uniform_cutMixedRegistrySourceTest_bound_pow hν
  exact ⟨C, hC, fun N t ht K S E hE₀ hK hN a ha ha₁ haK second w hw M =>
      htest N t ht K S E hE₀ hK hN a ha ha₁ haK second w hw _ (Finset.filter_subset _ _)⟩

/-- The common source-test bound for a fixed retained cutoff. -/
theorem SolvesOn.exists_uniform_lowMixedRegistrySourceTest_bound {T ν : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (N : ℕ) :
    ∃ M > (0 : ℝ), ∀ t ∈ Ico 0 T, ∀ (K : Finset ℤ) (S : Finset ℕ) (E : Finset WaveVector)
      (hE₀ : (0 : WaveVector) ∉ E), (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) → (∀ l ∈ S, l < N) →
      ∀ (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
      (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
      ∀ (second : Bool) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ), (∀ k l m z, ‖w k l m z‖ ≤ 1) →
        ‖periodicLowMixedRegistrySourceTest S N E hE₀ a ha ha₁ second w
          (velocityFourierCoeff (fun x => u (x, t)))‖ ≤ M := by
  obtain ⟨C, hC, h⟩ := hu.exists_uniform_lowMixedRegistrySourceTest_bound_pow hν
  exact ⟨C * periodicDyadicScale (N : ℤ) ^ 5, mul_pos hC (pow_pos (periodicDyadicScale_pos _) 5), h N⟩

set_option maxHeartbeats 1200000 in
/-- A finite spatial list bounds the actual integrated mixed work on every
    subinterval of a fixed regular prefix. The same list works for every
    eligible mask and selector. -/
theorem SolvesOn.exists_lowMixedRegistry_work_bound_of_spatial_retention {T ν s ε : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (hs : s < T) (hε : 0 < ε) (N : ℕ) :
    ∃ M > (0 : ℝ), ∃ C > (0 : ℝ), ∃ J : Finset OwnershipSpatialSourceIndex,
      ∀ (K : Finset ℤ) (S : Finset ℕ), (∀ k ∈ S, k < N) →
      ∀ (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E),
      (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) → (∀ k ∈ S, periodicDyadicBandModes (k : ℤ) ⊆ E) →
      ∀ (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
      (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
      ∀ (second : Bool) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ),
      (∀ k l m, Measurable (w k l m)) → (∀ k l m z, ‖w k l m z‖ ≤ 1) →
      ∀ {r q δ : ℝ}, 0 ≤ r → q ∈ Ioc r s → 0 ≤ δ →
      let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
      let f (t : ℝ) := periodicSolenoidalSectionSignal E hE₀ (c t)
      let v (t : ℝ) := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ (c t)
      let G (t : ℝ) := periodicLowMixedRegistrySourceTest S N E hE₀ a ha ha₁ second w (c t)
      (∀ t ∈ Ioc r q, ∀ z ∈ J, ‖⟪G t, physicalSourcePacketAtom z⟫_ℂ‖ ≤ δ) →
      |∫ t in r..q, (periodicDyadicConvectionAnalysisSum S (periodicMixedConvectionSignals (f t) (v t) second) w).re| ≤
        (Real.sqrt (J.card : ℝ) * δ + ε * M) * C * (q - r) := by
  classical
  obtain ⟨M, hM, hTest⟩ := hu.exists_uniform_lowMixedRegistrySourceTest_bound hν N
  let F := normalizedFourierSourceAt hu zero_lt_one 0
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (hu.continuousOn_physicalPeriodicSource hs)
  let C := max 1 C₀
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  let U := annularCutoffModes (4 * periodicDyadicScale (N : ℤ))
  obtain ⟨J, hJ⟩ := exists_ownership_spatial_pairing_bound (sourceInputPairs U) hε
  refine ⟨M, hM, C, hC, J, ?_⟩
  intro K S hN E hE₀ hK hS a ha ha₁ haK second w hw hw₁ r q δ hr hq hδ c f v G hsmall
  let μ := ownershipTimeMeasure r q
  have ht₀ (t : ℝ) (ht : t ∈ Ioc r q) : t ∈ Ico 0 T :=
    ⟨hr.trans ht.1.le, ht.2.trans_lt (hq.2.trans_lt hs)⟩
  have hI : Ioc r q ⊆ Icc 0 s := fun _ ht => ⟨hr.trans ht.1.le, ht.2.trans hq.2⟩
  haveI : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr ((measure_mono hI).trans_lt isCompact_Icc.measure_lt_top).ne
  have hae : ∀ᵐ t ∂μ, t ∈ Ioc r q := ae_restrict_mem measurableSet_Ioc
  have hGcont := continuousOn_periodicLowMixedRegistrySourceTest S N E hE₀ a ha ha₁ second w hw hw₁ c
    (fun n => hu.continuousOn_velocityFourierCoeff hs n)
  have hboundG : ∀ᵐ t ∂μ, ‖G t‖ ≤ M := hae.mono fun t ht =>
    hTest t (ht₀ t ht) K S E hE₀ hK hN a ha ha₁ haK second w hw₁
  have hboundF : ∀ᵐ t ∂μ, ‖F t‖ ≤ C := hae.mono fun t ht =>
    (hC₀ t (hI ht)).trans (le_max_right _ _)
  have hg : MemLp G 2 μ := MemLp.of_bound
    ((hGcont.mono hI).aestronglyMeasurable measurableSet_Ioc) M hboundG
  have hF := hu.memLp_physicalPeriodicSource hr (hq.2.trans_lt hs)
  let G₂ := hg.toLp G
  let F₂ := hF.toLp F
  have hnormG := norm_toLp_annularSource_le hq.1 hM.le hg hboundG
  have hnormF := norm_toLp_annularSource_le hq.1 hC.le hF hboundF
  have hDU := retainedRegistryInputModes_subset_cutoff N E hE₀
  have hsupport : ∀ᵐ t ∂μ, ∀ z ∉ sourceInputPairs U, physicalPeriodicSourceBasis.repr (G₂ t) z = 0 := by
    filter_upwards [hg.coeFn_toLp] with t ht z hz
    rw [show G₂ t = G t from ht]
    apply finitePeriodicSourceTest_one_repr_eq_zero_of_notMem
    intro h
    obtain ⟨h₁, h₂⟩ := mem_sourceInputPairs.mp h
    exact hz (mem_sourceInputPairs.mpr ⟨hDU h₁, hDU h₂⟩)
  have hsmall₂ : ∀ᵐ t ∂μ, ∀ z ∈ J, ‖physicalSourcePacketAnalysis (G₂ t) z‖ ≤ δ := by
    filter_upwards [hg.coeFn_toLp, hae] with t hgt ht z hz
    rw [show G₂ t = G t from hgt, physicalSourcePacketAnalysis_apply, ← inner_conj_symm, Complex.norm_conj]
    exact hsmall t ht z hz
  have hwork : (⟪G₂, F₂⟫_ℂ).re =
      ∫ t in r..q, (periodicDyadicConvectionAnalysisSum S (periodicMixedConvectionSignals (f t) (v t) second) w).re := by
    rw [L2.inner_def]
    change Complex.reCLM (∫ t, ⟪G₂ t, F₂ t⟫_ℂ ∂μ) = _
    rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) G₂ F₂),
      intervalIntegral.integral_of_le hq.1.le]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp, hF.coeFn_toLp, hae] with t hgt hft ht
    rw [show G₂ t = G t from hgt, show F₂ t = F t from hft]
    exact congrArg Complex.re (hu.lowMixedRegistrySourceTest_pairing (ht₀ t ht)
      K S N hN E hE₀ hK hS a ha ha₁ haK second w hw hw₁)
  rw [← hwork]
  calc
    _ ≤ ‖⟪G₂, F₂⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ (Real.sqrt ((J.card : ℝ) * (q - r)) * δ + ε * ‖G₂‖) * ‖F₂‖ :=
      hJ hq.1 hδ G₂ F₂ hsupport hsmall₂
    _ ≤ (Real.sqrt ((J.card : ℝ) * (q - r)) * δ + ε * (M * Real.sqrt (q - r))) *
          (C * Real.sqrt (q - r)) :=
      mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left hnormG hε.le)) hnormF (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ (J.card : ℝ))]
      calc
        _ = (Real.sqrt (J.card : ℝ) * δ + ε * M) * C * Real.sqrt (q - r) ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt (sub_nonneg.mpr hq.1.le)]

set_option maxHeartbeats 1650000 in
/-- On the regular prefix, charged tests with bounded coefficients on the
    marked packet pairs emit interactions outside those pairs. The spatial
    list and the permitted coefficient bound are fixed before the test. -/
theorem SolvesOn.exists_finiteSupportedSource_spatial_packet_registry_excluding_on_inputs {T ν s minimumCharge M : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hs : s < T) (hmin : 0 < minimumCharge) (hM : 0 < M) (U : Finset WaveVector) :
    ∃ J : Finset OwnershipSpatialSourceIndex, ∃ δ > (0 : ℝ),
      ∀ (D₀ D₁ : Finset WaveVector), D₀ ⊆ U → D₁ ⊆ U →
      ∀ pairs : Finset PeriodicSourceIndex, (∀ i ∈ pairs, i.1.1 ∈ D₀ ∧ i.2.1 ∈ D₁) →
      ∀ (marked : Finset OwnershipSpatialSourceIndex), marked ⊆ J →
      ∀ (G : ℝ → PhysicalPeriodicSource), ContinuousOn G (Icc 0 s) →
      ∀ {r q b : ℝ}, 0 ≤ r → q ∈ Ioc r s → minimumCharge ≤ b →
      (∀ t ∈ Ioc r q, ‖G t‖ ≤ M) →
      (∀ t ∈ Ioc r q, ∀ z ∉ pairs, physicalPeriodicSourceBasis.repr (G t) z = 0) →
      (∀ t ∈ Ioc r q, ∀ z ∈ marked, ‖physicalSourcePacketAnalysis (G t) z‖ ≤ δ) →
      b ≤ |∫ t in r..q, (⟪G t, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re| →
      ∃ P : Finset OwnershipInteractionPacketIndex,
        (∀ z ∈ P, z.2 ∈ J ∧ z.2 ∉ marked ∧ (ownershipInputPacketModes z.2.1 ∩ D₀).Nonempty ∧
          (ownershipInputPacketModes z.2.2 ∩ D₁).Nonempty) ∧
        (b / (2 * M * Real.sqrt (q - r))) ^ 2 ≤
          ∑ z ∈ P, ‖∫ t in Ioc r q, ⟪ownershipInteractionPacketAtom (r := r) (s := q) z t,
            normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2 := by
  classical
  let F := normalizedFourierSourceAt hu zero_lt_one 0
  have hFcont : ContinuousOn F (Icc 0 s) := hu.continuousOn_physicalPeriodicSource hs
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hFcont
  let C := max 1 C₀
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  let B := max 0 s
  let ε := minimumCharge / (8 * (M * C * B + 1))
  have hB : 0 ≤ B := le_max_left _ _
  have hden : 0 < M * C * B + 1 := by positivity
  have hε : 0 < ε := div_pos hmin (mul_pos (by norm_num) hden)
  obtain ⟨J, hJ⟩ := exists_finite_ownership_packet_spatial_registry_of_small_excluded_power (sourceInputPairs U) hε
  let δ := minimumCharge / (8 * (Real.sqrt (J.card : ℝ) * C * B + 1))
  have hδden : 0 < 8 * (Real.sqrt (J.card : ℝ) * C * B + 1) := by positivity
  have hδ : 0 < δ := div_pos hmin hδden
  refine ⟨J, δ, hδ, ?_⟩
  intro D₀ D₁ hD₀U hD₁U pairs hpairs marked hmarked G hGcont r q b hr hq hbmin hTest hGsup hsmall hcharge
  let μ := ownershipTimeMeasure r q
  have hI : Ioc r q ⊆ Icc 0 s := fun _ ht => ⟨hr.trans ht.1.le, ht.2.trans hq.2⟩
  haveI : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr ((measure_mono hI).trans_lt isCompact_Icc.measure_lt_top).ne
  have hboundG : ∀ᵐ t ∂μ, ‖G t‖ ≤ M := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (Ioc r q) from measurableSet_Ioc)] with t ht
    exact hTest t ht
  have hboundF : ∀ᵐ t ∂μ, ‖F t‖ ≤ C := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (Ioc r q) from measurableSet_Ioc)] with t ht
    exact (hC₀ t (hI ht)).trans (le_max_right _ _)
  have hg : MemLp G 2 μ := MemLp.of_bound
    ((hGcont.mono hI).aestronglyMeasurable measurableSet_Ioc) M hboundG
  have hF := hu.memLp_physicalPeriodicSource hr (hq.2.trans_lt hs)
  let G₂ := hg.toLp G
  let F₂ := hF.toLp F
  have hnormG : ‖G₂‖ ≤ M * Real.sqrt (q - r) := norm_toLp_annularSource_le hq.1 hM.le hg hboundG
  have hnormF : ‖F₂‖ ≤ C * Real.sqrt (q - r) := norm_toLp_annularSource_le hq.1 hC.le hF hboundF
  have he : ε * ‖G₂‖ * ‖F₂‖ ≤ minimumCharge / 8 := by
    calc
      _ ≤ ε * (M * Real.sqrt (q - r)) * (C * Real.sqrt (q - r)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hnormG hε.le) hnormF (norm_nonneg _) (by positivity)
      _ = ε * (M * C * (q - r)) := by
        calc
          _ = ε * (M * C * Real.sqrt (q - r) ^ 2) := by ring
          _ = _ := by rw [Real.sq_sqrt (sub_nonneg.mpr hq.1.le)]
      _ ≤ ε * (M * C * B + 1) := by
        have hlen : q - r ≤ B := (by linarith only [hr, hq.2] : q - r ≤ s).trans (le_max_right _ _)
        exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hlen (mul_nonneg hM.le hC.le)).trans
          (le_add_of_nonneg_right zero_le_one)) hε.le
      _ = minimumCharge / 8 := by dsimp only [ε]; field_simp [hden.ne']
  have hGIs : Integrable (fun t => ⟪G t, F t⟫_ℂ) μ := by
    refine (L2.integrable_inner (𝕜 := ℂ) G₂ F₂).congr ?_
    filter_upwards [hg.coeFn_toLp, hF.coeFn_toLp] with t hgt hft
    rw [show G₂ t = G t from hgt, show F₂ t = F t from hft]
  have hpair : ⟪G₂, F₂⟫_ℂ = ∫ t in Ioc r q, ⟪G t, F t⟫_ℂ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp, hF.coeFn_toLp] with t hgt hft
    rw [show G₂ t = G t from hgt, show F₂ t = F t from hft]
  have hreal : (∫ t in Ioc r q, ⟪G t, F t⟫_ℂ).re = ∫ t in r..q, (⟪G t, F t⟫_ℂ).re := by
    rw [intervalIntegral.integral_of_le hq.1.le]
    exact (Complex.reCLM.integral_comp_comm hGIs).symm
  have hb : 0 < b := hmin.trans_le hbmin
  have hforce : b ≤ ‖⟪G₂, F₂⟫_ℂ‖ := by
    rw [hpair]
    exact (hcharge.trans_eq (congrArg abs hreal.symm)).trans (Complex.abs_re_le_norm _)
  have hae : ∀ᵐ t ∂μ, t ∈ Ioc r q := ae_restrict_mem measurableSet_Ioc
  have hsupport : ∀ᵐ t ∂μ, ∀ z ∉ sourceInputPairs U, physicalPeriodicSourceBasis.repr (G₂ t) z = 0 := by
    filter_upwards [hg.coeFn_toLp, hae] with t ht htt z hz
    rw [show G₂ t = G t from ht]
    apply hGsup t htt z
    intro hd
    obtain ⟨h₁, h₂⟩ := hpairs z hd
    exact hz (mem_sourceInputPairs.mpr ⟨hD₀U h₁, hD₁U h₂⟩)
  let meetsInputs (z : OwnershipSpatialSourceIndex) :=
    (ownershipInputPacketModes z.1 ∩ D₀).Nonempty ∧ (ownershipInputPacketModes z.2 ∩ D₁).Nonempty
  let A : Set OwnershipSpatialSourceIndex := {z | z ∉ marked ∧ meetsInputs z}
  have hzero (z : OwnershipInteractionPacketIndex) (hz : ¬meetsInputs z.2) : ownershipInteractionPacketAnalysis hq.1 G₂ z = 0 := by
    rw [ownershipInteractionPacketAnalysis_apply hq.1, L2.inner_def]
    refine (integral_congr_ae ?_).trans (show (∫ _ : ℝ, (0 : ℂ) ∂μ) = 0 by simp)
    filter_upwards [hg.coeFn_toLp, ownershipInteractionPacketAtom_ae (r := r) (s := q) z, hae] with t ht hAtom htt
    rw [hAtom, show G₂ t = G t from ht, inner_smul_left]
    have hzero : ⟪physicalSourcePacketAtom z.2, G t⟫_ℂ = 0 :=
      inner_physicalSourcePacketAtom_eq_zero_of_disjoint_input_support D₀ D₁ pairs hpairs (G t) (hGsup t htt) z.2 hz
    rw [hzero, mul_zero]
  let η := δ * Real.sqrt ((marked.card : ℝ) * (q - r))
  have hη : 0 ≤ η := mul_nonneg hδ.le (Real.sqrt_nonneg _)
  have hμ : μ.real univ = q - r := by
    change (volume.restrict (Ioc r q)).real univ = q - r
    rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hq.1.le)]
  have hmarkedMass : (∫ t, ∑ j ∈ marked, ‖physicalSourcePacketAnalysis (G₂ t) j‖ ^ 2 ∂μ) ≤ η ^ 2 := by
    calc
      _ ≤ ∫ _ : ℝ, (marked.card : ℝ) * δ ^ 2 ∂μ := by
        apply integral_mono_of_nonneg (ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (integrable_const _)
        filter_upwards [hg.coeFn_toLp, hae] with t ht htt
        rw [show G₂ t = G t from ht, ← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun j hj => pow_le_pow_left₀ (norm_nonneg _) (hsmall t htt j hj) 2
      _ = _ := by
        rw [integral_const, hμ, smul_eq_mul]
        unfold η
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hq.1.le))]
        ring
  have hdiscarded (Q : Finset OwnershipInteractionPacketIndex) (hQ : ∀ z ∈ Q, z.2 ∉ A) :
      ∑ z ∈ Q, ‖ownershipInteractionPacketAnalysis hq.1 G₂ z‖ ^ 2 ≤ η ^ 2 := by
    let Qmarked := Q.filter (fun z => z.2 ∈ marked)
    have heq : (∑ z ∈ Qmarked, ‖ownershipInteractionPacketAnalysis hq.1 G₂ z‖ ^ 2) =
        ∑ z ∈ Q, ‖ownershipInteractionPacketAnalysis hq.1 G₂ z‖ ^ 2 := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro z hz hn
      have hnot : z.2 ∉ marked := fun hm => hn (Finset.mem_filter.mpr ⟨hz, hm⟩)
      simp [hzero z (fun hm => hQ z hz ⟨hnot, hm⟩)]
    rw [← heq]
    exact (sum_selected_ownership_analysis_sq_le_spatial hq.1 G₂ Qmarked marked
      (fun z hz => (Finset.mem_filter.mp hz).2)).trans hmarkedMass
  have hηerr : η * ‖F₂‖ ≤ minimumCharge / 8 := by
    have hCard : (marked.card : ℝ) ≤ J.card := by exact_mod_cast Finset.card_le_card hmarked
    have hlen : q - r ≤ B := (by linarith only [hr, hq.2] : q - r ≤ s).trans (le_max_right _ _)
    calc
      _ ≤ η * (C * Real.sqrt (q - r)) := mul_le_mul_of_nonneg_left hnormF hη
      _ = δ * (Real.sqrt (marked.card : ℝ) * C) * (q - r) := by
        dsimp only [η]
        rw [Real.sqrt_mul (Nat.cast_nonneg _)]
        calc
          _ = δ * (Real.sqrt (marked.card : ℝ) * C) * Real.sqrt (q - r) ^ 2 := by ring
          _ = _ := by rw [Real.sq_sqrt (sub_nonneg.mpr hq.1.le)]
      _ ≤ δ * (Real.sqrt (J.card : ℝ) * C * B + 1) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((mul_le_mul (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hCard) hC.le) hlen
            (sub_nonneg.mpr hq.1.le) (by positivity)).trans (le_add_of_nonneg_right zero_le_one)) hδ.le
      _ = _ := by dsimp only [δ]; field_simp [hδden.ne']
  have herror : ε * ‖G₂‖ * ‖F₂‖ + η * ‖F₂‖ ≤ b / 4 := by
    linarith only [he, hηerr, hbmin]
  obtain ⟨P, hP, hsum⟩ := hJ hq.1 G₂ F₂ hsupport A η hη hdiscarded hb hforce herror
  refine ⟨P, hP, ?_⟩
  have hlen := Real.sqrt_pos.mpr (sub_pos.mpr hq.1)
  have hmul : (M * Real.sqrt (q - r)) ^ 2 * (b / (2 * M * Real.sqrt (q - r))) ^ 2 = (b / 2) ^ 2 := by
    field_simp [hM.ne', hlen.ne']
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (mul_pos hM hlen))
  rw [hmul]
  have hcoeff (z : OwnershipInteractionPacketIndex) :
      ownershipInteractionPacketAnalysis hq.1 F₂ z =
        ∫ t in Ioc r q, ⟪ownershipInteractionPacketAtom (r := r) (s := q) z t, F t⟫_ℂ := by
    rw [ownershipInteractionPacketAnalysis_apply hq.1, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hF.coeFn_toLp] with t ht
    rw [show F₂ t = F t from ht]
  calc
    _ ≤ (M * Real.sqrt (q - r)) ^ 2 * ∑ z ∈ P, ‖ownershipInteractionPacketAnalysis hq.1 F₂ z‖ ^ 2 :=
      hsum.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnormG 2)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    _ = _ := congrArg (fun x : ℝ => (M * Real.sqrt (q - r)) ^ 2 * x)
      (Finset.sum_congr rfl (fun z _ => congrArg (fun x : ℂ => ‖x‖ ^ 2) (hcoeff z)))

/-- Specialize the two input restrictions to the same Fourier section. -/
theorem SolvesOn.exists_finiteSupportedSource_spatial_packet_registry_excluding {T ν s minimumCharge M : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hs : s < T) (hmin : 0 < minimumCharge) (hM : 0 < M) (U : Finset WaveVector) :
    ∃ J : Finset OwnershipSpatialSourceIndex, ∃ δ > (0 : ℝ), ∀ (D : Finset WaveVector), D ⊆ U →
      ∀ (marked : Finset OwnershipSpatialSourceIndex), marked ⊆ J →
      ∀ (G : ℝ → PhysicalPeriodicSource), ContinuousOn G (Icc 0 s) →
      ∀ {r q b : ℝ}, 0 ≤ r → q ∈ Ioc r s → minimumCharge ≤ b →
      (∀ t ∈ Ioc r q, ‖G t‖ ≤ M) →
      (∀ t ∈ Ioc r q, ∀ z ∉ sourceInputPairs D, physicalPeriodicSourceBasis.repr (G t) z = 0) →
      (∀ t ∈ Ioc r q, ∀ z ∈ marked, ‖physicalSourcePacketAnalysis (G t) z‖ ≤ δ) →
      b ≤ |∫ t in r..q, (⟪G t, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re| →
      ∃ P : Finset OwnershipInteractionPacketIndex,
        (∀ z ∈ P, z.2 ∈ J ∧ z.2 ∉ marked ∧ (ownershipInputPacketModes z.2.1 ∩ D).Nonempty ∧
          (ownershipInputPacketModes z.2.2 ∩ D).Nonempty) ∧
        (b / (2 * M * Real.sqrt (q - r))) ^ 2 ≤
          ∑ z ∈ P, ‖∫ t in Ioc r q, ⟪ownershipInteractionPacketAtom (r := r) (s := q) z t,
            normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2 := by
  obtain ⟨J, δ, hδ, hfind⟩ := hu.exists_finiteSupportedSource_spatial_packet_registry_excluding_on_inputs hs hmin hM U
  exact ⟨J, δ, hδ, fun D hDU => hfind D D hDU hDU (sourceInputPairs D) (fun _ hi => mem_sourceInputPairs.mp hi)⟩

set_option maxHeartbeats 1250000 in
/-- A common Fourier support and norm bound give a spatial packet list for
    every charged test on the regular prefix. The actual smaller support
    is preserved in each emitted interaction. -/
theorem SolvesOn.exists_finiteSupportedSource_spatial_packet_registry {T ν s minimumCharge M : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hs : s < T) (hmin : 0 < minimumCharge) (hM : 0 < M) (U : Finset WaveVector) :
    ∃ J : Finset OwnershipSpatialSourceIndex, ∀ (D : Finset WaveVector), D ⊆ U →
      ∀ (G : ℝ → PhysicalPeriodicSource), ContinuousOn G (Icc 0 s) →
      ∀ {r q b : ℝ}, 0 ≤ r → q ∈ Ioc r s → minimumCharge ≤ b →
      (∀ t ∈ Ioc r q, ‖G t‖ ≤ M) →
      (∀ t ∈ Ioc r q, ∀ z ∉ sourceInputPairs D, physicalPeriodicSourceBasis.repr (G t) z = 0) →
      b ≤ |∫ t in r..q, (⟪G t, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re| →
      ∃ P : Finset OwnershipInteractionPacketIndex,
        (∀ z ∈ P, z.2 ∈ J ∧ (ownershipInputPacketModes z.2.1 ∩ D).Nonempty ∧
          (ownershipInputPacketModes z.2.2 ∩ D).Nonempty) ∧
        (b / (2 * M * Real.sqrt (q - r))) ^ 2 ≤
          ∑ z ∈ P, ‖∫ t in Ioc r q, ⟪ownershipInteractionPacketAtom (r := r) (s := q) z t,
            normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2 := by
  obtain ⟨J, δ, hδ, hfind⟩ := hu.exists_finiteSupportedSource_spatial_packet_registry_excluding hs hmin hM U
  refine ⟨J, ?_⟩
  intro D hDU G hGcont r q b hr hq hbmin hTest hGsup hcharge
  obtain ⟨P, hP, hmass⟩ :=
    hfind D hDU ∅ (Finset.empty_subset _) G hGcont hr hq hbmin hTest hGsup (by simp) hcharge
  exact ⟨P, fun z hz => ⟨(hP z hz).1, (hP z hz).2.2⟩, hmass⟩

set_option maxHeartbeats 1250000 in
/-- One finite list of spatial packet pairs works for every retained
    mixed test of at least the prescribed charge on a regular prefix.
    The test may use any bounded selector and any static hull with the
    stated shell cutoff. Its emitted packets retain their actual two-input
    Fourier support and may use arbitrary Haar time labels. -/
theorem SolvesOn.exists_lowMixedRegistry_spatial_packet_registry {T ν s minimumCharge : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (hs : s < T) (hmin : 0 < minimumCharge) (N : ℕ) :
    ∃ M > (0 : ℝ), ∃ J : Finset OwnershipSpatialSourceIndex,
      ∀ (K : Finset ℤ) (S : Finset ℕ), (∀ k ∈ S, k < N) →
      ∀ (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E),
      (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) → (∀ k ∈ S, periodicDyadicBandModes (k : ℤ) ⊆ E) →
      ∀ (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
      (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
      ∀ (second : Bool) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ),
      (∀ k l m, Measurable (w k l m)) → (∀ k l m z, ‖w k l m z‖ ≤ 1) →
      ∀ {r q b : ℝ}, 0 ≤ r → q ∈ Ioc r s → minimumCharge ≤ b →
      let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
      let f (t : ℝ) := periodicSolenoidalSectionSignal E hE₀ (c t)
      let v (t : ℝ) := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ (c t)
      let work (t : ℝ) := (periodicDyadicConvectionAnalysisSum S (periodicMixedConvectionSignals (f t) (v t) second) w).re
      b ≤ |∫ t in r..q, work t| →
      let D := retainedRegistryInputModes N E
      ∃ P : Finset OwnershipInteractionPacketIndex,
        (∀ z ∈ P, z.2 ∈ J ∧ (ownershipInputPacketModes z.2.1 ∩ D).Nonempty ∧
          (ownershipInputPacketModes z.2.2 ∩ D).Nonempty) ∧
        (b / (2 * M * Real.sqrt (q - r))) ^ 2 ≤
          ∑ z ∈ P, ‖∫ t in Ioc r q, ⟪ownershipInteractionPacketAtom (r := r) (s := q) z t,
            normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2 := by
  obtain ⟨M, hM, hTest⟩ := hu.exists_uniform_lowMixedRegistrySourceTest_bound hν N
  let U := annularCutoffModes (4 * periodicDyadicScale (N : ℤ))
  obtain ⟨J, hJ⟩ := hu.exists_finiteSupportedSource_spatial_packet_registry hs hmin hM U
  refine ⟨M, hM, J, ?_⟩
  intro K S hN E hE₀ hK hS a ha ha₁ haK second w hw hw₁ r q b hr hq hbmin c f v work hcharge D
  let G (t : ℝ) := periodicLowMixedRegistrySourceTest S N E hE₀ a ha ha₁ second w (c t)
  have hGcont := continuousOn_periodicLowMixedRegistrySourceTest S N E hE₀ a ha ha₁ second w hw hw₁ c
    (fun n => hu.continuousOn_velocityFourierCoeff hs n)
  refine hJ D (retainedRegistryInputModes_subset_cutoff N E hE₀) G hGcont hr hq hbmin ?_ ?_ ?_
  · intro t ht
    exact hTest t ⟨hr.trans ht.1.le, ht.2.trans_lt (hq.2.trans_lt hs)⟩ K S E hE₀ hK hN a ha ha₁ haK second w hw₁
  · intro t _ z hz
    exact finitePeriodicSourceTest_one_repr_eq_zero_of_notMem _ _ z hz
  · refine hcharge.trans_eq (congrArg abs (intervalIntegral.integral_congr fun t ht => ?_))
    have ht' : t ∈ Icc r q := by simpa only [uIcc_of_le hq.1.le] using ht
    exact (congrArg Complex.re (hu.lowMixedRegistrySourceTest_pairing
      ⟨hr.trans ht'.1, ht'.2.trans_lt (hq.2.trans_lt hs)⟩ K S N hN E hE₀ hK hS a ha ha₁ haK second w hw hw₁)).symm

end NavierStokes
