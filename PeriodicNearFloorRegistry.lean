import PeriodicFloorResidualRetention
import PeriodicFloorHullRetention

/-!
# Input records for near-floor output crossings

The near-floor remainder has two input slots. One is below the floor.
The Fourier support of the other is fixed by the output shell separation
and the bands shared by the input and its localized residual.
-/

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

local notation "Phase" => PeriodicFramePhase
local notation "PacketPoint" => PacketTorus × WaveVector
local notation "PacketTriple" => PacketPoint × PacketPoint × PacketPoint

set_option maxHeartbeats 1000000 in
private theorem periodicSectionSourceKernel_floor_nearOutput_eq_zero
    (M : ℝ) (hM : 0 ≤ M) (K : Finset ℤ) (S : Finset ℕ)
    (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (haK : ∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0)
    (v : Fin 3 → PeriodicMeanZeroL2) (second : Bool) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ)
    (hw : ∀ k l m z, ‖w k l m z‖ ≤ 1)
    (hnear : ∀ k ∈ S, ∀ l ∈ S, ∀ m ∈ S, 64 * M ≤ (2 : ℝ) ^ m → ∀ z, w k l m z = 0)
    (z : PeriodicSourceIndex)
    (hlo : frequencyMagnitude (if second then z.1 else z.2).1 ≤ M)
    (hhi : 4096 * M < frequencyMagnitude (if second then z.2 else z.1).1) :
    let F := periodicSolenoidalSectionLinear E hE₀
    let R := F - periodicLocalizedSectionLinear E hE₀ a ha ha₁
    (if second then periodicSectionSourceKernel S F R v w else periodicSectionSourceKernel S R F v w) z = 0 := by
  classical
  intro F R
  let mode (i : WaveVector × Fin 3) (n : WaveVector) : ComplexVelocity := if n = i.1 then Pi.single i.2 1 else 0
  let lo := mode (if second then z.1 else z.2)
  let hi := mode (if second then z.2 else z.1)
  have hloZero (n : WaveVector) (hn : M < frequencyMagnitude n) : lo n = 0 := by
    have hne : n ≠ (if second then z.1 else z.2).1 := by
      intro h
      rw [h] at hn
      exact hn.not_ge hlo
    simp only [lo, mode, if_neg hne]
  have hhiZero (n : WaveVector) (hn : frequencyMagnitude n ≤ 4 * (1024 * M)) : hi n = 0 := by
    have hne : n ≠ (if second then z.2 else z.1).1 := by
      intro h
      rw [h] at hn
      linarith only [hn, hhi]
    simp only [hi, mode, if_neg hne]
  have hf (i : Fin 3) (n : WaveVector) (hn : M < frequencyMagnitude n) :
      UnitAddTorus.mFourierCoeff (F lo i : PeriodicSignalL2) n = 0 := by
    change UnitAddTorus.mFourierCoeff (periodicModeSynthesis E (fun m => lerayMode m (lo m) i)) n = 0
    simp [mFourierCoeff_periodicModeSynthesis, hloZero n hn, lerayMode_zero]
  have hg (i : Fin 3) (n : WaveVector) (hn : frequencyMagnitude n ≤ 1024 * M) :
      UnitAddTorus.mFourierCoeff (R hi i : PeriodicSignalL2) n = 0 := by
    have hfree : UnitAddTorus.mFourierCoeff (F hi i : PeriodicSignalL2) n = 0 := by
      change UnitAddTorus.mFourierCoeff (periodicModeSynthesis E (fun m => lerayMode m (hi m) i)) n = 0
      exact (mFourierCoeff_periodicModeSynthesis E _ n).trans (by
        simp [hhiZero n (by linarith only [hn, hM]), lerayMode_zero])
    have hmask := localizedSection_coeff_eq_zero_below_input_cutoff K E hE₀ (1024 * M) a ha ha₁ haK hi hhiZero i n hn
    have hR : R hi = F hi - periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ hi := by
      rw [show R hi = F hi - periodicLocalizedSectionLinear E hE₀ a ha ha₁ hi from rfl,
        periodicLocalizedSectionLinear_apply]
    rw [hR, Pi.sub_apply, Submodule.coe_sub]
    change UnitAddTorus.mFourierCoeff
      ((F hi i : PeriodicSignalL2) - (periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ hi i : PeriodicSignalL2)) n = 0
    rw [mFourierCoeff_eq_inner_basis, inner_sub_right, ← mFourierCoeff_eq_inner_basis, ← mFourierCoeff_eq_inner_basis,
      hfree, hmask, sub_zero]
  have h := periodicDyadicConvectionAnalysisSum_near_output_eq_zero_of_high_input S M hM
    (F lo) (R hi) v hf hg second w hw hnear
  cases second
  · change periodicDyadicConvectionAnalysisSum S ![R hi, F lo, v] w = 0
    exact h
  · change periodicDyadicConvectionAnalysisSum S ![F lo, R hi, v] w = 0
    exact h

private theorem finitePeriodicSourceTest_one_repr_eq_zero_of_kernel_zero (J : Finset PeriodicSourceIndex)
    (H : PeriodicSourceIndex → ℂ) (z : PeriodicSourceIndex) (hH : z ∈ J → H z = 0) :
    physicalPeriodicSourceBasis.repr (finitePeriodicSourceTest 1 J H) z = 0 := by
  classical
  rw [finitePeriodicSourceTest_one_eq_sum, map_sum, lp.coeFn_sum, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i hi
  by_cases h : z = i
  · subst i
    change physicalPeriodicSourceBasis.repr
      (((starRingEnd ℂ) (H z) / ((frequencyMagnitude z.1.1 : ℂ) * (frequencyMagnitude z.2.1 : ℂ))) •
        physicalPeriodicSourceBasis z) z = 0
    simp only [hH hi, map_zero, zero_div, zero_smul]
    rfl
  · simp [HilbertBasis.repr_self, lp.coeFn_single, h]

set_option maxHeartbeats 1200000 in
/-- The actual near-output source test has both inputs in the retained
    section cut through `4096 * M`, regardless of the upper shell cutoff
    used to construct that section. -/
theorem periodicFloorNearOutputSourceTest_repr_eq_zero_of_notMem
    (M : ℝ) (hM : 0 ≤ M) (K : Finset ℤ) (S : Finset ℕ) (N : ℕ)
    (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (haK : ∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0)
    (core : Set Phase) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw₁ : ∀ k l m z, ‖w k l m z‖ ≤ 1)
    (c : WaveVector → ComplexVelocity) (z : PeriodicSourceIndex)
    (hz : z ∉ sourceInputPairs ((retainedRegistryInputModes N E).filter (fun n => frequencyMagnitude n ≤ 4096 * M))) :
    physicalPeriodicSourceBasis.repr
      (periodicFloorRemainderSourceTest M S N E hE₀ a ha ha₁ core (periodicFloorNearOutputSelector M w) c) z = 0 := by
  classical
  let D := retainedRegistryInputModes N E
  let U := D.filter fun n => frequencyMagnitude n ≤ 4096 * M
  let Dl := D.filter fun n => frequencyMagnitude n ≤ M
  let Dh := D.filter fun n => M < frequencyMagnitude n
  let Al := Dl.product (Finset.univ : Finset (Fin 3))
  let Ah := Dh.product (Finset.univ : Finset (Fin 3))
  let d (n : WaveVector) := if n ∈ D then c n else 0
  let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
  let F := periodicSolenoidalSectionLinear E hE₀
  let R := F - periodicLocalizedSectionLinear E hE₀ a ha ha₁
  let wn := periodicFloorNearOutputSelector M w
  let cut₁ (k l m : ℕ) := ({z : PacketTriple | ((l : ℤ), z.2.1) ∈ core}ᶜ).indicator (wn k l m)
  let cut₀ (k l m : ℕ) := ({z : PacketTriple | ((k : ℤ), z.1) ∈ core}ᶜ).indicator (wn k l m)
  have hnearNorm (B : Set PacketTriple) (k l m : ℕ) (p : PacketTriple) : ‖B.indicator (wn k l m) p‖ ≤ 1 := by
    rw [Set.indicator_apply]
    by_cases h : (2 : ℝ) ^ m < 64 * M <;> split <;> simp [wn, periodicFloorNearOutputSelector, h, hw₁]
  have hnearZero (B : Set PacketTriple) (k l m : ℕ) (hm : 64 * M ≤ (2 : ℝ) ^ m) (p : PacketTriple) :
      B.indicator (wn k l m) p = 0 := by
    rw [Set.indicator_apply]
    split <;> simp [wn, periodicFloorNearOutputSelector, not_lt_of_ge hm]
  have hlow (x : WaveVector × Fin 3) (hx : x ∈ Al) : x.1 ∈ U ∧ frequencyMagnitude x.1 ≤ M := by
    obtain ⟨hxD, hxM⟩ := Finset.mem_filter.mp (Finset.mem_product.mp hx).1
    exact ⟨Finset.mem_filter.mpr ⟨hxD, hxM.trans (by linarith only [hM])⟩, hxM⟩
  have hLL : physicalPeriodicSourceBasis.repr
      (finitePeriodicSourceTest 1 (Al.product Al) (periodicSectionSourceKernel S F F v wn)) z = 0 := by
    apply finitePeriodicSourceTest_one_repr_eq_zero_of_notMem
    intro h
    obtain ⟨hl, hr⟩ := Finset.mem_product.mp h
    exact hz (mem_sourceInputPairs.mpr ⟨(hlow z.1 hl).1, (hlow z.2 hr).1⟩)
  have hLH : physicalPeriodicSourceBasis.repr
      (finitePeriodicSourceTest 1 (Al.product Ah) (periodicSectionSourceKernel S F R v cut₁)) z = 0 := by
    apply finitePeriodicSourceTest_one_repr_eq_zero_of_kernel_zero
    intro h
    obtain ⟨hl, hr⟩ := Finset.mem_product.mp h
    have hrD : z.2.1 ∈ D := (Finset.mem_filter.mp (Finset.mem_product.mp hr).1).1
    have hhi : 4096 * M < frequencyMagnitude z.2.1 :=
      lt_of_not_ge fun hle => hz (mem_sourceInputPairs.mpr ⟨(hlow z.1 hl).1, Finset.mem_filter.mpr ⟨hrD, hle⟩⟩)
    exact periodicSectionSourceKernel_floor_nearOutput_eq_zero M hM K S E hE₀ a ha ha₁ haK v true cut₁
      (fun k l m p => hnearNorm _ k l m p) (fun k _ l _ m _ hm p => hnearZero _ k l m hm p)
      z (hlow z.1 hl).2 hhi
  have hHL : physicalPeriodicSourceBasis.repr
      (finitePeriodicSourceTest 1 (Ah.product Al) (periodicSectionSourceKernel S R F v cut₀)) z = 0 := by
    apply finitePeriodicSourceTest_one_repr_eq_zero_of_kernel_zero
    intro h
    obtain ⟨hl, hr⟩ := Finset.mem_product.mp h
    have hlD : z.1.1 ∈ D := (Finset.mem_filter.mp (Finset.mem_product.mp hl).1).1
    have hhi : 4096 * M < frequencyMagnitude z.1.1 :=
      lt_of_not_ge fun hle => hz (mem_sourceInputPairs.mpr ⟨Finset.mem_filter.mpr ⟨hlD, hle⟩, (hlow z.2 hr).1⟩)
    exact periodicSectionSourceKernel_floor_nearOutput_eq_zero M hM K S E hE₀ a ha ha₁ haK v false cut₀
      (fun k l m p => hnearNorm _ k l m p) (fun k _ l _ m _ hm p => hnearZero _ k l m hm p)
      z (hlow z.2 hr).2 hhi
  change physicalPeriodicSourceBasis.repr
    (finitePeriodicSourceTest 1 (Al.product Al) (periodicSectionSourceKernel S F F v wn) +
      finitePeriodicSourceTest 1 (Al.product Ah) (periodicSectionSourceKernel S F R v cut₁) +
      finitePeriodicSourceTest 1 (Ah.product Al) (periodicSectionSourceKernel S R F v cut₀)) z = 0
  simp only [map_add, lp.coeFn_add, Pi.add_apply, hLL, hLH, hHL, add_zero]

set_option maxHeartbeats 1300000 in
/-- The near-output input records can be fixed before the hull is chosen.
    Both inputs of a recovered packet meet the finite floor band. -/
theorem SolvesOn.exists_floorNearOutput_input_crossing_registry {T ν r s minimumCharge M : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (hr : 0 ≤ r) (hrs : r < s) (hs : s < T) (hmin : 0 < minimumCharge)
    (hM : 0 ≤ M) (N : ℕ) :
    ∃ frontier > (0 : ℝ), ∃ J : Finset OwnershipSpatialSourceIndex,
      let U := ownershipRegistryInputLabels J
      ∃ records : Finset (Finset OwnershipInputPacketIndex × ℝ), records.card ≤ 2 ^ U.card ∧
        (∀ x ∈ records, x.1 ⊆ U ∧ x.2 ∈ Ioc r s ∧ hu.ownershipInputClusterPower x.1 x.2 = frontier ∧
          ∀ t ∈ Ico r x.2, hu.ownershipInputClusterPower x.1 t < frontier) ∧
        ∀ (K : Finset ℤ) (S : Finset ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E),
        (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) → (∀ k ∈ S, k ≤ N) →
        ∀ (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
        (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
        ∀ (core : Set Phase), MeasurableSet core → ∀ (w : ℕ → ℕ → ℕ → PacketTriple → ℂ),
        (∀ k l m, Measurable (w k l m)) → (∀ k l m z, ‖w k l m z‖ ≤ 1) →
        ∀ {q b : ℝ}, q ∈ Ioc r s → minimumCharge ≤ b →
        let D := (retainedRegistryInputModes N E).filter (fun n => frequencyMagnitude n ≤ 4096 * M)
        let G (t : ℝ) := periodicFloorRemainderSourceTest M S N E hE₀ a ha ha₁ core
          (periodicFloorNearOutputSelector M w) (velocityFourierCoeff (fun x => u (x, t)))
        b ≤ |∫ t in r..q, (⟪G t, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re| →
        ∃ P ⊆ U, P.Nonempty ∧ (∀ z ∈ P, (ownershipInputPacketModes z ∩ D).Nonempty) ∧
          (frontier ≤ hu.ownershipInputClusterPower P r ∨ ∃ t ∈ Ioo r q, (P, t) ∈ records) := by
  obtain ⟨B, hB, htest⟩ := hu.exists_uniform_floorRemainderSourceTest_bound hν N
  let modes := annularCutoffModes (4096 * M)
  obtain ⟨J, hJ⟩ := hu.exists_finiteSupportedSource_spatial_packet_registry hs hmin hB modes
  obtain ⟨frontier, hfrontier, records, hcard, hrec, hfind⟩ :=
    hu.exists_registry_input_crossing_records_of_spatial_packets hr hrs hs hmin hB J
  refine ⟨frontier, hfrontier, J, records, hcard, hrec, ?_⟩
  intro K S E hE₀ hK hS a ha ha₁ haK core hcore w hw hw₁ q b hq hbmin D G hcharge
  let wn := periodicFloorNearOutputSelector M w
  have hwMeas (k l m : ℕ) : Measurable (wn k l m) := by
    change Measurable (fun z => if (2 : ℝ) ^ m < 64 * M then w k l m z else 0)
    by_cases h : (2 : ℝ) ^ m < 64 * M <;> simp [h, hw]
  have hwBound (k l m : ℕ) (z : PacketTriple) : ‖wn k l m z‖ ≤ 1 := by
    by_cases h : (2 : ℝ) ^ m < 64 * M <;> simp [wn, periodicFloorNearOutputSelector, h, hw₁]
  have hD : D ⊆ modes := by
    intro n hn
    obtain ⟨hnD, hnM⟩ := Finset.mem_filter.mp hn
    exact mem_annularCutoffModes.mpr ⟨fun h => hE₀ (Finset.filter_subset _ _ (h ▸ hnD)), hnM⟩
  have hG := continuousOn_periodicFloorRemainderSourceTest M S N E hE₀ a ha ha₁ core hcore wn hwMeas hwBound
    (fun t => velocityFourierCoeff (fun x => u (x, t))) (hu.continuousOn_velocityFourierCoeff hs)
  obtain ⟨P, hP, hmass⟩ := hJ D hD G hG hr hq hbmin
    (fun t ht => htest t ⟨hr.trans ht.1.le, ht.2.trans_lt (hq.2.trans_lt hs)⟩
      M K S E hE₀ hK hS a ha ha₁ haK core wn hwBound)
    (fun t _ z hz => periodicFloorNearOutputSourceTest_repr_eq_zero_of_notMem M hM K S N E hE₀ a ha ha₁ haK
      core w hw₁ (velocityFourierCoeff (fun x => u (x, t))) z hz) hcharge
  obtain ⟨Q, hQU, hsupport, hhit⟩ := hfind D hq hbmin P hP hmass
  refine ⟨Q, hQU, ?_, hsupport, hhit⟩
  by_contra! hne
  rw [hne] at hhit
  rcases hhit with hreset | ⟨t, _, ht⟩
  · have h := hfrontier.trans_le hreset
    simp [SolvesOn.ownershipInputClusterPower] at h
  · have h := hfrontier.trans_eq (hrec (∅, t) ht).2.2.1.symm
    simp [SolvesOn.ownershipInputClusterPower] at h

set_option maxHeartbeats 1150000 in
/-- After the far-output tolerance has been met, the first charged
    remainder produces a floor-band cluster from the preassigned
    records. Its input time precedes the remainder crossing, with the
    reset carrying any cluster already above its frontier there. -/
theorem SolvesOn.exists_floorNearOutput_record_of_terminal_excess {ι : Type*} {T ν r s minimumCharge M : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (hr : 0 ≤ r) (hrs : r < s) (hs : s < T) (hmin : 0 < minimumCharge)
    (hM : 0 ≤ M) (N : ℕ) :
    ∃ frontier > (0 : ℝ), ∃ J : Finset OwnershipSpatialSourceIndex,
      let U := ownershipRegistryInputLabels J
      ∃ records : Finset (Finset OwnershipInputPacketIndex × ℝ), records.card ≤ 2 ^ U.card ∧
        (∀ x ∈ records, x.1 ⊆ U ∧ x.2 ∈ Ioc r s ∧ hu.ownershipInputClusterPower x.1 x.2 = frontier ∧
          ∀ t ∈ Ico r x.2, hu.ownershipInputClusterPower x.1 t < frontier) ∧
        ∀ (K : Finset ℤ) (S : Finset ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E),
        (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) → (∀ k ∈ S, k ≤ N) →
        ∀ (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
        (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
        ∀ (core : Set Phase), MeasurableSet core →
        ∀ (cells : Finset ι) (w : ι → ℕ → ℕ → ℕ → PacketTriple → ℂ),
        (∀ i ∈ cells, ∀ k l m, Measurable (w i k l m)) → (∀ i ∈ cells, ∀ k l m z, ‖w i k l m z‖ ≤ 1) →
        ∀ τ : ι → ℝ, (∀ i ∈ cells, 2 * minimumCharge ≤ τ i) →
        ∀ {stop : ℝ}, stop ∈ Ioc r s →
        let run (selector : ℕ → ℕ → ℕ → PacketTriple → ℂ) (q : ℝ) := ∫ t in r..q,
          (⟪periodicFloorRemainderSourceTest M S N E hE₀ a ha ha₁ core selector
            (velocityFourierCoeff (fun x => u (x, t))), normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re
        (∀ i ∈ cells, ∀ q ∈ Ioc r stop, |run (periodicFloorFarOutputSelector M (w i)) q| < minimumCharge) →
        (∑ i ∈ cells, τ i) < |∑ i ∈ cells, run (w i) stop| →
        let D := (retainedRegistryInputModes N E).filter (fun n => frequencyMagnitude n ≤ 4096 * M)
        ∃ i ∈ cells, ∃ q ∈ Ioo r stop, |run (w i) q| = τ i ∧
          (∀ j ∈ cells, ∀ t ∈ Ico r q, |run (w j) t| < τ j) ∧
          ∃ P ⊆ U, P.Nonempty ∧ (∀ z ∈ P, (ownershipInputPacketModes z ∩ D).Nonempty) ∧
            (frontier ≤ hu.ownershipInputClusterPower P r ∨ ∃ t ∈ Ioo r q, (P, t) ∈ records) := by
  obtain ⟨frontier, hfrontier, J, records, hcard, hrec, hinput⟩ :=
    hu.exists_floorNearOutput_input_crossing_registry hν hr hrs hs hmin hM N
  refine ⟨frontier, hfrontier, J, records, hcard, hrec, ?_⟩
  intro K S E hE₀ hK hS a ha ha₁ haK core hcore cells w hw hw₁ τ hτ stop hstop run hfar hexcess D
  have hbad : ∃ i ∈ cells, τ i < |run (w i) stop| := by
    by_contra! h
    exact hexcess.not_ge ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h))
  obtain ⟨i, hi, q, hq, hhit, hfirst, hnear⟩ := hu.exists_first_floorRemainder_crossing_with_near_charge
    hr hstop.1.le (hstop.2.trans_lt hs) S N E hE₀ a ha ha₁ core hcore cells w hw hw₁ τ
    (fun j hj => (show 0 < 2 * minimumCharge by positivity).trans_le (hτ j hj)) hfar hbad
  have hcharge : minimumCharge ≤ |run (periodicFloorNearOutputSelector M (w i)) q| := by
    linarith only [hnear, hτ i hi]
  refine ⟨i, hi, q, hq, hhit, hfirst, ?_⟩
  exact hinput K S E hE₀ hK hS a ha ha₁ haK core hcore (w i) (hw i hi) (hw₁ i hi)
    ⟨hq.1, hq.2.le.trans hstop.2⟩ le_rfl hcharge

set_option maxHeartbeats 1350000 in
/-- The shell cover and near-output input records are fixed before the
    hull. Starting with that cover, one amplitude controls the far
    output work for every extension of the hull. An excess in the
    remainder registry then selects an earlier near-floor input record. -/
theorem SolvesOn.exists_floorNearOutput_record_with_far_output_control
    {ι γ : Type*} {T ν r s minimumCharge M : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (hr : 0 ≤ r) (hrs : r < s) (hs : s < T) (hmin : 0 < minimumCharge)
    (hM : 0 ≤ M) (N : ℕ) :
    ∃ cover : Finset ℤ, (∀ k ∈ cover, M ≤ periodicDyadicScale k) ∧
      ∃ frontier > (0 : ℝ), ∃ J : Finset OwnershipSpatialSourceIndex,
      let U := ownershipRegistryInputLabels J
      ∃ records : Finset (Finset OwnershipInputPacketIndex × ℝ), records.card ≤ 2 ^ U.card ∧
        (∀ x ∈ records, x.1 ⊆ U ∧ x.2 ∈ Ioc r s ∧ hu.ownershipInputClusterPower x.1 x.2 = frontier ∧
          ∀ t ∈ Ico r x.2, hu.ownershipInputClusterPower x.1 t < frontier) ∧
        ∀ (H : ℤ → Finset γ) (ρ : ℤ → γ → PacketPoint → ℝ) (L : ℝ),
        (∀ k ∈ cover, ∀ j ∈ H k, Measurable (ρ k j)) → (∀ k ∈ cover, (H k).Nonempty) →
        ∃ A : ℝ, ∃ hA : 0 ≤ A,
        ∀ (K : Finset ℤ), cover ⊆ K → ∀ (H' : ℤ → Finset γ),
        (∀ k ∈ cover, H k ⊆ H' k) → ∀ hρ : ∀ k ∈ K, ∀ j ∈ H' k, Measurable (ρ k j),
        ∀ (A' : ℝ) (hA' : A ≤ A'), ∀ (S : Finset ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E),
        (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) → (∀ k ∈ S, k ≤ N) →
        ∀ (core : Set Phase), MeasurableSet core →
        ∀ (cells : Finset ι) (w : ι → ℕ → ℕ → ℕ → PacketTriple → ℂ),
        (∀ i ∈ cells, ∀ k l m, Measurable (w i k l m)) → (∀ i ∈ cells, ∀ k l m z, ‖w i k l m z‖ ≤ 1) →
        ∀ τ : ι → ℝ, (∀ i ∈ cells, 2 * minimumCharge ≤ τ i) →
        ∀ {stop : ℝ}, stop ∈ Ioc r s →
        let a := periodicPairedSoftUnionMask K H' ρ A' L
        let ha := periodicPairedSoftUnionMask_measurable K H' ρ A' L hρ
        let ha₁ := periodicPairedSoftUnionMask_abs_le_one K H' ρ (L := L) (hA.trans hA')
        let run (i : ι) (q : ℝ) := ∫ t in r..q,
          (⟪periodicFloorRemainderSourceTest M S N E hE₀ a ha ha₁ core (w i)
            (velocityFourierCoeff (fun x => u (x, t))), normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re
        (∑ i ∈ cells, τ i) < |∑ i ∈ cells, run i stop| →
        let D := (retainedRegistryInputModes N E).filter (fun n => frequencyMagnitude n ≤ 4096 * M)
        ∃ i ∈ cells, ∃ q ∈ Ioo r stop, |run i q| = τ i ∧
          (∀ j ∈ cells, ∀ t ∈ Ico r q, |run j t| < τ j) ∧
          ∃ P ⊆ U, P.Nonempty ∧ (∀ z ∈ P, (ownershipInputPacketModes z ∩ D).Nonempty) ∧
            (frontier ≤ hu.ownershipInputClusterPower P r ∨ ∃ t ∈ Ioo r q, (P, t) ∈ records) := by
  obtain ⟨cover, hcover, hcontrol⟩ :=
    hu.exists_pairedSoftUnion_far_output_remainder_work_lt hν hr hrs hs hmin N M hM
  obtain ⟨frontier, hfrontier, J, records, hcard, hrecords, hfind⟩ :=
    hu.exists_floorNearOutput_record_of_terminal_excess (ι := ι) hν hr hrs hs hmin hM N
  refine ⟨cover, hcover, frontier, hfrontier, J, records, hcard, hrecords, ?_⟩
  intro H ρ L hρ hH
  obtain ⟨A, hA, hsmall⟩ := hcontrol H ρ L hρ hH
  refine ⟨A, hA, ?_⟩
  intro K hcoverK H' hHH hρ' A' hA' S E hE₀ hK hS core hcore cells w hw hw₁ τ hτ stop hstop a ha ha₁ run hexcess D
  have haK (k : ℤ) (hk : k ∉ K) (z : PacketPoint) : a (k, z) = 0 := by
    simp only [a, periodicPairedSoftUnionMask, periodicSoftUnionMask, if_neg hk]
  refine hfind K S E hE₀ hK hS a ha ha₁ haK core hcore cells w hw hw₁ τ hτ hstop ?_ hexcess
  intro i hi q hq
  let far := periodicFloorFarOutputSelector M (w i)
  have hfarMeas (k l m : ℕ) : Measurable (far k l m) := by
    change Measurable (fun z => if (2 : ℝ) ^ m < 64 * M then 0 else w i k l m z)
    by_cases h : (2 : ℝ) ^ m < 64 * M <;> simp [h, hw i hi]
  have hfarBound (k l m : ℕ) (z : PacketTriple) : ‖far k l m z‖ ≤ 1 := by
    by_cases h : (2 : ℝ) ^ m < 64 * M <;> simp [far, periodicFloorFarOutputSelector, h, hw₁ i hi]
  exact hsmall K hcoverK H' hHH hρ' A' hA' S E hE₀ hK hS core hcore far hfarMeas hfarBound
    (fun k _ l _ m _ hm z => if_pos hm) q ⟨hq.1, hq.2.trans hstop.2⟩

end NavierStokes
