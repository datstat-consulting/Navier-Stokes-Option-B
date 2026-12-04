import PeriodicFloorPacketRegistry
import PeriodicRegistryPacketRetention

/-!
# Retention of floor residual packet inputs

The two high residuals transpose using the high part of the input packet
in the residual slot. The corresponding coefficient is controlled by the
mask deficit of that high part.
-/

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

local notation "Phase" => PeriodicFramePhase
local notation "PacketPoint" => PacketTorus × WaveVector
local notation "PacketTriple" => (PacketTorus × WaveVector) × (PacketTorus × WaveVector) × PacketTorus × WaveVector
local notation "VelocitySection" => (Fin 3 → PeriodicMeanZeroL2)

/-- One of the two high residual source tests. The selector may restrict
    the residual to the complement of the retained core. -/
noncomputable def periodicFloorHighResidualSourceTest (M : ℝ) (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector)
    (hE₀ : (0 : WaveVector) ∉ E) (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (second : Bool) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (c : WaveVector → ComplexVelocity)
    (highFloor : ℝ := M) : PhysicalPeriodicSource :=
  let D := retainedRegistryInputModes N E
  let Aₗ := (D.filter (fun n => frequencyMagnitude n ≤ M)).product (Finset.univ : Finset (Fin 3))
  let Aₕ := (D.filter (fun n => highFloor < frequencyMagnitude n)).product (Finset.univ : Finset (Fin 3))
  let d (n : WaveVector) := if n ∈ D then c n else 0
  let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
  let F := periodicSolenoidalSectionLinear E hE₀
  let R := F - periodicLocalizedSectionLinear E hE₀ a ha ha₁
  if second then finitePeriodicSourceTest 1 (Aₗ.product Aₕ) (periodicSectionSourceKernel S F R v w)
  else finitePeriodicSourceTest 1 (Aₕ.product Aₗ) (periodicSectionSourceKernel S R F v w)

theorem periodicFloorRemainderSourceTest_eq_lowLow_add_highResidual (M : ℝ) (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector)
    (hE₀ : (0 : WaveVector) ∉ E) (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (core : Set Phase) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (c : WaveVector → ComplexVelocity) :
    let D := retainedRegistryInputModes N E
    let Aₗ := (D.filter (fun n => frequencyMagnitude n ≤ M)).product (Finset.univ : Finset (Fin 3))
    let d (n : WaveVector) := if n ∈ D then c n else 0
    let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
    let F := periodicSolenoidalSectionLinear E hE₀
    periodicFloorRemainderSourceTest M S N E hE₀ a ha ha₁ core w c =
      finitePeriodicSourceTest 1 (Aₗ.product Aₗ) (periodicSectionSourceKernel S F F v w) +
      periodicFloorHighResidualSourceTest M S N E hE₀ a ha ha₁ true
        (fun k l m => ({z : PacketTriple | ((l : ℤ), z.2.1) ∈ core}ᶜ).indicator (w k l m)) c +
      periodicFloorHighResidualSourceTest M S N E hE₀ a ha ha₁ false
        (fun k l m => ({z : PacketTriple | ((k : ℤ), z.1) ∈ core}ᶜ).indicator (w k l m)) c := rfl

theorem continuousOn_periodicFloorHighResidualSourceTest {I : Set ℝ} (M : ℝ) (S : Finset ℕ) (N : ℕ)
    (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (a : Phase → ℝ) (ha : Measurable a)
    (ha₁ : ∀ z, |a z| ≤ 1) (second : Bool) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ)
    (hw : ∀ k l m, Measurable (w k l m)) (hw₁ : ∀ k l m z, ‖w k l m z‖ ≤ 1)
    (c : ℝ → WaveVector → ComplexVelocity) (hc : ∀ n, ContinuousOn (fun t => c t n) I)
    (highFloor : ℝ := M) :
    ContinuousOn (fun t => periodicFloorHighResidualSourceTest M S N E hE₀ a ha ha₁ second w (c t) highFloor) I := by
  let D := retainedRegistryInputModes N E
  let d (t : ℝ) (n : WaveVector) := if n ∈ D then c t n else 0
  have hd (n : WaveVector) : ContinuousOn (fun t => d t n) I := by
    by_cases hn : n ∈ D
    · simpa only [d, if_pos hn] using hc n
    · simpa only [d, if_neg hn] using (continuousOn_const (c := (0 : ComplexVelocity)) (s := I))
  have hv := continuousOn_periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d hd
  cases second <;> apply continuousOn_finitePeriodicSourceTest_one
  all_goals
    intro i _
    exact continuousOn_periodicSectionSourceKernel S _ _ _ hv w hw hw₁ i

private theorem filter_residual_input_product {α : Type*} (A B : Finset α) (p : α → Prop) [DecidablePred p]
    (second : Bool) :
    ((if second then A.product B else B.product A).filter (fun z => p (if second then z.2 else z.1))) =
      if second then A.product (B.filter p) else (B.filter p).product A := by
  cases second
  · apply Finset.ext
    intro z
    change z ∈ (B.product A).filter (fun z => p z.1) ↔ z ∈ (B.filter p).product A
    constructor
    · intro hz
      obtain ⟨hprod, hp⟩ := Finset.mem_filter.mp hz
      obtain ⟨hb, ha⟩ := Finset.mem_product.mp hprod
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hb, hp⟩, ha⟩
    · intro hz
      obtain ⟨hb, ha⟩ := Finset.mem_product.mp hz
      obtain ⟨hb', hp⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb', ha⟩, hp⟩
  · apply Finset.ext
    intro z
    change z ∈ (A.product B).filter (fun z => p z.2) ↔ z ∈ A.product (B.filter p)
    constructor
    · intro hz
      obtain ⟨hprod, hp⟩ := Finset.mem_filter.mp hz
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hprod
      exact Finset.mem_product.mpr ⟨ha, Finset.mem_filter.mpr ⟨hb, hp⟩⟩
    · intro hz
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hz
      obtain ⟨hb', hp⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb'⟩, hp⟩

set_option maxHeartbeats 650000 in
/-- The high residual separates its input strip from the modes far enough
    above the floor to admit a complete above-floor band cover. -/
theorem periodicFloorHighResidualSourceTest_eq_strip_add_separated (M : ℝ) (hM : 0 ≤ M) (S : Finset ℕ) (N : ℕ)
    (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (a : Phase → ℝ) (ha : Measurable a)
    (ha₁ : ∀ z, |a z| ≤ 1) (second : Bool) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ)
    (c : WaveVector → ComplexVelocity) :
    let D := retainedRegistryInputModes N E
    let Aₗ := (D.filter (fun n => frequencyMagnitude n ≤ M)).product (Finset.univ : Finset (Fin 3))
    let Aₕ := (D.filter (fun n => M < frequencyMagnitude n)).product (Finset.univ : Finset (Fin 3))
    let d (n : WaveVector) := if n ∈ D then c n else 0
    let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
    let F := periodicSolenoidalSectionLinear E hE₀
    let R := F - periodicLocalizedSectionLinear E hE₀ a ha ha₁
    let J := if second then Aₗ.product Aₕ else Aₕ.product Aₗ
    let H := if second then periodicSectionSourceKernel S F R v w else periodicSectionSourceKernel S R F v w
    let highFrequency (z : PeriodicSourceIndex) := frequencyMagnitude (if second then z.2 else z.1).1
    periodicFloorHighResidualSourceTest M S N E hE₀ a ha ha₁ second w c =
      finitePeriodicSourceTest 1 (J.filter (fun z => highFrequency z ≤ 4 * M)) H +
        periodicFloorHighResidualSourceTest M S N E hE₀ a ha ha₁ second w c (4 * M) := by
  intro D Aₗ Aₕ d v F R J H highFrequency
  have hJ : periodicFloorHighResidualSourceTest M S N E hE₀ a ha ha₁ second w c =
      finitePeriodicSourceTest 1 J H := by cases second <;> rfl
  let Asep := (D.filter (fun n => 4 * M < frequencyMagnitude n)).product (Finset.univ : Finset (Fin 3))
  have hmem (z : WaveVector × Fin 3) : z ∈ Asep ↔ z ∈ Aₕ ∧ 4 * M < frequencyMagnitude z.1 := by
    have hm : M ≤ 4 * M := by linarith only [hM]
    constructor
    · intro hz
      obtain ⟨hD, hfreq⟩ := Finset.mem_filter.mp (Finset.mem_product.mp hz).1
      exact ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hD, hm.trans_lt hfreq⟩, Finset.mem_univ _⟩, hfreq⟩
    · rintro ⟨hz, hfreq⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_product.mp hz).1).1, hfreq⟩,
        Finset.mem_univ _⟩
  have hSep : (J.filter (fun z => 4 * M < highFrequency z)) =
      if second then Aₗ.product Asep else Asep.product Aₗ := by
    have hfilter : Aₕ.filter (fun z => 4 * M < frequencyMagnitude z.1) = Asep :=
      Finset.ext fun z => (Finset.mem_filter.trans (hmem z).symm)
    simpa only [hfilter, J, highFrequency] using
      filter_residual_input_product Aₗ Aₕ (fun z => 4 * M < frequencyMagnitude z.1) second
  have hTest : periodicFloorHighResidualSourceTest M S N E hE₀ a ha ha₁ second w c (4 * M) =
      finitePeriodicSourceTest 1 (J.filter (fun z => 4 * M < highFrequency z)) H := by
    rw [hSep]
    cases second <;> rfl
  rw [hJ, hTest]
  simp only [finitePeriodicSourceTest_one_eq_sum]
  symm
  simpa only [not_le] using Finset.sum_filter_add_sum_filter_not J (fun z => highFrequency z ≤ 4 * M)
    (fun z => ((starRingEnd ℂ) (H z) / ((frequencyMagnitude z.1.1 : ℂ) * (frequencyMagnitude z.2.1 : ℂ))) •
      physicalPeriodicSourceBasis z)

set_option maxHeartbeats 1450000 in
/-- A residual input in the strip through four times the floor cannot
    contribute to the far-output source test. The mask enlarges the
    strip to at most sixteen times the floor before the trilinear test. -/
theorem SolvesOn.floorHighResidualSourceTest_pairing_eq_separated_of_far_output
    {T ν t M : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ht : t ∈ Ico 0 T) (hM : 0 ≤ M)
    (K : Finset ℤ) (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (haK : ∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0)
    (second : Bool) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ)
    (hw : ∀ k l m, Measurable (w k l m)) (hw₁ : ∀ k l m z, ‖w k l m z‖ ≤ 1)
    (hfar : ∀ k ∈ S, ∀ l ∈ S, ∀ m ∈ S, (2 : ℝ) ^ m < 64 * M → ∀ z, w k l m z = 0) :
    let c := velocityFourierCoeff (fun x => u (x, t))
    let P := normalizedFourierSourceAt hu zero_lt_one 0 t
    ⟪periodicFloorHighResidualSourceTest M S N E hE₀ a ha ha₁ second w c, P⟫_ℂ =
      ⟪periodicFloorHighResidualSourceTest M S N E hE₀ a ha ha₁ second w c (4 * M), P⟫_ℂ := by
  classical
  intro c P
  let D := retainedRegistryInputModes N E
  let Dl := D.filter (fun n => frequencyMagnitude n ≤ M)
  let Ds := D.filter (fun n => M < frequencyMagnitude n ∧ frequencyMagnitude n ≤ 4 * M)
  let d (n : WaveVector) := if n ∈ D then c n else 0
  let lo (n : WaveVector) := if n ∈ Dl then c n else 0
  let strip (n : WaveVector) := if n ∈ Ds then c n else 0
  let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
  let F := periodicSolenoidalSectionLinear E hE₀
  let R := F - periodicLocalizedSectionLinear E hE₀ a ha ha₁
  have hDl₀ : 0 ∉ Dl := fun h => hE₀ (Finset.filter_subset _ _ (Finset.filter_subset _ _ h))
  have hDs₀ : 0 ∉ Ds := fun h => hE₀ (Finset.filter_subset _ _ (Finset.filter_subset _ _ h))
  have hlo (i : Fin 3) (n : WaveVector) (hn : 16 * M < frequencyMagnitude n) :
      UnitAddTorus.mFourierCoeff (F lo i : PeriodicSignalL2) n = 0 := by
    have he : n ∉ Dl := fun h => by linarith only [hn, hM, (Finset.mem_filter.mp h).2]
    change UnitAddTorus.mFourierCoeff (periodicModeSynthesis E (fun n => lerayMode n (lo n) i)) n = 0
    simp [mFourierCoeff_periodicModeSynthesis, lo, he, lerayMode_zero]
  have hstrip (i : Fin 3) (n : WaveVector) (hn : 16 * M < frequencyMagnitude n) :
      UnitAddTorus.mFourierCoeff (R strip i : PeriodicSignalL2) n = 0 := by
    have hcut (m : WaveVector) (hm : 4 * M < frequencyMagnitude m) : strip m = 0 :=
      if_neg fun h => hm.not_ge (Finset.mem_filter.mp h).2.2
    have hfree : UnitAddTorus.mFourierCoeff (F strip i : PeriodicSignalL2) n = 0 := by
      change UnitAddTorus.mFourierCoeff (periodicModeSynthesis E (fun n => lerayMode n (strip n) i)) n = 0
      have hn' : 4 * M < frequencyMagnitude n := by linarith only [hn, hM]
      simp [mFourierCoeff_periodicModeSynthesis, hcut n hn', lerayMode_zero]
    have hmask := localizedSection_coeff_eq_zero_above_cutoff K E hE₀ (4 * M) a ha ha₁ haK strip hcut i n
      (by linarith only [hn])
    have hR : R strip = F strip - periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ strip := by
      rw [show R strip = F strip - periodicLocalizedSectionLinear E hE₀ a ha ha₁ strip from rfl,
        periodicLocalizedSectionLinear_apply]
    rw [hR, Pi.sub_apply, Submodule.coe_sub]
    change UnitAddTorus.mFourierCoeff
      ((F strip i : PeriodicSignalL2) - (periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ strip i : PeriodicSignalL2)) n = 0
    rw [mFourierCoeff_eq_inner_basis, inner_sub_right, ← mFourierCoeff_eq_inner_basis, ← mFourierCoeff_eq_inner_basis,
      hfree, hmask, sub_zero]
  have hfar' : ∀ k ∈ S, ∀ l ∈ S, ∀ m ∈ S, (2 : ℝ) ^ m < 4 * (16 * M) → ∀ z, w k l m z = 0 :=
    fun k hk l hl m hmS hm => hfar k hk l hl m hmS (by linarith only [hm])
  have hz₁ := (hu.periodicSectionInputAnalysisSum_eq_inner_finiteSourceTest ht S Dl Ds hDl₀ hDs₀ F R v w hw hw₁).trans
    (periodicDyadicConvectionAnalysisSum_low_inputs_eq_zero_of_far_output S (16 * M) (F lo) (R strip) v hlo hstrip w hw₁ hfar')
  have hz₀ := (hu.periodicSectionInputAnalysisSum_eq_inner_finiteSourceTest ht S Ds Dl hDs₀ hDl₀ R F v w hw hw₁).trans
    (periodicDyadicConvectionAnalysisSum_low_inputs_eq_zero_of_far_output S (16 * M) (R strip) (F lo) v hstrip hlo w hw₁ hfar')
  let Aₗ := Dl.product (Finset.univ : Finset (Fin 3))
  let Aₕ := (D.filter (fun n => M < frequencyMagnitude n)).product (Finset.univ : Finset (Fin 3))
  let Aₛ := Ds.product (Finset.univ : Finset (Fin 3))
  have hfilter : Aₕ.filter (fun z => frequencyMagnitude z.1 ≤ 4 * M) = Aₛ := by
    ext z
    simp [Aₕ, Aₛ, Ds, and_assoc, and_left_comm]
  have hsplit := periodicFloorHighResidualSourceTest_eq_strip_add_separated M hM S N E hE₀ a ha ha₁ second w c
  change periodicFloorHighResidualSourceTest M S N E hE₀ a ha ha₁ second w c =
    finitePeriodicSourceTest 1
      ((if second then Aₗ.product Aₕ else Aₕ.product Aₗ).filter
        (fun z => frequencyMagnitude (if second then z.2 else z.1).1 ≤ 4 * M))
      (if second then periodicSectionSourceKernel S F R v w else periodicSectionSourceKernel S R F v w) +
      periodicFloorHighResidualSourceTest M S N E hE₀ a ha ha₁ second w c (4 * M) at hsplit
  have hcutoff :
      ((if second then Aₗ.product Aₕ else Aₕ.product Aₗ).filter
        (fun z => frequencyMagnitude (if second then z.2 else z.1).1 ≤ 4 * M)) =
      if second then Aₗ.product Aₛ else Aₛ.product Aₗ := by
    rw [← hfilter]
    exact filter_residual_input_product Aₗ Aₕ (fun z : WaveVector × Fin 3 => frequencyMagnitude z.1 ≤ 4 * M) second
  rw [hcutoff] at hsplit
  rw [hsplit, inner_add_left]
  cases second
  · have hz : ⟪finitePeriodicSourceTest 1 (Aₛ.product Aₗ) (periodicSectionSourceKernel S R F v w), P⟫_ℂ = 0 := hz₀
    simp only [Bool.false_eq_true, if_false, hz, zero_add]
  · have hz : ⟪finitePeriodicSourceTest 1 (Aₗ.product Aₛ) (periodicSectionSourceKernel S F R v w), P⟫_ℂ = 0 := hz₁
    simp only [ite_true, hz, zero_add]

set_option maxHeartbeats 1150000 in
/-- On the far-output selectors the complete floor remainder consists
    exactly of the two separated high residuals. -/
theorem SolvesOn.floorRemainderSourceTest_pairing_eq_separated_of_far_output
    {T ν t M : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ht : t ∈ Ico 0 T) (hM : 0 ≤ M)
    (K : Finset ℤ) (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (haK : ∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0)
    (core : Set Phase) (hcore : MeasurableSet core)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ k l m, Measurable (w k l m))
    (hw₁ : ∀ k l m z, ‖w k l m z‖ ≤ 1)
    (hfar : ∀ k ∈ S, ∀ l ∈ S, ∀ m ∈ S, (2 : ℝ) ^ m < 64 * M → ∀ z, w k l m z = 0) :
    let c := velocityFourierCoeff (fun x => u (x, t))
    let P := normalizedFourierSourceAt hu zero_lt_one 0 t
    let w₁ (k l m : ℕ) := ({z : PacketTriple | ((l : ℤ), z.2.1) ∈ core}ᶜ).indicator (w k l m)
    let w₀ (k l m : ℕ) := ({z : PacketTriple | ((k : ℤ), z.1) ∈ core}ᶜ).indicator (w k l m)
    ⟪periodicFloorRemainderSourceTest M S N E hE₀ a ha ha₁ core w c, P⟫_ℂ =
      ⟪periodicFloorHighResidualSourceTest M S N E hE₀ a ha ha₁ true w₁ c (4 * M), P⟫_ℂ +
      ⟪periodicFloorHighResidualSourceTest M S N E hE₀ a ha ha₁ false w₀ c (4 * M), P⟫_ℂ := by
  classical
  intro c P w₁ w₀
  let D := retainedRegistryInputModes N E
  let Dl := D.filter (fun n => frequencyMagnitude n ≤ M)
  let lo (n : WaveVector) := if n ∈ Dl then c n else 0
  let d (n : WaveVector) := if n ∈ D then c n else 0
  let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
  let F := periodicSolenoidalSectionLinear E hE₀
  have hDl₀ : 0 ∉ Dl := fun h => hE₀ (Finset.filter_subset _ _ (Finset.filter_subset _ _ h))
  have hlo (i : Fin 3) (n : WaveVector) (hn : M < frequencyMagnitude n) :
      UnitAddTorus.mFourierCoeff (F lo i : PeriodicSignalL2) n = 0 := by
    have he : n ∉ Dl := fun h => hn.not_ge (Finset.mem_filter.mp h).2
    change UnitAddTorus.mFourierCoeff (periodicModeSynthesis E (fun n => lerayMode n (lo n) i)) n = 0
    simp [mFourierCoeff_periodicModeSynthesis, lo, he, lerayMode_zero]
  have hz := (hu.periodicSectionInputAnalysisSum_eq_inner_finiteSourceTest ht S Dl Dl hDl₀ hDl₀ F F v w hw hw₁).trans
    (periodicDyadicConvectionAnalysisSum_low_inputs_eq_zero_of_far_output S M (F lo) (F lo) v hlo hlo w hw₁
      (fun k hk l hl m hmS hm => hfar k hk l hl m hmS (by linarith only [hm, hM])))
  have hmeas₁ (k l m : ℕ) : Measurable (w₁ k l m) :=
    (hw k l m).indicator (hcore.preimage (measurable_const.prodMk (measurable_fst.comp measurable_snd))).compl
  have hmeas₀ (k l m : ℕ) : Measurable (w₀ k l m) :=
    (hw k l m).indicator (hcore.preimage (measurable_const.prodMk measurable_fst)).compl
  have hnorm (U : Set PacketTriple) (k l m : ℕ) (z : PacketTriple) : ‖U.indicator (w k l m) z‖ ≤ 1 := by
    rw [Set.indicator_apply]
    split <;> simp [hw₁]
  have hFar (U : Set PacketTriple) (k : ℕ) (hk : k ∈ S) (l : ℕ) (hl : l ∈ S) (m : ℕ) (hmS : m ∈ S)
      (hm : (2 : ℝ) ^ m < 64 * M) (z : PacketTriple) :
      U.indicator (w k l m) z = 0 := by
    rw [Set.indicator_apply]
    split <;> simp [hfar k hk l hl m hmS hm]
  rw [periodicFloorRemainderSourceTest_eq_lowLow_add_highResidual, inner_add_left, inner_add_left]
  change ⟪finitePeriodicSourceTest 1 ((Dl.product (Finset.univ : Finset (Fin 3))).product
      (Dl.product (Finset.univ : Finset (Fin 3)))) (periodicSectionSourceKernel S F F v w), P⟫_ℂ +
    ⟪periodicFloorHighResidualSourceTest M S N E hE₀ a ha ha₁ true w₁ c, P⟫_ℂ +
    ⟪periodicFloorHighResidualSourceTest M S N E hE₀ a ha ha₁ false w₀ c, P⟫_ℂ = _
  rw [hz, zero_add,
    hu.floorHighResidualSourceTest_pairing_eq_separated_of_far_output ht hM K S N E hE₀ a ha ha₁ haK
      true w₁ hmeas₁ (fun k l m z => hnorm _ k l m z)
      (fun k hk l hl m hmS hm z => hFar ({z : PacketTriple | ((l : ℤ), z.2.1) ∈ core}ᶜ) k hk l hl m hmS hm z),
    hu.floorHighResidualSourceTest_pairing_eq_separated_of_far_output ht hM K S N E hE₀ a ha ha₁ haK
      false w₀ hmeas₀ (fun k l m z => hnorm _ k l m z)
      (fun k hk l hl m hmS hm z => hFar ({z : PacketTriple | ((k : ℤ), z.1) ∈ core}ᶜ) k hk l hl m hmS hm z)]

/-- Restrict a selector to output shells within the floor strip. -/
noncomputable def periodicFloorNearOutputSelector (M : ℝ) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ)
    (k l m : ℕ) (z : PacketTriple) : ℂ :=
  if (2 : ℝ) ^ m < 64 * M then w k l m z else 0

/-- Restrict a selector to the complementary output shells. -/
noncomputable def periodicFloorFarOutputSelector (M : ℝ) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ)
    (k l m : ℕ) (z : PacketTriple) : ℂ :=
  if (2 : ℝ) ^ m < 64 * M then 0 else w k l m z

private theorem finitePeriodicSectionSourceTest_eq_near_add_far
    (M : ℝ) (S : Finset ℕ) (J : Finset PeriodicSourceIndex)
    (L₀ L₁ : (WaveVector → ComplexVelocity) →ₗ[ℂ] VelocitySection) (v : VelocitySection)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ k l m, Measurable (w k l m))
    (hw₁ : ∀ k l m z, ‖w k l m z‖ ≤ 1) :
    finitePeriodicSourceTest 1 J (periodicSectionSourceKernel S L₀ L₁ v w) =
      finitePeriodicSourceTest 1 J (periodicSectionSourceKernel S L₀ L₁ v (periodicFloorNearOutputSelector M w)) +
      finitePeriodicSourceTest 1 J (periodicSectionSourceKernel S L₀ L₁ v (periodicFloorFarOutputSelector M w)) := by
  classical
  let U (_ _ m : ℕ) : Set PacketTriple := if (2 : ℝ) ^ m < 64 * M then univ else ∅
  have hU (k l m : ℕ) : MeasurableSet (U k l m) := by
    by_cases h : (2 : ℝ) ^ m < 64 * M <;> simp [U, h]
  have hnear : (fun k l m => (U k l m).indicator (w k l m)) = periodicFloorNearOutputSelector M w := by
    funext k l m z
    by_cases h : (2 : ℝ) ^ m < 64 * M <;> simp [U, periodicFloorNearOutputSelector, h]
  have hfar : (fun k l m => (U k l m)ᶜ.indicator (w k l m)) = periodicFloorFarOutputSelector M w := by
    funext k l m z
    by_cases h : (2 : ℝ) ^ m < 64 * M <;> simp [U, periodicFloorFarOutputSelector, h]
  have h (z : PeriodicSourceIndex) : periodicSectionSourceKernel S L₀ L₁ v w z =
      periodicSectionSourceKernel S L₀ L₁ v (periodicFloorNearOutputSelector M w) z +
      periodicSectionSourceKernel S L₀ L₁ v (periodicFloorFarOutputSelector M w) z := by
    unfold periodicSectionSourceKernel
    rw [← hnear, ← hfar]
    exact periodicDyadicConvectionAnalysisSum_eq_region_add_compl S _ w hw hw₁ U hU
  simp only [finitePeriodicSourceTest_one_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  let synthesize (q : ℂ) : PhysicalPeriodicSource :=
    ((starRingEnd ℂ) q / ((frequencyMagnitude z.1.1 : ℂ) * (frequencyMagnitude z.2.1 : ℂ))) •
      physicalPeriodicSourceBasis z
  change synthesize (periodicSectionSourceKernel S L₀ L₁ v w z) =
    synthesize (periodicSectionSourceKernel S L₀ L₁ v (periodicFloorNearOutputSelector M w) z) +
      synthesize (periodicSectionSourceKernel S L₀ L₁ v (periodicFloorFarOutputSelector M w) z)
  dsimp only [synthesize]
  rw [h z, map_add, add_div, add_smul]

/-- The floor test splits exactly by the output shell of the selector;
    the residual-slot core exclusions are preserved in both pieces. -/
theorem periodicFloorRemainderSourceTest_eq_near_add_far
    (M : ℝ) (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (core : Set Phase) (hcore : MeasurableSet core)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ k l m, Measurable (w k l m))
    (hw₁ : ∀ k l m z, ‖w k l m z‖ ≤ 1) (c : WaveVector → ComplexVelocity) :
    periodicFloorRemainderSourceTest M S N E hE₀ a ha ha₁ core w c =
      periodicFloorRemainderSourceTest M S N E hE₀ a ha ha₁ core (periodicFloorNearOutputSelector M w) c +
      periodicFloorRemainderSourceTest M S N E hE₀ a ha ha₁ core (periodicFloorFarOutputSelector M w) c := by
  classical
  let U₁ (_ l _ : ℕ) : Set PacketTriple := ({z | ((l : ℤ), z.2.1) ∈ core} : Set PacketTriple)ᶜ
  let U₀ (k _ _ : ℕ) : Set PacketTriple := ({z | ((k : ℤ), z.1) ∈ core} : Set PacketTriple)ᶜ
  let cut (U : ℕ → ℕ → ℕ → Set PacketTriple) (f : ℕ → ℕ → ℕ → PacketTriple → ℂ) :=
    fun k l m => (U k l m).indicator (f k l m)
  have hU₁ (k l m : ℕ) : MeasurableSet (U₁ k l m) :=
    (hcore.preimage (measurable_const.prodMk (measurable_fst.comp measurable_snd))).compl
  have hU₀ (k l m : ℕ) : MeasurableSet (U₀ k l m) :=
    (hcore.preimage (measurable_const.prodMk measurable_fst)).compl
  have hnorm (U : ℕ → ℕ → ℕ → Set PacketTriple) (k l m : ℕ) (z : PacketTriple) : ‖cut U w k l m z‖ ≤ 1 := by
    unfold cut
    rw [Set.indicator_apply]
    split <;> simp [hw₁]
  have hnear (U : ℕ → ℕ → ℕ → Set PacketTriple) :
      periodicFloorNearOutputSelector M (cut U w) = cut U (periodicFloorNearOutputSelector M w) := by
    funext k l m z
    by_cases h : (2 : ℝ) ^ m < 64 * M <;> simp [periodicFloorNearOutputSelector, cut, h, Set.indicator_apply]
  have hfar (U : ℕ → ℕ → ℕ → Set PacketTriple) :
      periodicFloorFarOutputSelector M (cut U w) = cut U (periodicFloorFarOutputSelector M w) := by
    funext k l m z
    by_cases h : (2 : ℝ) ^ m < 64 * M <;> simp [periodicFloorFarOutputSelector, cut, h, Set.indicator_apply]
  let D := retainedRegistryInputModes N E
  let Aₗ := (D.filter (fun n => frequencyMagnitude n ≤ M)).product (Finset.univ : Finset (Fin 3))
  let Aₕ := (D.filter (fun n => M < frequencyMagnitude n)).product (Finset.univ : Finset (Fin 3))
  let d (n : WaveVector) := if n ∈ D then c n else 0
  let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
  let F := periodicSolenoidalSectionLinear E hE₀
  let R := F - periodicLocalizedSectionLinear E hE₀ a ha ha₁
  let Q (J : Finset PeriodicSourceIndex) (L₀ L₁ : (WaveVector → ComplexVelocity) →ₗ[ℂ] VelocitySection)
      (f : ℕ → ℕ → ℕ → PacketTriple → ℂ) :=
    finitePeriodicSourceTest 1 J (periodicSectionSourceKernel S L₀ L₁ v f)
  have htest (f : ℕ → ℕ → ℕ → PacketTriple → ℂ) :
      periodicFloorRemainderSourceTest M S N E hE₀ a ha ha₁ core f c =
        Q (Aₗ.product Aₗ) F F f + Q (Aₗ.product Aₕ) F R (cut U₁ f) + Q (Aₕ.product Aₗ) R F (cut U₀ f) := rfl
  simp only [htest]
  rw [show Q (Aₗ.product Aₗ) F F w =
      Q (Aₗ.product Aₗ) F F (periodicFloorNearOutputSelector M w) +
        Q (Aₗ.product Aₗ) F F (periodicFloorFarOutputSelector M w) from
      finitePeriodicSectionSourceTest_eq_near_add_far M S (Aₗ.product Aₗ) F F v w hw hw₁]
  have h₁ := finitePeriodicSectionSourceTest_eq_near_add_far M S (Aₗ.product Aₕ) F R v (cut U₁ w)
    (fun k l m => (hw k l m).indicator (hU₁ k l m)) (hnorm U₁)
  have h₀ := finitePeriodicSectionSourceTest_eq_near_add_far M S (Aₕ.product Aₗ) R F v (cut U₀ w)
    (fun k l m => (hw k l m).indicator (hU₀ k l m)) (hnorm U₀)
  change Q (Aₗ.product Aₕ) F R (cut U₁ w) =
    Q (Aₗ.product Aₕ) F R (periodicFloorNearOutputSelector M (cut U₁ w)) +
      Q (Aₗ.product Aₕ) F R (periodicFloorFarOutputSelector M (cut U₁ w)) at h₁
  change Q (Aₕ.product Aₗ) R F (cut U₀ w) =
    Q (Aₕ.product Aₗ) R F (periodicFloorNearOutputSelector M (cut U₀ w)) +
      Q (Aₕ.product Aₗ) R F (periodicFloorFarOutputSelector M (cut U₀ w)) at h₀
  rw [h₁, h₀, hnear U₁, hnear U₀, hfar U₁, hfar U₀]
  abel

set_option maxHeartbeats 880000 in
/-- Once the far output work is subthreshold, a charged floor remainder
    retains its charge, up to the far tolerance, in the near-floor
    outputs on the same detecting interval. -/
theorem SolvesOn.floorRemainder_nearOutput_charge_of_small_far_work
    {T ν r q M charge ε : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hr : 0 ≤ r) (hrq : r ≤ q) (hq : q < T)
    (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (core : Set Phase) (hcore : MeasurableSet core)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ k l m, Measurable (w k l m))
    (hw₁ : ∀ k l m z, ‖w k l m z‖ ≤ 1) :
    let run (selector : ℕ → ℕ → ℕ → PacketTriple → ℂ) := ∫ t in r..q,
      (⟪periodicFloorRemainderSourceTest M S N E hE₀ a ha ha₁ core selector
        (velocityFourierCoeff (fun x => u (x, t))), normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re
    charge ≤ |run w| → |run (periodicFloorFarOutputSelector M w)| < ε →
      charge - ε < |run (periodicFloorNearOutputSelector M w)| := by
  intro run hcharge hfar
  let near := periodicFloorNearOutputSelector M w
  let far := periodicFloorFarOutputSelector M w
  have hnearM (k l m : ℕ) : Measurable (near k l m) := by
    change Measurable (fun z => if (2 : ℝ) ^ m < 64 * M then w k l m z else 0)
    by_cases h : (2 : ℝ) ^ m < 64 * M <;> simp [h, hw]
  have hfarM (k l m : ℕ) : Measurable (far k l m) := by
    change Measurable (fun z => if (2 : ℝ) ^ m < 64 * M then 0 else w k l m z)
    by_cases h : (2 : ℝ) ^ m < 64 * M <;> simp [h, hw]
  have hnear₁ (k l m : ℕ) (z : PacketTriple) : ‖near k l m z‖ ≤ 1 := by
    by_cases h : (2 : ℝ) ^ m < 64 * M <;> simp [near, periodicFloorNearOutputSelector, h, hw₁]
  have hfar₁ (k l m : ℕ) (z : PacketTriple) : ‖far k l m z‖ ≤ 1 := by
    by_cases h : (2 : ℝ) ^ m < 64 * M <;> simp [far, periodicFloorFarOutputSelector, h, hw₁]
  let f (selector : ℕ → ℕ → ℕ → PacketTriple → ℂ) (t : ℝ) :=
    (⟪periodicFloorRemainderSourceTest M S N E hE₀ a ha ha₁ core selector (velocityFourierCoeff (fun x => u (x, t))),
      normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re
  have hcont₁ : ContinuousOn (f near) (Icc r q) := Complex.continuous_re.comp_continuousOn
    (hu.continuousOn_floorRemainderSourcePairing hr hq M S N E hE₀ a ha ha₁ core hcore near hnearM hnear₁)
  have hcont₀ : ContinuousOn (f far) (Icc r q) := Complex.continuous_re.comp_continuousOn
    (hu.continuousOn_floorRemainderSourcePairing hr hq M S N E hE₀ a ha ha₁ core hcore far hfarM hfar₁)
  have hsum : run w = run near + run far := calc
    _ = ∫ t in r..q, f near t + f far t := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only [f, run]
      rw [periodicFloorRemainderSourceTest_eq_near_add_far M S N E hE₀ a ha ha₁ core hcore w hw hw₁,
        inner_add_left, Complex.add_re]
    _ = _ := intervalIntegral.integral_add (hcont₁.intervalIntegrable_of_Icc (μ := volume) hrq)
      (hcont₀.intervalIntegrable_of_Icc (μ := volume) hrq)
  have htriangle := (hcharge.trans_eq (congrArg abs hsum)).trans (abs_add_le (run near) (run far))
  linarith only [htriangle, hfar]

/-- A first crossing in the actual floor registry retains its charge
    on near-floor outputs when the far work fits the stage tolerance. -/
theorem SolvesOn.exists_first_floorRemainder_crossing_with_near_charge
    {ι : Type*} {T ν r s M ε : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T)
    (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (core : Set Phase) (hcore : MeasurableSet core)
    (J : Finset ι) (w : ι → ℕ → ℕ → ℕ → PacketTriple → ℂ)
    (hw : ∀ i ∈ J, ∀ k l m, Measurable (w i k l m)) (hw₁ : ∀ i ∈ J, ∀ k l m z, ‖w i k l m z‖ ≤ 1)
    (τ : ι → ℝ) (hτ : ∀ i ∈ J, 0 < τ i) :
    let run (selector : ℕ → ℕ → ℕ → PacketTriple → ℂ) (q : ℝ) := ∫ t in r..q,
      (⟪periodicFloorRemainderSourceTest M S N E hE₀ a ha ha₁ core selector
        (velocityFourierCoeff (fun x => u (x, t))), normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re
    (∀ i ∈ J, ∀ q ∈ Ioc r s, |run (periodicFloorFarOutputSelector M (w i)) q| < ε) →
    (∃ i ∈ J, τ i < |run (w i) s|) →
    ∃ i ∈ J, ∃ q ∈ Ioo r s, |run (w i) q| = τ i ∧
      (∀ j ∈ J, ∀ t ∈ Ico r q, |run (w j) t| < τ j) ∧
      τ i - ε < |run (periodicFloorNearOutputSelector M (w i)) q| := by
  intro run hfar hbad
  obtain ⟨i, hi, q, hq, hhit, hfirst⟩ :=
    hu.exists_first_floorRemainderRegistry_crossing hr hrs hs M S N E hE₀ a ha ha₁ core hcore J w hw hw₁ τ hτ hbad
  refine ⟨i, hi, q, hq, hhit, hfirst, ?_⟩
  exact hu.floorRemainder_nearOutput_charge_of_small_far_work hr hq.1.le (hq.2.trans hs)
    S N E hE₀ a ha ha₁ core hcore (w i) (hw i hi) (hw₁ i hi) hhit.symm.le (hfar i hi q ⟨hq.1, hq.2.le⟩)

set_option maxHeartbeats 980000 in
/-- If the high part of the sampled packet is retained, the corresponding
    high residual source coefficient gains its measured mask deficit. -/
theorem exists_norm_inner_periodicFloorHighResidualSourceTest_le_of_retention (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (M highFloor : ℝ) (S : Finset ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E),
      (∀ l ∈ S, l ≤ N) → ∀ (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
      ∀ (second : Bool) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ),
      (∀ k l m, Measurable (w k l m)) → (∀ k l m z, ‖w k l m z‖ ≤ 1) →
      ∀ (c : WaveVector → ComplexVelocity) (z : OwnershipSpatialSourceIndex) (B V δ : ℝ),
      0 ≤ B → 0 ≤ V → 0 ≤ δ →
      let D := retainedRegistryInputModes N E
      let Dₗ := D.filter (fun n => frequencyMagnitude n ≤ M)
      let Dₕ := D.filter (fun n => highFloor < frequencyMagnitude n)
      let b := ownershipInverseGradientPacket Dₗ (if second then z.1 else z.2)
      let q := ownershipInverseGradientPacket Dₕ (if second then z.2 else z.1)
      let f := periodicSolenoidalSectionSignal E hE₀ q
      let d (n : WaveVector) := if n ∈ D then c n else 0
      (∀ i, ‖periodicSolenoidalSectionSignal E hE₀ b i‖ ≤ B) →
      (∀ i, ‖periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d i‖ ≤ V) →
      16 * (∑ i : Fin 3, ∫ x, (1 - a x) ^ 2 * ‖periodicDyadicGaussianIsometry (f i) x‖ ^ 2
        ∂periodicMultiscaleMeasure) ≤ δ ^ 2 →
      ‖⟪periodicFloorHighResidualSourceTest M S N E hE₀ a ha ha₁ second w c highFloor,
        physicalSourcePacketAtom z⟫_ℂ‖ ≤ C * B * V * δ := by
  obtain ⟨C, hC, hwork⟩ := norm_periodicDyadicConvectionAnalysisSum_le_of_bounded_shells N
  refine ⟨C, hC, ?_⟩
  intro M highFloor S E hE₀ hS a ha ha₁ second w hw hw₁ c z B V δ hB hV hδ D Dₗ Dₕ b q f d hb hv hdeficit
  let F := periodicSolenoidalSectionLinear E hE₀
  let R := F - periodicLocalizedSectionLinear E hE₀ a ha ha₁
  let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
  have hq (i : Fin 3) : ‖R q i‖ ≤ δ := by
    simp only [R, LinearMap.sub_apply, F, periodicSolenoidalSectionLinear_apply, periodicLocalizedSectionLinear_apply, Pi.sub_apply]
    exact le_of_sq_le_sq ((norm_sq_periodicLerayLocalizedSectionSignal_sub_le_frame_deficit E hE₀ a ha ha₁ q i).trans hdeficit) hδ
  let X : Fin 3 → VelocitySection := if second then ![F b, R q, v] else ![R q, F b, v]
  let A : Fin 3 → ℝ := if second then ![B, δ, V] else ![δ, B, V]
  have hA (i : Fin 3) : 0 ≤ A i := by cases second <;> fin_cases i <;> first | exact hB | exact hV | exact hδ
  have hX (i j : Fin 3) : ‖X i j‖ ≤ A i := by
    cases second <;> fin_cases i <;> first | exact hb j | exact hv j | exact hq j
  have hpair : ⟪periodicFloorHighResidualSourceTest M S N E hE₀ a ha ha₁ second w c highFloor, physicalSourcePacketAtom z⟫_ℂ =
      periodicDyadicConvectionAnalysisSum S X w := by
    cases second
    · exact inner_finiteSectionSourceTest_physicalSourcePacketAtom S Dₕ Dₗ R F v w hw hw₁ z
    · exact inner_finiteSectionSourceTest_physicalSourcePacketAtom S Dₗ Dₕ F R v w hw hw₁ z
  rw [hpair]
  refine (hwork S X w hS hw₁ A hA hX).trans_eq ?_
  cases second
  · change C * (δ * B * V) = _; ring
  · change C * (B * δ * V) = _; ring

private theorem periodicFloorHighResidualSourceTest_repr_eq_zero_of_notMem (M highFloor : ℝ) (S : Finset ℕ) (N : ℕ)
    (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (a : Phase → ℝ) (ha : Measurable a)
    (ha₁ : ∀ z, |a z| ≤ 1) (second : Bool) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (c : WaveVector → ComplexVelocity)
    (z : PeriodicSourceIndex) (hz : z ∉ sourceInputPairs (retainedRegistryInputModes N E)) :
    physicalPeriodicSourceBasis.repr (periodicFloorHighResidualSourceTest M S N E hE₀ a ha ha₁ second w c highFloor) z = 0 := by
  cases second <;> apply finitePeriodicSourceTest_one_repr_eq_zero_of_notMem
  all_goals
    intro h
    obtain ⟨h₀, h₁⟩ := Finset.mem_product.mp h
    exact hz (mem_sourceInputPairs.mpr ⟨(Finset.mem_filter.mp (Finset.mem_product.mp h₀).1).1,
      (Finset.mem_filter.mp (Finset.mem_product.mp h₁).1).1⟩)

set_option maxHeartbeats 1150000 in
/-- A charged high residual can be detected outside the retained spatial
    list when the mask deficits on that list fit the charge error budget. -/
theorem exists_floorHighResidual_spatial_registry_outside_retained (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ (0 : ℝ), ∃ J : Finset OwnershipSpatialSourceIndex,
      ∀ (M highFloor : ℝ) (S : Finset ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E), (∀ l ∈ S, l ≤ N) →
      ∀ (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
      ∀ (second : Bool) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ),
      (∀ k l m, Measurable (w k l m)) → (∀ k l m z, ‖w k l m z‖ ≤ 1) →
      ∀ (c : ℝ → WaveVector → ComplexVelocity) (retained : Finset OwnershipSpatialSourceIndex),
      ∀ {r s b : ℝ}, ∀ hrs : r < s, ∀ (G F : Lp PhysicalPeriodicSource 2 (ownershipTimeMeasure r s)),
      ∀ B V δ : ℝ, 0 ≤ B → 0 ≤ V → 0 ≤ δ →
      (∀ᵐ t ∂ownershipTimeMeasure r s, G t = periodicFloorHighResidualSourceTest M S N E hE₀ a ha ha₁ second w (c t) highFloor) →
      let D := retainedRegistryInputModes N E
      let Dₗ := D.filter (fun n => frequencyMagnitude n ≤ M)
      let Dₕ := D.filter (fun n => highFloor < frequencyMagnitude n)
      let d (t : ℝ) (n : WaveVector) := if n ∈ D then c t n else 0
      (∀ᵐ t ∂ownershipTimeMeasure r s, ∀ i,
        ‖periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ (d t) i‖ ≤ V) →
      (∀ z ∈ retained,
        let lo := ownershipInverseGradientPacket Dₗ (if second then z.1 else z.2)
        let hi := ownershipInverseGradientPacket Dₕ (if second then z.2 else z.1)
        let f := periodicSolenoidalSectionSignal E hE₀ hi
        (∀ i, ‖periodicSolenoidalSectionSignal E hE₀ lo i‖ ≤ B) ∧
        16 * (∑ i : Fin 3, ∫ x, (1 - a x) ^ 2 * ‖periodicDyadicGaussianIsometry (f i) x‖ ^ 2
          ∂periodicMultiscaleMeasure) ≤ δ ^ 2) →
      let η := C * B * V * δ * Real.sqrt ((retained.card : ℝ) * (s - r))
      0 < b → b ≤ ‖⟪G, F⟫_ℂ‖ → ε * ‖G‖ * ‖F‖ + η * ‖F‖ ≤ b / 4 →
      let D₀ := if second then Dₗ else Dₕ
      let D₁ := if second then Dₕ else Dₗ
      ∃ P : Finset OwnershipInteractionPacketIndex,
        (∀ z ∈ P, z.2 ∈ J ∧ z.2 ∉ retained ∧
          (ownershipInputPacketModes z.2.1 ∩ D₀).Nonempty ∧ (ownershipInputPacketModes z.2.2 ∩ D₁).Nonempty) ∧
        (b / 2) ^ 2 ≤ ‖G‖ ^ 2 * ∑ z ∈ P, ‖ownershipInteractionPacketAnalysis hrs F z‖ ^ 2 := by
  classical
  obtain ⟨C, hC, hcoeff⟩ := exists_norm_inner_periodicFloorHighResidualSourceTest_le_of_retention N
  let U := annularCutoffModes (4 * periodicDyadicScale (N : ℤ))
  obtain ⟨J, hJ⟩ := exists_finite_ownership_packet_spatial_registry_of_small_excluded_power (sourceInputPairs U) hε
  refine ⟨C, hC, J, ?_⟩
  intro M highFloor S E hE₀ hS a ha ha₁ second w hw hw₁ c retained r s b hrs G F B V δ hB hV hδ hG
    D Dₗ Dₕ d hv hretained η hb hcharge herror D₀ D₁
  have hDU : D ⊆ U := retainedRegistryInputModes_subset_cutoff N E hE₀
  have hsupport : ∀ᵐ t ∂ownershipTimeMeasure r s, ∀ z ∉ sourceInputPairs U,
      physicalPeriodicSourceBasis.repr (G t) z = 0 := by
    filter_upwards [hG] with t ht z hz
    rw [ht]
    apply periodicFloorHighResidualSourceTest_repr_eq_zero_of_notMem M highFloor S N E hE₀ a ha ha₁ second w (c t) z
    intro hm
    obtain ⟨h₀, h₁⟩ := mem_sourceInputPairs.mp hm
    exact hz (mem_sourceInputPairs.mpr ⟨hDU h₀, hDU h₁⟩)
  let B₁ := C * B * V * δ
  have hB₁ : 0 ≤ B₁ := by dsimp only [B₁]; positivity
  have hc : ∀ᵐ t ∂ownershipTimeMeasure r s, ∀ z ∈ retained,
      ‖physicalSourcePacketAnalysis (G t) z‖ ≤ B₁ := by
    filter_upwards [hG, hv] with t ht hvt z hz
    rw [ht, physicalSourcePacketAnalysis_apply, ← inner_conj_symm, Complex.norm_conj]
    exact hcoeff M highFloor S E hE₀ hS a ha ha₁ second w hw hw₁ (c t) z B V δ hB hV hδ (hretained z hz).1 hvt (hretained z hz).2
  let μ := ownershipTimeMeasure r s
  have hμ : μ.real univ = s - r := by
    change (volume.restrict (Ioc r s)).real univ = s - r
    rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hrs.le)]
  haveI : IsFiniteMeasure μ := by dsimp only [μ, ownershipTimeMeasure]; infer_instance
  have hmass : (∫ t, ∑ j ∈ retained, ‖physicalSourcePacketAnalysis (G t) j‖ ^ 2 ∂μ) ≤ η ^ 2 := by
    calc
      _ ≤ ∫ _ : ℝ, (retained.card : ℝ) * B₁ ^ 2 ∂μ := by
        apply integral_mono_of_nonneg (ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (integrable_const _)
        filter_upwards [hc] with t ht
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun j hj => pow_le_pow_left₀ (norm_nonneg _) (ht j hj) 2
      _ = _ := by
        rw [integral_const, hμ, smul_eq_mul]
        change (s - r) * ((retained.card : ℝ) * B₁ ^ 2) = (B₁ * Real.sqrt ((retained.card : ℝ) * (s - r))) ^ 2
        rw [mul_pow B₁ (Real.sqrt ((retained.card : ℝ) * (s - r))) 2,
          Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hrs.le))]
        ring
  let meetsInputs (z : OwnershipSpatialSourceIndex) :=
    (ownershipInputPacketModes z.1 ∩ D₀).Nonempty ∧ (ownershipInputPacketModes z.2 ∩ D₁).Nonempty
  let A : Set OwnershipSpatialSourceIndex := {z | z ∉ retained ∧ meetsInputs z}
  let Jinputs := (D₀.product (Finset.univ : Finset (Fin 3))).product (D₁.product (Finset.univ : Finset (Fin 3)))
  have hJinputs (i : PeriodicSourceIndex) (hi : i ∈ Jinputs) : i.1.1 ∈ D₀ ∧ i.2.1 ∈ D₁ := by
    obtain ⟨h₀, h₁⟩ := Finset.mem_product.mp hi
    exact ⟨(Finset.mem_product.mp h₀).1, (Finset.mem_product.mp h₁).1⟩
  have hzero (z : OwnershipInteractionPacketIndex) (hz : ¬meetsInputs z.2) :
      ownershipInteractionPacketAnalysis hrs G z = 0 := by
    rw [ownershipInteractionPacketAnalysis_apply hrs, L2.inner_def]
    refine (integral_congr_ae ?_).trans (show (∫ _ : ℝ, (0 : ℂ) ∂ownershipTimeMeasure r s) = 0 by simp)
    filter_upwards [hG, ownershipInteractionPacketAtom_ae (r := r) (s := s) z] with t ht hAtom
    rw [hAtom, ht, inner_smul_left]
    rw [inner_physicalSourcePacketAtom_eq_zero_of_disjoint_input_support D₀ D₁ Jinputs hJinputs _ ?_ z.2 hz, mul_zero]
    intro i hi
    cases second <;> exact finitePeriodicSourceTest_one_repr_eq_zero_of_notMem _ _ i hi
  have hη : 0 ≤ η := mul_nonneg hB₁ (Real.sqrt_nonneg _)
  have hdiscarded (Q : Finset OwnershipInteractionPacketIndex) (hQ : ∀ z ∈ Q, z.2 ∉ A) :
      ∑ z ∈ Q, ‖ownershipInteractionPacketAnalysis hrs G z‖ ^ 2 ≤ η ^ 2 := by
    let Qret := Q.filter (fun z => z.2 ∈ retained)
    have hsum : (∑ z ∈ Qret, ‖ownershipInteractionPacketAnalysis hrs G z‖ ^ 2) =
        ∑ z ∈ Q, ‖ownershipInteractionPacketAnalysis hrs G z‖ ^ 2 := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro z hz hzn
      have hnret : z.2 ∉ retained := fun h => hzn (Finset.mem_filter.mpr ⟨hz, h⟩)
      have hbad : ¬meetsInputs z.2 := fun hm => hQ z hz ⟨hnret, hm⟩
      rw [hzero z hbad, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    rw [← hsum]
    exact (sum_selected_ownership_analysis_sq_le_spatial hrs G Qret retained
      (fun _ hz => (Finset.mem_filter.mp hz).2)).trans hmass
  exact hJ hrs G F hsupport A η hη hdiscarded hb hcharge herror

end NavierStokes
