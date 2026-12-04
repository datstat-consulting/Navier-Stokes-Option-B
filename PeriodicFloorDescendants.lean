import PeriodicFloorSaturation
import AnnularRecurrentParent

/-!
# First crossings of the floor remainder

A crossing of the full remainder either charges the two-low interaction
or reaches a high residual whose retained inputs can be excluded. In the
second case the emitted cluster adds an input to the active register.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

local notation "Phase" => PeriodicFramePhase
local notation "PacketPoint" => PacketTorus × WaveVector
local notation "PacketTriple" => PacketPoint × PacketPoint × PacketPoint

/-- The two inputs below the floor in the finite remainder source. -/
noncomputable def periodicFloorLowLowSourceTest (M : ℝ) (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector)
    (hE₀ : (0 : WaveVector) ∉ E) (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (c : WaveVector → ComplexVelocity) : PhysicalPeriodicSource :=
  let D := retainedRegistryInputModes N E
  let low := (D.filter (fun n => frequencyMagnitude n ≤ M)).product (Finset.univ : Finset (Fin 3))
  let d (n : WaveVector) := if n ∈ D then c n else 0
  let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
  let F := periodicSolenoidalSectionLinear E hE₀
  finitePeriodicSourceTest 1 (low.product low) (periodicSectionSourceKernel S F F v w)

/-- Localize both below-floor input profiles in the enlarged hull while
    keeping the original receiver and selector. -/
noncomputable def periodicFloorLowLowLocalizedSourceTest (M : ℝ) (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector)
    (hE₀ : (0 : WaveVector) ∉ E) (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (b : Phase → ℝ) (hb : Measurable b) (hb₁ : ∀ z, |b z| ≤ 1)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (c : WaveVector → ComplexVelocity) : PhysicalPeriodicSource :=
  let D := retainedRegistryInputModes N E
  let low := D.filter (fun n => frequencyMagnitude n ≤ M)
  let d (n : WaveVector) := if n ∈ D then c n else 0
  let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
  let L := periodicLocalizedSectionLinear E hE₀ b hb hb₁
  finitePeriodicSourceTest 1 (sourceInputPairs low) (periodicSectionSourceKernel S L L v w)

/-- On the below-floor source cut, using the patched mask in both inputs
    gives the same source as the auxiliary input hull. -/
theorem periodicFloorLowLowLocalizedSourceTest_eq_patched
    (K : Finset ℤ) (M : ℝ) (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a b : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1) (hb : Measurable b) (hb₁ : ∀ z, |b z| ≤ 1)
    (haK : ∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) (hbK : ∀ k ∉ K, ∀ z : PacketPoint, b (k, z) = 0)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (c : WaveVector → ComplexVelocity) :
    periodicFloorLowLowLocalizedSourceTest M S N E hE₀ a ha ha₁ (periodicFloorPatchedMask M a b)
      (periodicFloorPatchedMask_measurable M ha hb) (periodicFloorPatchedMask_abs_le_one M ha₁ hb₁) w c =
    periodicFloorLowLowLocalizedSourceTest M S N E hE₀ a ha ha₁ b hb hb₁ w c := by
  classical
  let D := retainedRegistryInputModes N E
  let low := D.filter (fun n => frequencyMagnitude n ≤ M)
  let d (n : WaveVector) := if n ∈ D then c n else 0
  let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
  let L := periodicLocalizedSectionLinear E hE₀ b hb hb₁
  let patched := periodicLocalizedSectionLinear E hE₀ (periodicFloorPatchedMask M a b)
    (periodicFloorPatchedMask_measurable M ha hb) (periodicFloorPatchedMask_abs_le_one M ha₁ hb₁)
  let plane (p : WaveVector × Fin 3) (n : WaveVector) : ComplexVelocity := if n = p.1 then Pi.single p.2 1 else 0
  have hplane (p : WaveVector × Fin 3) (hp : p.1 ∈ low) : patched (plane p) = L (plane p) := by
    have hc (n : WaveVector) (hn : M < frequencyMagnitude n) : plane p n = 0 :=
      if_neg fun (h : n = p.1) => hn.not_ge (h.symm ▸ (Finset.mem_filter.mp hp).2)
    have hmodes := periodicDyadicLerayLocalizedModes_floorPatched_eq_new_of_low_input K M E hE₀ a b ha ha₁ hb hb₁ haK hbK _ hc
    simp only [patched, L, periodicLocalizedSectionLinear_apply]
    funext i
    apply Subtype.ext
    change periodicModeSynthesis E (fun n => periodicDyadicLerayLocalizedModes E (periodicFloorPatchedMask M a b)
      (periodicFloorPatchedMask_measurable M ha hb) (periodicFloorPatchedMask_abs_le_one M ha₁ hb₁) (plane p) n i) =
      periodicModeSynthesis E (fun n => periodicDyadicLerayLocalizedModes E b hb hb₁ (plane p) n i)
    rw [hmodes]
  change finitePeriodicSourceTest 1 (sourceInputPairs low) (periodicSectionSourceKernel S patched patched v w) =
    finitePeriodicSourceTest 1 (sourceInputPairs low) (periodicSectionSourceKernel S L L v w)
  simp only [finitePeriodicSourceTest_one_eq_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hk : periodicSectionSourceKernel S patched patched v w z = periodicSectionSourceKernel S L L v w z := by
    change periodicDyadicConvectionAnalysisSum S ![patched (plane z.1), patched (plane z.2), v] w =
      periodicDyadicConvectionAnalysisSum S ![L (plane z.1), L (plane z.2), v] w
    rw [hplane z.1 (mem_sourceInputPairs.mp hz).1, hplane z.2 (mem_sourceInputPairs.mp hz).2]
  let synthesize (q : ℂ) : PhysicalPeriodicSource := ((starRingEnd ℂ) q /
    ((frequencyMagnitude z.1.1 : ℂ) * (frequencyMagnitude z.2.1 : ℂ))) • physicalPeriodicSourceBasis z
  exact congrArg synthesize hk

set_option maxHeartbeats 900000 in
theorem SolvesOn.floorLowLowLocalizedSourceTest_pairing
    {T ν t : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ht : t ∈ Ico 0 T)
    (M : ℝ) (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a b : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1) (hb : Measurable b) (hb₁ : ∀ z, |b z| ≤ 1)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ k l m, Measurable (w k l m)) (hw₁ : ∀ k l m z, ‖w k l m z‖ ≤ 1) :
    let c := velocityFourierCoeff (fun x => u (x, t))
    let D := retainedRegistryInputModes N E
    let low := D.filter (fun n => frequencyMagnitude n ≤ M)
    let d (n : WaveVector) := if n ∈ D then c n else 0
    let lowVelocity (n : WaveVector) := if n ∈ low then c n else 0
    let f := periodicLerayLocalizedSectionSignal E hE₀ b hb hb₁ lowVelocity
    let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
    ⟪periodicFloorLowLowLocalizedSourceTest M S N E hE₀ a ha ha₁ b hb hb₁ w c, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ =
      periodicDyadicConvectionAnalysisSum S ![f, f, v] w := by
  intro c D low d lowVelocity f v
  have hlow₀ : (0 : WaveVector) ∉ low := fun h => hE₀ (Finset.filter_subset _ _ (Finset.filter_subset _ _ h))
  let L := periodicLocalizedSectionLinear E hE₀ b hb hb₁
  change ⟪finitePeriodicSourceTest 1 (sourceInputPairs low) (periodicSectionSourceKernel S L L v w),
    normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ = _
  rw [show f = L lowVelocity from (periodicLocalizedSectionLinear_apply E hE₀ b hb hb₁ lowVelocity).symm]
  exact hu.periodicSectionInputAnalysisSum_eq_inner_finiteSourceTest ht S low low hlow₀ hlow₀ L L v w hw hw₁

theorem periodicDyadicConvectionAnalysisSum_add_first (S : Finset ℕ)
    (f g h v : Fin 3 → PeriodicMeanZeroL2) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ)
    (hw : ∀ a b c, Measurable (w a b c)) (hw₁ : ∀ a b c z, ‖w a b c z‖ ≤ 1) :
    periodicDyadicConvectionAnalysisSum S ![f + g, h, v] w =
      periodicDyadicConvectionAnalysisSum S ![f, h, v] w + periodicDyadicConvectionAnalysisSum S ![g, h, v] w := by
  let J : Fin 3 → Finset (Fin 2) := ![Finset.univ, {0}, {0}]
  let F : Fin 3 → Fin 2 → Fin 3 → PeriodicMeanZeroL2 := ![![f, g], fun _ => h, fun _ => v]
  have hwork := periodicDyadicConvectionAnalysisSum_sum_smul S J (fun _ _ => 1) F w hw hw₁
  have hF : (fun i => ∑ x ∈ J i, (1 : ℂ) • F i x) = ![f + g, h, v] := by
    funext i
    fin_cases i <;> simp [J, F, Fin.sum_univ_two]
  rw [hF] at hwork
  simpa [J, F, Fin.sum_univ_two] using hwork

private theorem periodicDyadicConvectionAnalysisSum_add_receiver_one (S : Finset ℕ)
    (f g v₀ v₁ : Fin 3 → PeriodicMeanZeroL2) :
    periodicDyadicConvectionAnalysisSum S ![f, g, v₀ + v₁] (fun _ _ _ _ => 1) =
      periodicDyadicConvectionAnalysisSum S ![f, g, v₀] (fun _ _ _ _ => 1) +
      periodicDyadicConvectionAnalysisSum S ![f, g, v₁] (fun _ _ _ _ => 1) := by
  let J : Fin 3 → Finset (Fin 2) := ![{0}, {0}, Finset.univ]
  let F : Fin 3 → Fin 2 → Fin 3 → PeriodicMeanZeroL2 := ![fun _ => f, fun _ => g, ![v₀, v₁]]
  have hwork := periodicDyadicConvectionAnalysisSum_sum_smul S J (fun _ _ => 1) F (fun _ _ _ _ => 1)
    (fun _ _ _ => measurable_const) (fun _ _ _ _ => by simp)
  have hF : (fun i => ∑ x ∈ J i, (1 : ℂ) • F i x) = ![f, g, v₀ + v₁] := by
    funext i
    fin_cases i <;> simp [J, F, Fin.sum_univ_two]
  rw [hF] at hwork
  simpa [J, F, Fin.sum_univ_two] using hwork

/-- At outputs through `R`, a mask supported above the floor sees only
    inputs in `(M, 4 * R]`. -/
theorem periodicDyadicLerayLocalizedModes_eq_band_input_of_low_output
    (K : Finset ℤ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (M R : ℝ)
    (hKM : ∀ k ∈ K, M ≤ periodicDyadicScale k)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (haK : ∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) (c : WaveVector → ComplexVelocity)
    (n : WaveVector) (hn : frequencyMagnitude n ≤ R) :
    let band (m : WaveVector) := if M < frequencyMagnitude m ∧ frequencyMagnitude m ≤ 4 * R then c m else 0
    periodicDyadicLerayLocalizedModes E a ha ha₁ c n = periodicDyadicLerayLocalizedModes E a ha ha₁ band n := by
  intro band
  by_cases hnE : n ∈ E
  · funext i
    let L := periodicLocalizedSectionLinear E hE₀ a ha ha₁
    have hz := localizedSection_coeff_eq_zero_of_no_input_on_output_shells K E hE₀ a ha ha₁ haK (c - band) i n
      (fun k hk hkn m hm => by
        have hlo := (hKM k hk).trans_lt (mem_periodicDyadicBandModes.mp hm).1
        have hhi : frequencyMagnitude m ≤ 4 * R := by
          linarith only [hn, (mem_periodicDyadicBandModes.mp hkn).1, (mem_periodicDyadicBandModes.mp hm).2]
        have hmBand : M < frequencyMagnitude m ∧ frequencyMagnitude m ≤ 4 * R := ⟨hlo, hhi⟩
        simp only [band, if_pos hmBand, Pi.sub_apply, sub_self])
    rw [← periodicLocalizedSectionLinear_apply, L.map_sub] at hz
    have hL (d : WaveVector → ComplexVelocity) : L d = periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d :=
      periodicLocalizedSectionLinear_apply E hE₀ a ha ha₁ d
    rw [Pi.sub_apply, Submodule.coe_sub, hL c, hL band] at hz
    change UnitAddTorus.mFourierCoeff
      (periodicModeSynthesis E (fun m => periodicDyadicLerayLocalizedModes E a ha ha₁ c m i) -
        periodicModeSynthesis E (fun m => periodicDyadicLerayLocalizedModes E a ha ha₁ band m i)) n = 0 at hz
    rw [mFourierCoeff_eq_inner_basis, inner_sub_right, ← mFourierCoeff_eq_inner_basis, ← mFourierCoeff_eq_inner_basis,
      mFourierCoeff_periodicModeSynthesis, mFourierCoeff_periodicModeSynthesis, if_pos hnE, if_pos hnE] at hz
    exact sub_eq_zero.mp hz
  · simp [periodicDyadicLerayLocalizedModes, hnE]

/-- The patched velocity splits according to the raw input cut. Its
    below-floor part can use the auxiliary mask. -/
theorem periodicFloorPatchedModes_eq_low_add_high
    (K : Finset ℤ) (M : ℝ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a b : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1) (hb : Measurable b) (hb₁ : ∀ z, |b z| ≤ 1)
    (haK : ∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) (hbK : ∀ k ∉ K, ∀ z : PacketPoint, b (k, z) = 0)
    (c : WaveVector → ComplexVelocity) :
    let patch := periodicFloorPatchedMask M a b
    let hp := periodicFloorPatchedMask_measurable M ha hb
    let hp₁ := periodicFloorPatchedMask_abs_le_one M ha₁ hb₁
    let patched := periodicDyadicLerayLocalizedModes E patch hp hp₁
    let high (n : WaveVector) := if frequencyMagnitude n ≤ M then 0 else c n
    patched c = periodicDyadicLerayLocalizedModes E b hb hb₁ (lowInputModes M c) + patched high := by
  intro patch hp hp₁ patched high
  let low := lowInputModes M c
  have hsplit : low + high = c := by
    funext n
    by_cases hn : frequencyMagnitude n ≤ M <;> simp [low, high, lowInputModes, hn]
  have hlow := periodicDyadicLerayLocalizedModes_floorPatched_eq_new_of_low_input K M E hE₀ a b ha ha₁ hb hb₁
    haK hbK low (fun n hn => if_neg hn.not_ge)
  rw [← hlow]
  exact (congrArg patched hsplit).symm.trans (periodicDyadicLerayLocalizedModes_add_input E hE₀ patch hp hp₁ low high)

/-- After the localized below-floor input is removed from the receiver
    correction, the remaining change comes from inputs in `(M, 4 * M)`. -/
theorem periodicFloorPatchedReceiver_sub_low_eq_band
    (K K' : Finset ℤ) (hK : K ⊆ K') (M : ℝ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a b : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1) (hb : Measurable b) (hb₁ : ∀ z, |b z| ≤ 1)
    (hKM : ∀ k ∈ K, M ≤ periodicDyadicScale k)
    (haK : ∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) (hbK : ∀ k ∉ K', ∀ z : PacketPoint, b (k, z) = 0)
    (c : WaveVector → ComplexVelocity) :
    let patch := periodicFloorPatchedMask M a b
    let hp := periodicFloorPatchedMask_measurable M ha hb
    let hp₁ := periodicFloorPatchedMask_abs_le_one M ha₁ hb₁
    let old := periodicDyadicLerayLocalizedModes E a ha ha₁
    let patched := periodicDyadicLerayLocalizedModes E patch hp hp₁
    let low := periodicDyadicLerayLocalizedModes E b hb hb₁ (lowInputModes M c)
    let band (n : WaveVector) := if M < frequencyMagnitude n ∧ frequencyMagnitude n < 4 * M then c n else 0
    patched c - old c - low = patched band - old band := by
  intro patch hp hp₁ old patched low band
  let hi (n : WaveVector) := if frequencyMagnitude n ≤ M then 0 else c n
  let tail (n : WaveVector) := if 4 * M ≤ frequencyMagnitude n then hi n else 0
  have hhigh : band + tail = hi := by
    funext n
    by_cases hn : frequencyMagnitude n ≤ M <;> by_cases htail : 4 * M ≤ frequencyMagnitude n <;>
      simp [band, tail, hi, hn, htail, not_lt_of_ge, lt_of_not_ge]
  have haK' (k : ℤ) (hk : k ∉ K') (z : PacketPoint) : a (k, z) = 0 :=
    haK k (fun h => hk (hK h)) z
  have htail : patched tail = old tail :=
    periodicDyadicLerayLocalizedModes_floorPatched_eq_old_of_high_input K' M E hE₀ a b ha ha₁ hb hb₁ haK' hbK tail
      (fun n hn => if_neg hn.not_ge)
  have hold : old c = old hi := by
    have h := periodicLerayLocalizedSectionSignal_eq_remove_low_input K E hE₀ M hKM a ha ha₁ haK c
    funext n i
    by_cases hn : n ∈ E
    · have hcoeff := congrArg (fun f : Fin 3 → PeriodicMeanZeroL2 =>
        UnitAddTorus.mFourierCoeff (f i : PeriodicSignalL2) n) h
      change UnitAddTorus.mFourierCoeff (periodicModeSynthesis E (fun m => old c m i)) n =
        UnitAddTorus.mFourierCoeff (periodicModeSynthesis E (fun m => old hi m i)) n at hcoeff
      simpa only [mFourierCoeff_periodicModeSynthesis, if_pos hn] using hcoeff
    · simp [old, periodicDyadicLerayLocalizedModes, hn]
  have hpatched : patched c = low + patched hi :=
    periodicFloorPatchedModes_eq_low_add_high K' M E hE₀ a b ha ha₁ hb hb₁ haK' hbK c
  have hpatched_hi : patched hi = patched band + patched tail :=
    (congrArg patched hhigh).symm.trans (periodicDyadicLerayLocalizedModes_add_input E hE₀ patch hp hp₁ band tail)
  have hold_hi : old hi = old band + old tail :=
    (congrArg old hhigh).symm.trans (periodicDyadicLerayLocalizedModes_add_input E hE₀ a ha ha₁ band tail)
  rw [hpatched, hold, hpatched_hi, hold_hi, htail]
  abel

set_option maxHeartbeats 2500000 in
/-- On the patched hull the four low and high input pairings over the old
    receiver balance the two signed terms from the change of receiver.
    The added receiver has no Fourier support at or above four times the floor. -/
theorem exists_periodicFloorPatchedConvection_recombination
    (K : Finset ℤ) (M : ℝ) (initial : Finset ℕ) (E : Finset WaveVector)
    (hE₀ : (0 : WaveVector) ∉ E) (hER : ∀ n, -n ∈ E ↔ n ∈ E)
    (a b : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1) (hb : Measurable b) (hb₁ : ∀ z, |b z| ≤ 1)
    (haK : ∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) (hbK : ∀ k ∉ K, ∀ z : PacketPoint, b (k, z) = 0)
    (haR : ∀ k x q, a (k, (x, -q)) = a (k, (x, q))) (hbR : ∀ k x q, b (k, (x, -q)) = b (k, (x, q))) :
    ∃ S : Finset ℕ, initial ⊆ S ∧ ∀ c : WaveVector → ComplexVelocity, (∀ n, c (-n) = conjugateVelocity (c n)) →
      let patch := periodicFloorPatchedMask M a b
      let hp := periodicFloorPatchedMask_measurable M ha hb
      let hp₁ := periodicFloorPatchedMask_abs_le_one M ha₁ hb₁
      let lo (n : WaveVector) := if frequencyMagnitude n ≤ M then c n else 0
      let hi (n : WaveVector) := if frequencyMagnitude n ≤ M then 0 else c n
      let f := periodicLerayLocalizedSectionSignal E hE₀ b hb hb₁ lo
      let g := periodicLerayLocalizedSectionSignal E hE₀ patch hp hp₁ hi
      let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ c
      let full := periodicLerayLocalizedSectionSignal E hE₀ patch hp hp₁ c
      let added := full - v
      let patchedModes := periodicDyadicLerayLocalizedModes E patch hp hp₁ c
      let oldModes := periodicDyadicLerayLocalizedModes E a ha ha₁ c
      let addedModes := patchedModes - oldModes
      let nearModes (n : WaveVector) := if frequencyMagnitude n ≤ 8 * M then oldModes n else 0
      let near := periodicSolenoidalSectionSignal E hE₀ nearModes
      let work (f g v : Fin 3 → PeriodicMeanZeroL2) :=
        (periodicDyadicConvectionAnalysisSum S ![f, g, v] (fun _ _ _ _ => 1)).re
      (∀ i n, 4 * M ≤ frequencyMagnitude n → UnitAddTorus.mFourierCoeff (added i : PeriodicSignalL2) n = 0) ∧
      work v v added = (periodicConvectionWork E oldModes oldModes addedModes).re ∧
      work added added near = (periodicConvectionWork E addedModes addedModes nearModes).re ∧
      (work f f v + work f g v + work g f v + work g g v + work v v added - work added added near = 0) ∧
      let input (above : Bool) := if above then periodicDyadicLerayLocalizedModes E patch hp hp₁ hi
        else periodicDyadicLerayLocalizedModes E b hb hb₁ lo
      ∀ above₁ above₂ : Bool,
        work (if above₁ then g else f) (if above₂ then g else f) v =
          (periodicConvectionWork E (input above₁) (input above₂) oldModes).re := by
  classical
  obtain ⟨S, hS, hwork⟩ := exists_periodicConvectionAnalysisSum_eq_work_extending E hE₀ initial
  refine ⟨S, hS, ?_⟩
  intro c hc patch hp hp₁ lo hi f g v full added vp old δ oldNear near work
  have hvp (n : WaveVector) : waveDot n (vp n) = 0 := by
    unfold vp periodicDyadicLerayLocalizedModes
    split_ifs <;> simp
  have hvp₀ (n : WaveVector) (hn : n ∉ E) : vp n = 0 := if_neg hn
  have hold (n : WaveVector) : waveDot n (old n) = 0 := by
    unfold old periodicDyadicLerayLocalizedModes
    split_ifs <;> simp
  have hold₀ (n : WaveVector) (hn : n ∉ E) : old n = 0 := if_neg hn
  have hδ (n : WaveVector) : waveDot n (δ n) = 0 := by simp [δ, hvp, hold]
  have hδ₀ (n : WaveVector) (hn : n ∉ E) : δ n = 0 := by simp [δ, hvp₀ n hn, hold₀ n hn]
  have hδhigh (n : WaveVector) (hn : 4 * M ≤ frequencyMagnitude n) : δ n = 0 := by
    have h : vp n = old n :=
      periodicDyadicLerayLocalizedModes_floorPatched_eq_old_of_high_output K M E hE₀ a b ha ha₁ hb hb₁ haK hbK c n hn
    simp only [δ, Pi.sub_apply, h, sub_self]
  have hvpR (n : WaveVector) : vp (-n) = conjugateVelocity (vp n) :=
    periodicDyadicLerayLocalizedModes_reflect E hER hE₀ patch hp hp₁ (periodicFloorPatchedMask_reflect M haR hbR) c hc n
  have holdR (n : WaveVector) : old (-n) = conjugateVelocity (old n) :=
    periodicDyadicLerayLocalizedModes_reflect E hER hE₀ a ha ha₁ haR c hc n
  have hδR (n : WaveVector) : δ (-n) = conjugateVelocity (δ n) := by simp [δ, hvpR, holdR]
  have hsignal : periodicSolenoidalSectionSignal E hE₀ vp = full := by
    funext i
    apply Subtype.ext
    change periodicModeSynthesis E (fun n => lerayMode n (vp n) i) = periodicModeSynthesis E (fun n => vp n i)
    simp only [lerayMode_of_solenoidal (hvp _)]
  have holdSignal : periodicSolenoidalSectionSignal E hE₀ old = v := by
    funext i
    apply Subtype.ext
    change periodicModeSynthesis E (fun n => lerayMode n (old n) i) = periodicModeSynthesis E (fun n => old n i)
    simp only [lerayMode_of_solenoidal (hold _)]
  have haddedSignal : periodicSolenoidalSectionSignal E hE₀ δ = added := by
    funext i
    apply Subtype.ext
    change periodicModeSynthesis E (fun n => lerayMode n (δ n) i) =
      periodicModeSynthesis E (fun n => vp n i) - periodicModeSynthesis E (fun n => old n i)
    simp only [show ∀ n, lerayMode n (δ n) = δ n from fun n => lerayMode_of_solenoidal (hδ n)]
    simp only [periodicModeSynthesis, δ, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
  have hpair (x y z : WaveVector → ComplexVelocity)
      (hx₀ : ∀ n ∉ E, x n = 0) (hy₀ : ∀ n ∉ E, y n = 0) (hz₀ : ∀ n ∉ E, z n = 0)
      (hx : ∀ n, waveDot n (x n) = 0) (hy : ∀ n, waveDot n (y n) = 0) (hz : ∀ n, waveDot n (z n) = 0) :
      (periodicConvectionWork E x y z).re = work (periodicSolenoidalSectionSignal E hE₀ x)
        (periodicSolenoidalSectionSignal E hE₀ y) (periodicSolenoidalSectionSignal E hE₀ z) := by
    let c : Fin 3 → WaveVector → ComplexVelocity := ![x, y, z]
    have hc₀ (i : Fin 3) : ∀ n ∉ E, c i n = 0 := by
      fin_cases i
      · exact hx₀
      · exact hy₀
      · exact hz₀
    have hcD (i : Fin 3) : ∀ n, waveDot n (c i n) = 0 := by
      fin_cases i
      · exact hx
      · exact hy
      · exact hz
    have hfields : (fun i => periodicSolenoidalSectionSignal E hE₀ (c i)) =
        ![periodicSolenoidalSectionSignal E hE₀ x, periodicSolenoidalSectionSignal E hE₀ y, periodicSolenoidalSectionSignal E hE₀ z] := by
      funext i
      fin_cases i <;> rfl
    have h := hwork c hc₀ hcD
    rw [hfields] at h
    exact congrArg Complex.re h
  have hnear₀ (n : WaveVector) (hn : n ∉ E) : oldNear n = 0 := by simp [oldNear, hold₀ n hn]
  have hnear (n : WaveVector) : waveDot n (oldNear n) = 0 := by
    by_cases hn : frequencyMagnitude n ≤ 8 * M <;> simp [oldNear, hn, hold]
  have hnearWork := hpair δ δ oldNear hδ₀ hδ₀ hnear₀ hδ hδ hnear
  rw [haddedSignal, show periodicSolenoidalSectionSignal E hE₀ oldNear = near from rfl] at hnearWork
  have hcorrection : work full full added = work v v added - work added added near := by
    have h := re_periodicConvectionWork_added_receiver E old δ hold₀ hδ₀ holdR hδR hold hδ
    have hsplit : old + δ = vp := by simp [δ]
    have hcut : periodicConvectionWork E δ δ old = periodicConvectionWork E δ δ oldNear := by
      have hlow (n : WaveVector) (hn : 4 * M < frequencyMagnitude n) : δ n = 0 := hδhigh n hn.le
      simpa only [oldNear, show 4 * M + 4 * M = 8 * M by ring] using
        periodicConvectionWork_eq_cut_receiver_of_low_inputs E δ δ old hlow hlow
    have hcutRe := congrArg Complex.re hcut
    rw [hsplit, hpair vp vp δ hvp₀ hvp₀ hδ₀ hvp hvp hδ,
      hpair old old δ hold₀ hold₀ hδ₀ hold hold hδ, hcutRe, hnearWork,
      hsignal, holdSignal, haddedSignal] at h
    exact h
  have hsum : f + g = full := by
    let L := periodicLocalizedSectionLinear E hE₀ patch hp hp₁
    have hlo (n : WaveVector) (hn : M < frequencyMagnitude n) : lo n = 0 := if_neg hn.not_ge
    have hmodes := periodicDyadicLerayLocalizedModes_floorPatched_eq_new_of_low_input K M E hE₀ a b ha ha₁ hb hb₁ haK hbK lo hlo
    have hlf : L lo = f := by
      rw [periodicLocalizedSectionLinear_apply]
      funext i
      apply Subtype.ext
      change periodicModeSynthesis E (fun n => periodicDyadicLerayLocalizedModes E patch hp hp₁ lo n i) =
        periodicModeSynthesis E (fun n => periodicDyadicLerayLocalizedModes E b hb hb₁ lo n i)
      rw [hmodes]
    have hc' : lo + hi = c := by
      funext n
      by_cases hn : frequencyMagnitude n ≤ M <;> simp [lo, hi, hn]
    calc
      f + g = L lo + L hi := congrArg₂ (· + ·) hlf.symm (periodicLocalizedSectionLinear_apply E hE₀ patch hp hp₁ hi).symm
      _ = L (lo + hi) := (L.map_add _ _).symm
      _ = full := by rw [hc', periodicLocalizedSectionLinear_apply]
  have hzero : work full full full = 0 := by
    have h := hpair vp vp vp hvp₀ hvp₀ hvp₀ hvp hvp hvp
    rw [hsignal] at h
    have hphysical : (periodicConvectionWork E vp vp vp).re = 0 := by
      simpa only [periodicConvectionWork, Complex.re_sum] using
        re_inner_periodicDyadicLeray_internalConvection_eq_zero E hER hE₀ patch hp hp₁
          (periodicFloorPatchedMask_reflect M haR hbR) c hc
    exact h.symm.trans hphysical
  have hreceiverWorkPhysical := hpair old old δ hold₀ hold₀ hδ₀ hold hold hδ
  rw [holdSignal, haddedSignal] at hreceiverWorkPhysical
  refine ⟨?_, hreceiverWorkPhysical.symm, hnearWork.symm, ?_, ?_⟩
  · intro i n hn
    rw [← haddedSignal]
    change UnitAddTorus.mFourierCoeff (periodicModeSynthesis E (fun m => lerayMode m (δ m) i)) n = 0
    simp [mFourierCoeff_periodicModeSynthesis, hδhigh n hn]
  · have hreceiver : v + added = full := by simp [added]
    have hreceiverWork : work full full full = work full full v + work full full added := by
      have h := congrArg Complex.re (periodicDyadicConvectionAnalysisSum_add_receiver_one S full full v added)
      rw [hreceiver, Complex.add_re] at h
      exact h
    have hinputs : work full full v = work f f v + work f g v + work g f v + work g g v := by
      have hm : ∀ k l m : ℕ, Measurable (fun _ : PacketTriple => (1 : ℂ)) := fun _ _ _ => measurable_const
      have hw : ∀ (k l m : ℕ) (_ : PacketTriple), ‖(1 : ℂ)‖ ≤ 1 := fun _ _ _ _ => by simp
      dsimp only [work]
      rw [← hsum, periodicDyadicConvectionAnalysisSum_add_first S f g (f + g) v _ hm hw,
        periodicDyadicConvectionAnalysisSum_add_second S f f g v _ hm hw,
        periodicDyadicConvectionAnalysisSum_add_second S g f g v _ hm hw]
      simp only [Complex.add_re, add_assoc]
    rw [hinputs, hcorrection, ← add_sub_assoc] at hreceiverWork
    exact hreceiverWork.symm.trans hzero
  · intro input above₁ above₂
    have hinput₀ (above : Bool) (n : WaveVector) (hn : n ∉ E) : input above n = 0 := by cases above <;> exact if_neg hn
    have hinputD (above : Bool) (n : WaveVector) : waveDot n (input above n) = 0 := by
      cases above <;> (change waveDot n (periodicDyadicLerayLocalizedModes E _ _ _ _ n) = 0) <;>
        unfold periodicDyadicLerayLocalizedModes <;> split_ifs <;> simp
    have hinputSignal (above : Bool) : periodicSolenoidalSectionSignal E hE₀ (input above) = if above then g else f := by
      funext i
      apply Subtype.ext
      change periodicModeSynthesis E (fun n => lerayMode n (input above n) i) = _
      simp only [show ∀ n, lerayMode n (input above n) = input above n from fun n => lerayMode_of_solenoidal (hinputD above n)]
      cases above <;> rfl
    have h := hpair (input above₁) (input above₂) old (hinput₀ _) (hinput₀ _) hold₀ (hinputD _) (hinputD _) hold
    rw [hinputSignal, hinputSignal, holdSignal] at h
    exact h.symm

/-- Replacing both input slots leaves exactly the two mixed terms, with
    the same spectral cut and receiver in all three source tests. -/
theorem periodicFloorLowLowSourceTest_sub_localized_eq_mixed
    (M : ℝ) (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (b : Phase → ℝ) (hb : Measurable b) (hb₁ : ∀ z, |b z| ≤ 1)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ k l m, Measurable (w k l m))
    (hw₁ : ∀ k l m z, ‖w k l m z‖ ≤ 1) (c : WaveVector → ComplexVelocity) :
    let D := retainedRegistryInputModes N E
    let low := D.filter (fun n => frequencyMagnitude n ≤ M)
    let d (n : WaveVector) := if n ∈ D then c n else 0
    let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
    let mixed (second : Bool) := finitePeriodicSourceTest 1 (sourceInputPairs low)
      (periodicMixedSourceKernel S E hE₀ b hb hb₁ v second w)
    periodicFloorLowLowSourceTest M S N E hE₀ a ha ha₁ w c -
      periodicFloorLowLowLocalizedSourceTest M S N E hE₀ a ha ha₁ b hb hb₁ w c = mixed false + mixed true := by
  intro D low d v mixed
  let F := periodicSolenoidalSectionLinear E hE₀
  let L := periodicLocalizedSectionLinear E hE₀ b hb hb₁
  let J := sourceInputPairs low
  apply sub_eq_iff_eq_add.mpr
  change finitePeriodicSourceTest 1 J (periodicSectionSourceKernel S F F v w) =
    finitePeriodicSourceTest 1 J (periodicMixedSourceKernel S E hE₀ b hb hb₁ v false w) +
    finitePeriodicSourceTest 1 J (periodicMixedSourceKernel S E hE₀ b hb hb₁ v true w) +
    finitePeriodicSourceTest 1 J (periodicSectionSourceKernel S L L v w)
  simp only [finitePeriodicSourceTest_one_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  let plane (p : WaveVector × Fin 3) (n : WaveVector) : ComplexVelocity := if n = p.1 then Pi.single p.2 1 else 0
  let f₀ := F (plane z.1)
  let f₁ := F (plane z.2)
  let l₀ := L (plane z.1)
  let l₁ := L (plane z.2)
  let T (x y : Fin 3 → PeriodicMeanZeroL2) := periodicDyadicConvectionAnalysisSum S ![x, y, v] w
  let synthesize (q : ℂ) : PhysicalPeriodicSource :=
    ((starRingEnd ℂ) q / ((frequencyMagnitude z.1.1 : ℂ) * (frequencyMagnitude z.2.1 : ℂ))) •
      physicalPeriodicSourceBasis z
  change synthesize (T f₀ f₁) =
    synthesize (T (f₀ - l₀) f₁) + synthesize (T l₀ (f₁ - l₁)) + synthesize (T l₀ l₁)
  have h₀ : T f₀ f₁ = T (f₀ - l₀) f₁ + T l₀ f₁ := by
    simpa only [sub_add_cancel, T] using periodicDyadicConvectionAnalysisSum_add_first S (f₀ - l₀) l₀ f₁ v w hw hw₁
  have h₁ : T l₀ f₁ = T l₀ (f₁ - l₁) + T l₀ l₁ := by
    simpa only [sub_add_cancel, T] using periodicDyadicConvectionAnalysisSum_add_second S l₀ (f₁ - l₁) l₁ v w hw hw₁
  rw [h₀, h₁]
  simp only [synthesize, map_add, add_div, add_smul, add_assoc]

/-- With both packet inputs retained, the error in replacing them by
    their localized profiles is linear in the common deficit. -/
theorem exists_norm_inner_floorLowLowSourceTest_sub_localized_le (N₀ : ℕ) :
    ∃ C > (0 : ℝ), ∀ (K : Finset ℤ) (M : ℝ) (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector)
      (hE₀ : (0 : WaveVector) ∉ E), (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) → (∀ k ∈ S, k ≤ N₀) →
      ∀ (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
        (b : Phase → ℝ) (hb : Measurable b) (hb₁ : ∀ z, |b z| ≤ 1),
      (∀ k ∉ K, ∀ z : PacketPoint, b (k, z) = 0) →
      ∀ (w : ℕ → ℕ → ℕ → PacketTriple → ℂ), (∀ k l m, Measurable (w k l m)) → (∀ k l m z, ‖w k l m z‖ ≤ 1) →
      ∀ (c : WaveVector → ComplexVelocity) (z : OwnershipSpatialSourceIndex) (B V δ : ℝ),
      0 ≤ B → 0 ≤ V → 0 ≤ δ →
      let D := retainedRegistryInputModes N E
      let low := D.filter (fun n => frequencyMagnitude n ≤ M)
      let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ (fun n => if n ∈ D then c n else 0)
      (∀ i, ‖v i‖ ≤ V) →
      (∀ j, j = z.1 ∨ j = z.2 → ∀ i,
        ‖periodicSolenoidalSectionSignal E hE₀ (ownershipInverseGradientPacket low j) i‖ ≤ B ∧
        ‖periodicSolenoidalSectionSignal E hE₀ (ownershipInverseGradientPacket low j) i -
          periodicLerayLocalizedSectionSignal E hE₀ b hb hb₁ (ownershipInverseGradientPacket low j) i‖ ≤ δ) →
      ‖⟪periodicFloorLowLowSourceTest M S N E hE₀ a ha ha₁ w c -
        periodicFloorLowLowLocalizedSourceTest M S N E hE₀ a ha ha₁ b hb hb₁ w c, physicalSourcePacketAtom z⟫_ℂ‖ ≤
        C * B * V * δ := by
  classical
  obtain ⟨C, hC, hbound⟩ := exists_norm_inner_finiteMixedSourceTest_le_with_receiver N₀
  refine ⟨2 * (1 + C), by positivity, ?_⟩
  intro K M S N E hE₀ hK hS a ha ha₁ b hb hb₁ hbK w hw hw₁ c z B V δ hB hV hδ D low v hv hfit
  have hbound₀ := hbound K S E hE₀ hK hS b hb hb₁ hbK false w hw hw₁ low v z B V δ hB hV hδ
    (fun i => (hfit z.2 (Or.inr rfl) i).1) hv (fun i => (hfit z.1 (Or.inl rfl) i).2)
  have hbound₁ := hbound K S E hE₀ hK hS b hb hb₁ hbK true w hw hw₁ low v z B V δ hB hV hδ
    (fun i => (hfit z.1 (Or.inl rfl) i).1) hv (fun i => (hfit z.2 (Or.inr rfl) i).2)
  rw [periodicFloorLowLowSourceTest_sub_localized_eq_mixed M S N E hE₀ a ha ha₁ b hb hb₁ w hw hw₁ c, inner_add_left]
  refine ((norm_add_le _ _).trans (add_le_add hbound₀ hbound₁)).trans ?_
  calc
    _ = (2 * C) * B * V * δ := by ring
    _ ≤ _ := by gcongr; linarith

set_option maxHeartbeats 1500000 in
/-- Retention of all plane-wave inputs bounds the replacement error before
    spatial projection onto the marked packets. -/
theorem exists_norm_floorLowLowSourceTest_sub_localized_le
    (M : ℝ) (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) :
    ∃ C ≥ (0 : ℝ), ∀ (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
      (b : Phase → ℝ) (hb : Measurable b) (hb₁ : ∀ z, |b z| ≤ 1)
      (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (_hw : ∀ k l m, Measurable (w k l m))
      (_hw₁ : ∀ k l m z, ‖w k l m z‖ ≤ 1) (c : WaveVector → ComplexVelocity) {V δ : ℝ},
      0 ≤ V → 0 ≤ δ → δ ≤ 1 →
      let D := retainedRegistryInputModes N E
      let low := D.filter (fun n => frequencyMagnitude n ≤ M)
      let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ (fun n => if n ∈ D then c n else 0)
      (∀ i, ‖v i‖ ≤ V) →
      (∀ z ∈ low.product (Finset.univ : Finset (Fin 3)), ∀ i,
        ‖periodicSolenoidalSectionSignal E hE₀ (periodicSourcePlaneMode z) i -
          periodicLerayLocalizedSectionSignal E hE₀ b hb hb₁ (periodicSourcePlaneMode z) i‖ ≤ δ) →
      ‖periodicFloorLowLowSourceTest M S N E hE₀ a ha ha₁ w c -
        periodicFloorLowLowLocalizedSourceTest M S N E hE₀ a ha ha₁ b hb hb₁ w c‖ ≤ C * V * δ := by
  classical
  let low := (retainedRegistryInputModes N E).filter (fun n => frequencyMagnitude n ≤ M)
  let J := low.product (Finset.univ : Finset (Fin 3))
  let P := sourceInputPairs low
  let F := periodicSolenoidalSectionLinear E hE₀
  let B := 1 + ∑ p ∈ J, ∑ i : Fin 3, ‖F (periodicSourcePlaneMode p) i‖
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  let scale (z : PeriodicSourceIndex) : ℂ := (frequencyMagnitude z.1.1 : ℂ) * (frequencyMagnitude z.2.1 : ℂ)
  let weight (z : PeriodicSourceIndex) := ‖physicalPeriodicSourceBasis z‖ / ‖scale z‖
  obtain ⟨C, hC, hform⟩ := norm_periodicDyadicConvectionAnalysisSum_le_of_bounded_shells (S.sup id)
  refine ⟨(∑ z ∈ P, weight z) * (2 * C * B), by dsimp only [weight]; positivity, ?_⟩
  intro a ha ha₁ b hb hb₁ w hw hw₁ c V δ hV hδ hδ₁ D low' v hv hret
  let L := periodicLocalizedSectionLinear E hE₀ b hb hb₁
  let T (x y : Fin 3 → PeriodicMeanZeroL2) := periodicDyadicConvectionAnalysisSum S ![x, y, v] w
  let f (p : WaveVector × Fin 3) := F (periodicSourcePlaneMode p)
  let g (p : WaveVector × Fin 3) := L (periodicSourcePlaneMode p)
  have hinput (p : WaveVector × Fin 3) (hp : p ∈ J) (i : Fin 3) : ‖f p i‖ ≤ B - 1 := by
    have hi := Finset.single_le_sum (fun (j : Fin 3) _ => norm_nonneg (f p j)) (Finset.mem_univ i)
    have hp' : (∑ j : Fin 3, ‖f p j‖) ≤ ∑ q ∈ J, ∑ j : Fin 3, ‖f q j‖ :=
      Finset.single_le_sum (fun q _ => Finset.sum_nonneg fun j _ => norm_nonneg (f q j)) hp
    rw [show B - 1 = ∑ q ∈ J, ∑ j : Fin 3, ‖f q j‖ by dsimp only [B, f]; ring]
    exact hi.trans hp'
  have hfg (p : WaveVector × Fin 3) (hp : p ∈ J) (i : Fin 3) : ‖(f p - g p) i‖ ≤ δ := by
    simpa only [f, g, F, L, Pi.sub_apply, periodicSolenoidalSectionLinear_apply, periodicLocalizedSectionLinear_apply] using hret p hp i
  have hg (p : WaveVector × Fin 3) (hp : p ∈ J) (i : Fin 3) : ‖g p i‖ ≤ B := by
    have h := norm_sub_le (f p i) ((f p - g p) i)
    simp only [Pi.sub_apply, sub_sub_cancel] at h
    have he : ‖f p i - g p i‖ ≤ δ := hfg p hp i
    linarith only [h, hinput p hp i, he, hδ₁]
  have hT (x y : Fin 3 → PeriodicMeanZeroL2) {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
      (hx : ∀ i, ‖x i‖ ≤ X) (hy : ∀ i, ‖y i‖ ≤ Y) : ‖T x y‖ ≤ C * (X * Y * V) := by
    exact hform S ![x, y, v] w (fun k hk => Finset.le_sup (f := id) hk) hw₁ ![X, Y, V]
      (fun i => by fin_cases i <;> assumption) (fun i j => by fin_cases i <;> first | exact hx j | exact hy j | exact hv j)
  let A (z : PeriodicSourceIndex) := periodicSectionSourceKernel S F F v w z
  let Q (z : PeriodicSourceIndex) := periodicSectionSourceKernel S L L v w z
  have hkernel (z : PeriodicSourceIndex) (hz : z ∈ P) : ‖A z - Q z‖ ≤ (2 * C * B) * V * δ := by
    have hz₀ : z.1 ∈ J := (Finset.mem_product.mp hz).1
    have hz₁ : z.2 ∈ J := (Finset.mem_product.mp hz).2
    change ‖T (f z.1) (f z.2) - T (g z.1) (g z.2)‖ ≤ _
    have hdiff : T (f z.1) (f z.2) - T (g z.1) (g z.2) =
        T (f z.1 - g z.1) (f z.2) + T (g z.1) (f z.2 - g z.2) := by
      have h₀ : T (f z.1) (f z.2) = T (f z.1 - g z.1) (f z.2) + T (g z.1) (f z.2) := by
        simpa only [T, sub_add_cancel] using periodicDyadicConvectionAnalysisSum_add_first S (f z.1 - g z.1)
          (g z.1) (f z.2) v w hw hw₁
      have h₁ : T (g z.1) (f z.2) = T (g z.1) (f z.2 - g z.2) + T (g z.1) (g z.2) := by
        simpa only [T, sub_add_cancel] using periodicDyadicConvectionAnalysisSum_add_second S (g z.1) (f z.2 - g z.2)
          (g z.2) v w hw hw₁
      rw [h₀, h₁]
      abel
    rw [hdiff]
    refine ((norm_add_le _ _).trans (add_le_add
      (hT _ _ hδ hB (hfg _ hz₀) (fun i => (hinput _ hz₁ i).trans (sub_le_self _ zero_le_one)))
      (hT _ _ hB hδ (hg _ hz₀) (hfg _ hz₁)))).trans_eq ?_
    ring
  let synthesize (z : PeriodicSourceIndex) (x : ℂ) : PhysicalPeriodicSource :=
    ((starRingEnd ℂ) x / scale z) • physicalPeriodicSourceBasis z
  have hsum : periodicFloorLowLowSourceTest M S N E hE₀ a ha ha₁ w c -
      periodicFloorLowLowLocalizedSourceTest M S N E hE₀ a ha ha₁ b hb hb₁ w c =
        ∑ z ∈ P, synthesize z (A z - Q z) := by
    change finitePeriodicSourceTest 1 P A - finitePeriodicSourceTest 1 P Q = _
    rw [finitePeriodicSourceTest_one_eq_sum, finitePeriodicSourceTest_one_eq_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    change synthesize z (A z) - synthesize z (Q z) = _
    simp only [synthesize, map_sub, sub_div, sub_smul]
  rw [hsum]
  calc
    _ ≤ ∑ z ∈ P, ‖synthesize z (A z - Q z)‖ := norm_sum_le _ _
    _ ≤ ∑ z ∈ P, weight z * ((2 * C * B) * V * δ) := by
      apply Finset.sum_le_sum
      intro z hz
      have heq : ‖synthesize z (A z - Q z)‖ = weight z * ‖A z - Q z‖ := by
        simp only [synthesize, weight, norm_smul, norm_div, Complex.norm_conj]
        ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left (hkernel z hz) (by dsimp only [weight]; positivity)
    _ = (∑ z ∈ P, weight z) * ((2 * C * B) * V * δ) := (Finset.sum_mul _ _ _).symm
    _ = _ := by ring

/-- The two-low source written using its output strip and only the pairs
    with an input above one sixteenth of the floor. -/
noncomputable def periodicFloorLowLowBandSourceTest (M : ℝ) (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector)
    (hE₀ : (0 : WaveVector) ∉ E) (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (c : WaveVector → ComplexVelocity) : PhysicalPeriodicSource := by
  let D := retainedRegistryInputModes N E
  let low := (D.filter (fun n => frequencyMagnitude n ≤ M)).product (Finset.univ : Finset (Fin 3))
  let d (n : WaveVector) := if n ∈ D then c n else 0
  let strip := E.filter (fun n => M < frequencyMagnitude n ∧ frequencyMagnitude n ≤ 16 * M)
  let hstrip₀ : (0 : WaveVector) ∉ strip := fun h => hE₀ (Finset.filter_subset _ _ h)
  let v := periodicSolenoidalSectionSignal strip hstrip₀ (periodicDyadicLerayLocalizedModes E a ha ha₁ d)
  let F := periodicSolenoidalSectionLinear E hE₀
  exact finitePeriodicSourceTest 1 ((low.product low).filter (fun z =>
    M / 16 < max (frequencyMagnitude z.1.1) (frequencyMagnitude z.2.1))) (periodicSectionSourceKernel S F F v w)

set_option maxHeartbeats 1800000 in
/-- The whole source test, before pairing or taking marks, only sees
    the near-floor output strip and input pairs reaching the floor band. -/
theorem periodicFloorLowLowSourceTest_eq_bandSourceTest
    (M : ℝ) (K : Finset ℤ) (hKM : ∀ k ∈ K, M ≤ periodicDyadicScale k)
    (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (haK : ∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ k l m z, ‖w k l m z‖ ≤ 1) (c : WaveVector → ComplexVelocity) :
    periodicFloorLowLowSourceTest M S N E hE₀ a ha ha₁ w c =
      periodicFloorLowLowBandSourceTest M S N E hE₀ a ha ha₁ w c := by
  classical
  let D := retainedRegistryInputModes N E
  let A := (D.filter (fun n => frequencyMagnitude n ≤ M)).product (Finset.univ : Finset (Fin 3))
  let d (n : WaveVector) := if n ∈ D then c n else 0
  let strip := E.filter (fun n => M < frequencyMagnitude n ∧ frequencyMagnitude n ≤ 16 * M)
  let hstrip₀ : (0 : WaveVector) ∉ strip := fun h => hE₀ (Finset.filter_subset _ _ h)
  let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
  let m := periodicDyadicLerayLocalizedModes E a ha ha₁ d
  let vStrip := periodicSolenoidalSectionSignal strip hstrip₀ m
  let F := periodicSolenoidalSectionLinear E hE₀
  let mode (z : WaveVector × Fin 3) (n : WaveVector) : ComplexVelocity := if n = z.1 then Pi.single z.2 1 else 0
  let H := periodicSectionSourceKernel S F F v w
  let Hstrip := periodicSectionSourceKernel S F F vStrip w
  let keep (z : PeriodicSourceIndex) := M / 16 < max (frequencyMagnitude z.1.1) (frequencyMagnitude z.2.1)
  obtain ⟨C, _, hslice⟩ := norm_periodicDyadicSelectedConvectionForm_le_second_scale
  have hmode (z : WaveVector × Fin 3) {B : ℝ} (hz : frequencyMagnitude z.1 ≤ B) (i : Fin 3)
      (n : WaveVector) (hn : B < frequencyMagnitude n) :
      UnitAddTorus.mFourierCoeff (F (mode z) i : PeriodicSignalL2) n = 0 := by
    have hne : n ≠ z.1 := fun heq => hn.not_ge (heq.symm ▸ hz)
    change UnitAddTorus.mFourierCoeff (periodicModeSynthesis E (fun k => lerayMode k (mode z k) i)) n = 0
    simp [mFourierCoeff_periodicModeSynthesis, mode, hne, lerayMode_zero]
  have hstrip (z : PeriodicSourceIndex) (hz : z ∈ A.product A) : H z = Hstrip z := by
    obtain ⟨hleft, hright⟩ := Finset.mem_product.mp hz
    have hleft := (Finset.mem_filter.mp (Finset.mem_product.mp hleft).1).2
    have hright := (Finset.mem_filter.mp (Finset.mem_product.mp hright).1).2
    change periodicDyadicConvectionAnalysisSum S ![F (mode z.1), F (mode z.2), v] w =
      periodicDyadicConvectionAnalysisSum S ![F (mode z.1), F (mode z.2), vStrip] w
    exact periodicDyadicConvectionAnalysisSum_low_inputs_eq_localized_floor_strip K E hE₀ M hKM a ha ha₁ haK d
      S (F (mode z.1)) (F (mode z.2)) (hmode z.1 hleft) (hmode z.2 hright) w hw
  have hzero (z : PeriodicSourceIndex) (hz : ¬ keep z) : Hstrip z = 0 := by
    have hmax : max (frequencyMagnitude z.1.1) (frequencyMagnitude z.2.1) ≤ M / 16 := le_of_not_gt hz
    have hlow (i : Fin 3) (n : WaveVector) (hn : frequencyMagnitude n ≤ M) :
        UnitAddTorus.mFourierCoeff (vStrip i : PeriodicSignalL2) n = 0 := by
      change UnitAddTorus.mFourierCoeff (periodicModeSynthesis strip (fun k => lerayMode k (m k) i)) n = 0
      exact (mFourierCoeff_periodicModeSynthesis _ _ _).trans (if_neg (fun h => hn.not_gt (Finset.mem_filter.mp h).2.1))
    change periodicDyadicConvectionAnalysisSum S ![F (mode z.1), F (mode z.2), vStrip] w = 0
    rw [periodicDyadicConvectionAnalysisSum_low_inputs_eq_near_floor S (M / 16)
      (F (mode z.1)) (F (mode z.2)) vStrip (hmode z.1 ((le_max_left _ _).trans hmax))
      (hmode z.2 ((le_max_right _ _).trans hmax)) w hw]
    unfold periodicDyadicConvectionAnalysisBox
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun l _ =>
      Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun k hk => ?_
    have hscale : periodicDyadicScale (k : ℤ) < 4 * (M / 16) := by
      simpa only [periodicDyadicScale, zpow_natCast] using (Finset.mem_filter.mp hk).2
    have hvanish : periodicDyadicUnmaskedShellCoefficients (k : ℤ) (vStrip l) = 0 := by
      apply unmaskedShell_eq_zero_of_modes
      intro n hn
      exact hlow l n (by linarith only [hscale, (mem_periodicDyadicBandModes.mp hn).2])
    let scales : Fin 3 → ℤ := ![(p : ℤ), (q : ℤ), (k : ℤ)]
    let e : Fin 3 → ComplexVelocity := ![Pi.single i 1, Pi.single j 1, Pi.single l 1]
    let coeff : Fin 3 → PeriodicPhaseL2 := ![
      periodicDyadicUnmaskedShellCoefficients (p : ℤ) (F (mode z.1) i),
      periodicDyadicUnmaskedShellCoefficients (q : ℤ) (F (mode z.2) j),
      periodicDyadicUnmaskedShellCoefficients (k : ℤ) (vStrip l)]
    change periodicDyadicSelectedConvectionForm scales e coeff (w p q k) = 0
    have hnonneg (u : Fin 3) : 0 ≤ scales u := by fin_cases u <;> exact Int.natCast_nonneg _
    have hcoeff : coeff 2 = 0 := hvanish
    apply norm_le_zero_iff.mp
    simpa only [hcoeff, norm_zero, mul_zero] using hslice scales hnonneg e coeff (w p q k) (hw p q k)
  change finitePeriodicSourceTest 1 (A.product A) H = finitePeriodicSourceTest 1 ((A.product A).filter keep) Hstrip
  simp only [finitePeriodicSourceTest_one_eq_sum]
  let term (h : PeriodicSourceIndex → ℂ) (z : PeriodicSourceIndex) : PhysicalPeriodicSource :=
    ((starRingEnd ℂ) (h z) / ((frequencyMagnitude z.1.1 : ℂ) * (frequencyMagnitude z.2.1 : ℂ))) • physicalPeriodicSourceBasis z
  change ∑ z ∈ A.product A, term H z = ∑ z ∈ (A.product A).filter keep, term Hstrip z
  calc
    _ = ∑ z ∈ A.product A, term Hstrip z := Finset.sum_congr rfl fun z hz => by dsimp only [term]; rw [hstrip z hz]
    _ = _ := (Finset.sum_subset (Finset.filter_subset _ _) (fun z hz hnot => by
      have hk : ¬ keep z := fun h => hnot (Finset.mem_filter.mpr ⟨hz, h⟩)
      simp [term, hzero z hk])).symm

/-- Before localization, the velocity supplying the output strip is
    needed only at frequencies between the floor and sixty-four times it. -/
theorem periodicFloorLowLowBandSourceTest_eq_cutReceiver
    (M : ℝ) (K : Finset ℤ) (hKM : ∀ k ∈ K, M ≤ periodicDyadicScale k)
    (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (haK : ∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (c : WaveVector → ComplexVelocity) :
    periodicFloorLowLowBandSourceTest M S N E hE₀ a ha ha₁ w c =
      periodicFloorLowLowBandSourceTest M S N E hE₀ a ha ha₁ w
        (fun n => if M < frequencyMagnitude n ∧ frequencyMagnitude n ≤ 64 * M then c n else 0) := by
  let D := retainedRegistryInputModes N E
  let d (n : WaveVector) := if n ∈ D then c n else 0
  let d' (n : WaveVector) := if n ∈ D then
    if M < frequencyMagnitude n ∧ frequencyMagnitude n ≤ 64 * M then c n else 0 else 0
  let strip := E.filter (fun n => M < frequencyMagnitude n ∧ frequencyMagnitude n ≤ 16 * M)
  let hstrip₀ : (0 : WaveVector) ∉ strip := fun h => hE₀ (Finset.filter_subset _ _ h)
  let v (g : WaveVector → ComplexVelocity) :=
    periodicSolenoidalSectionSignal strip hstrip₀ (periodicDyadicLerayLocalizedModes E a ha ha₁ g)
  let L := periodicLocalizedSectionLinear E hE₀ a ha ha₁
  have hsub := map_sub L d d'
  simp only [L, periodicLocalizedSectionLinear_apply] at hsub
  have hmode (n : WaveVector) (hn : n ∈ strip) (i : Fin 3) :
      periodicDyadicLerayLocalizedModes E a ha ha₁ d n i = periodicDyadicLerayLocalizedModes E a ha ha₁ d' n i := by
    obtain ⟨hnE, _, hupper⟩ := Finset.mem_filter.mp hn
    have hzero := localizedSection_coeff_eq_zero_of_no_input_on_output_shells K E hE₀ a ha ha₁ haK (d - d') i n
      (fun k hk hkn m hkm => by
        have hm := mem_periodicDyadicBandModes.mp hkm
        have hband : M < frequencyMagnitude m ∧ frequencyMagnitude m ≤ 64 * M :=
          ⟨(hKM k hk).trans_lt hm.1, by
            linarith only [hm.2, (mem_periodicDyadicBandModes.mp hkn).1, hupper]⟩
        simp [d, d', hband])
    rw [hsub, Pi.sub_apply, Submodule.coe_sub, mFourierCoeff_eq_inner_basis, inner_sub_right,
      ← mFourierCoeff_eq_inner_basis, ← mFourierCoeff_eq_inner_basis] at hzero
    change UnitAddTorus.mFourierCoeff (periodicModeSynthesis E (fun k => periodicDyadicLerayLocalizedModes E a ha ha₁ d k i)) n -
      UnitAddTorus.mFourierCoeff (periodicModeSynthesis E (fun k => periodicDyadicLerayLocalizedModes E a ha ha₁ d' k i)) n = 0 at hzero
    rw [mFourierCoeff_periodicModeSynthesis, mFourierCoeff_periodicModeSynthesis, if_pos hnE, if_pos hnE] at hzero
    exact sub_eq_zero.mp hzero
  have hv : v d = v d' := by
    funext i
    apply Subtype.ext
    change periodicModeSynthesis strip (fun n => lerayMode n (periodicDyadicLerayLocalizedModes E a ha ha₁ d n) i) =
      periodicModeSynthesis strip (fun n => lerayMode n (periodicDyadicLerayLocalizedModes E a ha ha₁ d' n) i)
    unfold periodicModeSynthesis
    exact Finset.sum_congr rfl fun n hn =>
      congrArg (fun z : ComplexVelocity => lerayMode n z i • (UnitAddTorus.mFourierBasis n : PeriodicSignalL2))
        (funext (hmode n hn))
  exact congrArg (fun receiver => finitePeriodicSourceTest 1 _
    (periodicSectionSourceKernel S (periodicSolenoidalSectionLinear E hE₀)
      (periodicSolenoidalSectionLinear E hE₀) receiver w)) hv

set_option maxHeartbeats 3000000 in
/-- Measuring the second input by duality gives a polynomial bound on
    the near-floor source, independent of the padded section and shell list. -/
theorem exists_norm_floorLowLowBandSourceTest_le_receiver :
    ∃ C > (0 : ℝ), ∀ (M : ℝ), 1 ≤ M → ∀ (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector)
      (hE₀ : (0 : WaveVector) ∉ E) (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
      (w : ℕ → ℕ → ℕ → PacketTriple → ℂ), (∀ k l m, Measurable (w k l m)) → (∀ k l m z, ‖w k l m z‖ ≤ 1) →
      ∀ (c : WaveVector → ComplexVelocity) (V : ℝ), 0 ≤ V →
      let D := retainedRegistryInputModes N E
      let d (n : WaveVector) := if n ∈ D then c n else 0
      let strip := E.filter (fun n => M < frequencyMagnitude n ∧ frequencyMagnitude n ≤ 16 * M)
      let hstrip₀ : (0 : WaveVector) ∉ strip := fun h => hE₀ (Finset.filter_subset _ _ h)
      let v := periodicSolenoidalSectionSignal strip hstrip₀ (periodicDyadicLerayLocalizedModes E a ha ha₁ d)
      (∀ j, ‖v j‖ ≤ V) →
      ‖periodicFloorLowLowBandSourceTest M S N E hE₀ a ha ha₁ w c‖ ≤ C * (M ^ 3 * Real.sqrt M) * V := by
  classical
  obtain ⟨C, hC, hconv⟩ := exists_norm_periodicSolenoidalInputAnalysisSum_le_weighted
  refine ⟨30 * (1 + C), by positivity, ?_⟩
  intro M hM S N E hE₀ a ha ha₁ w hw hw₁ c V hV D d strip hstrip₀ v hv
  let low := D.filter (fun n => frequencyMagnitude n ≤ M)
  let indices := (Finset.univ : Finset (Fin 3))
  let A := low.product indices
  let J := (A.product A).filter (fun z => M / 16 < max (frequencyMagnitude z.1.1) (frequencyMagnitude z.2.1))
  let F := periodicSolenoidalSectionLinear E hE₀
  let H := periodicSectionSourceKernel S F F v w
  let power (f : WaveVector → ComplexVelocity) := ∑ n ∈ E, ∑ j : Fin 3, (frequencyMagnitude n ^ 2 * ‖f n j‖) ^ 2
  have hm : 0 ≤ M := zero_le_one.trans hM
  have hE : low ⊆ E := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hlow (n : WaveVector) (hn : n ∈ low) : n ≠ 0 ∧ frequencyMagnitude n ≤ M :=
    ⟨fun he => hE₀ (he ▸ hE hn), (Finset.mem_filter.mp hn).2⟩
  have hfreq (n : WaveVector) (hn : n ∈ low) : 0 < frequencyMagnitude n :=
    mul_pos (by positivity) (Real.sqrt_pos.mpr (waveLengthSq_pos (hlow n hn).1))
  let bound := C * M ^ 2 * V
  have hbound : 0 ≤ bound := by dsimp only [bound]; positivity
  have hrow (x : WaveVector × Fin 3) (hx : x ∈ A) :
      Real.sqrt (∑ y ∈ A, ‖H (x, y) / (frequencyMagnitude y.1 : ℂ)‖ ^ 2) ≤
        C * M * V * frequencyMagnitude x.1 ^ 2 := by
    let row (y : WaveVector × Fin 3) := H (x, y) / (frequencyMagnitude y.1 : ℂ)
    let mass := ∑ y ∈ A, ‖row y‖ ^ 2
    let left (n : WaveVector) : ComplexVelocity := if n = x.1 then Pi.single x.2 1 else 0
    let dual (n : WaveVector) (j : Fin 3) : ℂ :=
      if n ∈ low then (starRingEnd ℂ) (row (n, j)) / (frequencyMagnitude n : ℂ) else 0
    have hmass : 0 ≤ mass := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hxlow := (Finset.mem_product.mp hx).1
    have hleft (n : WaveVector) (hn : n ∉ low) : left n = 0 :=
      if_neg (fun (h : n = x.1) => hn (h.symm ▸ hxlow))
    have hdual (n : WaveVector) (hn : n ∉ low) : dual n = 0 := funext fun i => if_neg hn
    have hsplit := periodicSectionInputAnalysisSum_eq_sum_sourceKernel S low low left dual hleft hdual F F v w hw hw₁
    have hpair : periodicDyadicConvectionAnalysisSum S ![F left, F dual, v] w = (mass : ℂ) := by
      rw [hsplit]
      change (∑ z ∈ A.product A, left z.1.1 z.1.2 * dual z.2.1 z.2.2 * H z) = _
      refine (Finset.sum_product A A (fun z : PeriodicSourceIndex =>
        left z.1.1 z.1.2 * dual z.2.1 z.2.2 * H z)).trans ?_
      rw [Finset.sum_eq_single_of_mem x hx]
      · simp only [left, if_pos rfl, Pi.single_eq_same, one_mul]
        change (∑ y ∈ A, dual y.1 y.2 * H (x, y)) = _
        have hterm (y : WaveVector × Fin 3) (hy : y ∈ A) : dual y.1 y.2 * H (x, y) = (‖row y‖ ^ 2 : ℝ) := by
          simp only [dual, if_pos (Finset.mem_product.mp hy).1]
          calc
            _ = row y * (starRingEnd ℂ) (row y) := by dsimp only [row]; ring
            _ = _ := by rw [Complex.mul_conj, Complex.sq_norm]
        rw [Finset.sum_congr rfl hterm]
        change _ = ((∑ y ∈ A, ‖row y‖ ^ 2 : ℝ) : ℂ)
        rw [Complex.ofReal_sum]
      · intro z hz hzx
        apply Finset.sum_eq_zero
        intro y hy
        by_cases h₁ : z.1 = x.1
        · have h₂ : z.2 ≠ x.2 := fun h => hzx (Prod.ext h₁ h)
          simp [left, h₁, Pi.single_eq_of_ne h₂]
        · simp [left, h₁]
    have hleftPower : power left = frequencyMagnitude x.1 ^ 4 := by
      unfold power
      rw [Finset.sum_eq_single_of_mem x.1 (hE hxlow)]
      · rw [Finset.sum_eq_single_of_mem x.2 (Finset.mem_univ _)]
        · simp only [left, if_pos rfl, Pi.single_eq_same, norm_one, mul_one]
          ring
        · intro j _ hj
          simp [left, Pi.single_eq_of_ne hj]
      · intro n _ hn
        simp [left, hn]
    have hdualPower : power dual ≤ M ^ 2 * mass := by
      unfold power
      rw [← Finset.sum_subset hE (fun n _ hn => by simp [hdual n hn])]
      calc
        _ ≤ ∑ n ∈ low, ∑ j ∈ indices, M ^ 2 * ‖row (n, j)‖ ^ 2 := by
          refine Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun j _ => ?_
          have hω := hfreq n hn
          simp only [dual, if_pos hn, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hω]
          rw [show frequencyMagnitude n ^ 2 * (‖row (n, j)‖ / frequencyMagnitude n) =
            frequencyMagnitude n * ‖row (n, j)‖ by field_simp [hω.ne'], mul_pow]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hω.le (hlow n hn).2 2) (sq_nonneg _)
        _ = ∑ y ∈ A, M ^ 2 * ‖row y‖ ^ 2 := (Finset.sum_product low indices (fun y => M ^ 2 * ‖row y‖ ^ 2)).symm
        _ = _ := (Finset.mul_sum _ _ _).symm
    have hdualRoot := Real.sqrt_le_sqrt hdualPower
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm] at hdualRoot
    have hestimate := hconv S E hE₀ left dual v w hw₁ V hV hv
    change ‖periodicDyadicConvectionAnalysisSum S ![F left, F dual, v] w‖ ≤
      C * Real.sqrt (power left) * Real.sqrt (power dual) * V at hestimate
    rw [hpair, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hmass,
      hleftPower, show frequencyMagnitude x.1 ^ 4 = (frequencyMagnitude x.1 ^ 2) ^ 2 by ring,
      Real.sqrt_sq (sq_nonneg (frequencyMagnitude x.1))] at hestimate
    have hmassBound : mass ≤ (C * M * V * frequencyMagnitude x.1 ^ 2) * Real.sqrt mass := by
      exact (hestimate.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdualRoot (by positivity)) hV)).trans_eq (by ring)
    by_cases hzero : mass = 0
    · change Real.sqrt mass ≤ _
      rw [hzero, Real.sqrt_zero]
      positivity
    · apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr (lt_of_le_of_ne hmass (Ne.symm hzero)))
      rw [Real.mul_self_sqrt hmass]
      exact hmassBound
  have hzero (z : PeriodicSourceIndex) (hz : z ∈ J) : z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 := by
    obtain ⟨hz₀, hz₁⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hz).1
    exact ⟨(hlow _ (Finset.mem_product.mp hz₀).1).1, (hlow _ (Finset.mem_product.mp hz₁).1).1⟩
  change ‖finitePeriodicSourceTest 1 J H‖ ≤ 30 * (1 + C) * (M ^ 3 * Real.sqrt M) * V
  have hsource : ‖finitePeriodicSourceTest 1 J H‖ ≤ 2 * Real.sqrt (low.card : ℝ) * bound := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [norm_sq_finitePeriodicSourceTest zero_lt_one _ hzero, one_pow, one_mul]
    have hsum (x : WaveVector × Fin 3) (hx : x ∈ A) :
        (∑ y ∈ A, ‖H (x, y)‖ ^ 2 / (frequencyMagnitude x.1 ^ 2 * frequencyMagnitude y.1 ^ 2)) ≤ bound ^ 2 := by
      have hxlow := (Finset.mem_product.mp hx).1
      have hω := hfreq x.1 hxlow
      rw [show (∑ y ∈ A, ‖H (x, y)‖ ^ 2 / (frequencyMagnitude x.1 ^ 2 * frequencyMagnitude y.1 ^ 2)) =
        (∑ y ∈ A, ‖H (x, y) / (frequencyMagnitude y.1 : ℂ)‖ ^ 2) / frequencyMagnitude x.1 ^ 2 from ?_]
      · apply (div_le_iff₀ (sq_pos_of_pos hω)).mpr
        have hrowSq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hrow x hx) 2
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hrowSq
        calc
          _ ≤ (C * M * V * frequencyMagnitude x.1 ^ 2) ^ 2 := hrowSq
          _ = (C * M * V * frequencyMagnitude x.1) ^ 2 * frequencyMagnitude x.1 ^ 2 := by ring
          _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2) (sq_nonneg _)
            exact (mul_le_mul_of_nonneg_left (hlow _ hxlow).2 (by positivity : 0 ≤ C * M * V)).trans_eq
              (by dsimp only [bound]; ring)
      · rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hfreq y.1 (Finset.mem_product.mp hy).1),
          div_pow, div_div, mul_comm (frequencyMagnitude y.1 ^ 2)]
    calc
      _ ≤ ∑ z ∈ A.product A, ‖H z‖ ^ 2 / (frequencyMagnitude z.1.1 ^ 2 * frequencyMagnitude z.2.1 ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ = ∑ x ∈ A, ∑ y ∈ A, ‖H (x, y)‖ ^ 2 / (frequencyMagnitude x.1 ^ 2 * frequencyMagnitude y.1 ^ 2) :=
        Finset.sum_product A A (fun z => ‖H z‖ ^ 2 / (frequencyMagnitude z.1.1 ^ 2 * frequencyMagnitude z.2.1 ^ 2))
      _ ≤ ∑ _ ∈ A, bound ^ 2 := Finset.sum_le_sum hsum
      _ = 3 * (low.card : ℝ) * bound ^ 2 := by
        have hcard : A.card = low.card * 3 := (Finset.card_product low indices).trans (by simp [indices])
        rw [Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_mul, Nat.cast_ofNat]
        ring
      _ ≤ _ := by
        simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        nlinarith only [mul_nonneg (Nat.cast_nonneg low.card : (0 : ℝ) ≤ low.card) (sq_nonneg bound)]
  have hcard : (low.card : ℝ) ≤ (5 * M) ^ 3 := by
    have hsub : low ⊆ annularCutoffModes M := fun n hn => mem_annularCutoffModes.mpr (hlow n hn)
    exact (by exact_mod_cast Finset.card_le_card hsub :
      (low.card : ℝ) ≤ (annularCutoffModes M).card).trans (annularCutoffModes_card_le hM)
  have hroot : Real.sqrt (low.card : ℝ) ≤ 15 * M * Real.sqrt M := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    rw [mul_pow, mul_pow, Real.sq_sqrt hm]
    exact hcard.trans (by nlinarith only [pow_nonneg hm 3])
  calc
    _ ≤ 2 * Real.sqrt (low.card : ℝ) * bound := hsource
    _ ≤ 2 * (15 * M * Real.sqrt M) * bound := by gcongr
    _ = 30 * C * (M ^ 3 * Real.sqrt M) * V := by dsimp only [bound]; ring
    _ ≤ _ := by gcongr; linarith

/-- The marked near-floor test can be measured by the physical energy of
    the velocity supplying the receiver strip. -/
theorem exists_norm_floorLowLowBandSourceTest_le_inputEnergy :
    ∃ C > (0 : ℝ), ∀ (M : ℝ), 1 ≤ M → ∀ (K : Finset ℤ) (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector)
      (hE₀ : (0 : WaveVector) ∉ E), (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) →
      ∀ (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1), (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
      ∀ (w : ℕ → ℕ → ℕ → PacketTriple → ℂ), (∀ k l m, Measurable (w k l m)) → (∀ k l m z, ‖w k l m z‖ ≤ 1) →
      ∀ (c : WaveVector → ComplexVelocity),
      let D := (retainedRegistryInputModes N E).filter (fun n => M < frequencyMagnitude n ∧ frequencyMagnitude n ≤ 64 * M)
      let c' (n : WaveVector) := if M < frequencyMagnitude n ∧ frequencyMagnitude n ≤ 64 * M then c n else 0
      ‖periodicFloorLowLowBandSourceTest M S N E hE₀ a ha ha₁ w c'‖ ≤
        C * (M ^ 3 * Real.sqrt M) * Real.sqrt (∑ n ∈ D, ∑ i : Fin 3, ‖c n i‖ ^ 2) := by
  obtain ⟨C, hC, hsource⟩ := exists_norm_floorLowLowBandSourceTest_le_receiver
  obtain ⟨C₁, hC₁, hloc⟩ := exists_norm_periodicLerayLocalizedSectionSignal_le
  refine ⟨C * (4 * (1 + C₁)), by positivity, ?_⟩
  intro M hM K S N E hE₀ hK a ha ha₁ haK w hw hw₁ c D c'
  let input := retainedRegistryInputModes N E
  let d (n : WaveVector) := if n ∈ input then c' n else 0
  let U := ∑ n ∈ D, ∑ i : Fin 3, ‖c n i‖ ^ 2
  let V := 4 * Real.sqrt U
  have hU : 0 ≤ U := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hDE : D ⊆ E := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hd (n : WaveVector) : d n = if n ∈ D then c n else 0 := by
    by_cases hn : n ∈ input <;> simp [D, d, c', input, hn]
  have hin (i : Fin 3) : ‖periodicSolenoidalSectionSignal E hE₀ d i‖ ≤ V := by
    change ‖periodicModeSynthesis E (fun n => lerayMode n (d n) i)‖ ≤ V
    apply le_of_sq_le_sq _ hV
    rw [norm_sq_periodicModeSynthesis, ← Finset.sum_subset hDE (fun n _ hn => by simp [hd n, hn, lerayMode_zero])]
    have hmode (n : WaveVector) (hn : n ∈ D) :
        ‖lerayMode n (d n) i‖ ^ 2 ≤ (4 : ℝ) ^ 2 * ∑ j : Fin 3, ‖c n j‖ ^ 2 := by
      let Q := ∑ j : Fin 3, ‖c n j‖ ^ 2
      have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hc : ‖c n‖ ≤ Real.sqrt Q := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j =>
        Real.le_sqrt_of_sq_le (Finset.single_le_sum (fun j _ => sq_nonneg ‖c n j‖) (Finset.mem_univ j))
      rw [hd n, if_pos hn]
      have h := (norm_le_pi_norm _ i).trans ((norm_lerayMode_le n (c n)).trans
        (mul_le_mul_of_nonneg_left hc (by norm_num)))
      exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by rw [mul_pow, Real.sq_sqrt hQ])
    calc
      _ ≤ ∑ n ∈ D, (4 : ℝ) ^ 2 * ∑ j : Fin 3, ‖c n j‖ ^ 2 := Finset.sum_le_sum hmode
      _ = V ^ 2 := by dsimp only [V, U]; rw [← Finset.mul_sum, mul_pow, Real.sq_sqrt hU]
  let strip := E.filter (fun n => M < frequencyMagnitude n ∧ frequencyMagnitude n ≤ 16 * M)
  let hstrip₀ : (0 : WaveVector) ∉ strip := fun h => hE₀ (Finset.filter_subset _ _ h)
  let m := periodicDyadicLerayLocalizedModes E a ha ha₁ d
  let v := periodicSolenoidalSectionSignal strip hstrip₀ m
  have hv (j : Fin 3) : ‖v j‖ ≤ C₁ * V := by
    refine le_trans ?_ (hloc K E hE₀ hK a ha ha₁ haK d V hV hin j)
    have hm (n : WaveVector) : lerayMode n (m n) = m n := by
      apply lerayMode_of_solenoidal
      unfold m periodicDyadicLerayLocalizedModes
      split_ifs <;> simp
    change ‖periodicModeSynthesis strip (fun n => lerayMode n (m n) j)‖ ≤
      ‖periodicModeSynthesis E (fun n => m n j)‖
    apply le_of_sq_le_sq _ (norm_nonneg _)
    simp only [norm_sq_periodicModeSynthesis, hm]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  calc
    _ ≤ C * (M ^ 3 * Real.sqrt M) * (C₁ * V) :=
      hsource M hM S N E hE₀ a ha ha₁ w hw hw₁ c' (C₁ * V) (by positivity) hv
    _ = C * (4 * C₁) * (M ^ 3 * Real.sqrt M) * Real.sqrt U := by dsimp only [V]; ring
    _ ≤ _ := by gcongr; linarith

/-- Keep a high-residual interaction outside the core of its residual input. -/
noncomputable def periodicFloorOutsideCoreSelector (core : Set Phase) (second : Bool)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (k l m : ℕ) : PacketTriple → ℂ :=
  ({z : PacketTriple | (if second then ((l : ℤ), z.2.1) else ((k : ℤ), z.1)) ∈ core}ᶜ).indicator (w k l m)

private theorem measurable_periodicFloorOutsideCoreSelector {core : Set Phase} (hcore : MeasurableSet core)
    (second : Bool) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ k l m, Measurable (w k l m))
    (k l m : ℕ) : Measurable (periodicFloorOutsideCoreSelector core second w k l m) := by
  apply (hw k l m).indicator
  apply MeasurableSet.compl
  cases second
  · exact hcore.preimage (measurable_const.prodMk measurable_fst)
  · exact hcore.preimage (measurable_const.prodMk (measurable_fst.comp measurable_snd))

private theorem norm_periodicFloorOutsideCoreSelector_le {core : Set Phase} (second : Bool)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ k l m z, ‖w k l m z‖ ≤ 1)
    (k l m : ℕ) (z : PacketTriple) : ‖periodicFloorOutsideCoreSelector core second w k l m z‖ ≤ 1 :=
  (norm_indicator_le_norm_self _ _).trans (hw k l m z)

theorem continuousOn_periodicFloorLowLowSourceTest {I : Set ℝ}
    (M : ℝ) (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector)
    (hE₀ : (0 : WaveVector) ∉ E) (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ k l m, Measurable (w k l m))
    (hw₁ : ∀ k l m z, ‖w k l m z‖ ≤ 1) (c : ℝ → WaveVector → ComplexVelocity)
    (hc : ∀ n, ContinuousOn (fun t => c t n) I) :
    ContinuousOn (fun t => periodicFloorLowLowSourceTest M S N E hE₀ a ha ha₁ w (c t)) I := by
  let D := retainedRegistryInputModes N E
  let d (t : ℝ) (n : WaveVector) := if n ∈ D then c t n else 0
  have hd (n : WaveVector) : ContinuousOn (fun t => d t n) I := by
    by_cases hn : n ∈ D
    · simpa only [d, if_pos hn] using hc n
    · simp only [d, if_neg hn]
      exact continuousOn_const
  have hv := continuousOn_periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d hd
  apply continuousOn_finitePeriodicSourceTest_one
  intro z _
  exact continuousOn_periodicSectionSourceKernel S _ _ _ hv w hw hw₁ z

theorem continuousOn_periodicFloorLowLowLocalizedSourceTest {I : Set ℝ}
    (M : ℝ) (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector)
    (hE₀ : (0 : WaveVector) ∉ E) (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (b : Phase → ℝ) (hb : Measurable b) (hb₁ : ∀ z, |b z| ≤ 1)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ k l m, Measurable (w k l m))
    (hw₁ : ∀ k l m z, ‖w k l m z‖ ≤ 1) (c : ℝ → WaveVector → ComplexVelocity)
    (hc : ∀ n, ContinuousOn (fun t => c t n) I) :
    ContinuousOn (fun t => periodicFloorLowLowLocalizedSourceTest M S N E hE₀ a ha ha₁ b hb hb₁ w (c t)) I := by
  let D := retainedRegistryInputModes N E
  let d (t : ℝ) (n : WaveVector) := if n ∈ D then c t n else 0
  have hd (n : WaveVector) : ContinuousOn (fun t => d t n) I := by
    by_cases hn : n ∈ D
    · simpa only [d, if_pos hn] using hc n
    · simpa only [d, if_neg hn] using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ComplexVelocity)) I)
  have hv := continuousOn_periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d hd
  apply continuousOn_finitePeriodicSourceTest_one
  intro z _
  exact continuousOn_periodicSectionSourceKernel S _ _ _ hv w hw hw₁ z

/-- The remaining two-low charge tests the localized output only on
    physical frequencies between the floor and sixteen times the floor. -/
theorem SolvesOn.floorLowLowSourceTest_pairing_eq_localizedFloorStrip
    {T ν t : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ht : t ∈ Ico 0 T)
    (M : ℝ) (K : Finset ℤ) (hKM : ∀ k ∈ K, M ≤ periodicDyadicScale k)
    (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (haK : ∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ k l m, Measurable (w k l m))
    (hw₁ : ∀ k l m z, ‖w k l m z‖ ≤ 1) :
    let c := velocityFourierCoeff (fun x => u (x, t))
    let D := retainedRegistryInputModes N E
    let lowModes := D.filter (fun n => frequencyMagnitude n ≤ M)
    let lo (n : WaveVector) := if n ∈ lowModes then c n else 0
    let d (n : WaveVector) := if n ∈ D then c n else 0
    let g := periodicSolenoidalSectionSignal E hE₀ lo
    let strip := E.filter (fun n => M < frequencyMagnitude n ∧ frequencyMagnitude n ≤ 16 * M)
    let hstrip₀ : (0 : WaveVector) ∉ strip := fun h => hE₀ (Finset.filter_subset _ _ h)
    let v := periodicSolenoidalSectionSignal strip hstrip₀ (periodicDyadicLerayLocalizedModes E a ha ha₁ d)
    ⟪periodicFloorLowLowSourceTest M S N E hE₀ a ha ha₁ w c, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ =
      periodicDyadicConvectionAnalysisSum S ![g, g, v] w := by
  intro c D lowModes lo d g strip hstrip₀ v
  have hlow₀ : (0 : WaveVector) ∉ lowModes := fun hn => hE₀ (Finset.filter_subset _ _ (Finset.filter_subset _ _ hn))
  have hg (i : Fin 3) (n : WaveVector) (hn : M < frequencyMagnitude n) :
      UnitAddTorus.mFourierCoeff (g i : PeriodicSignalL2) n = 0 := by
    have hnot : n ∉ lowModes := fun h => hn.not_ge (Finset.mem_filter.mp h).2
    change UnitAddTorus.mFourierCoeff (periodicModeSynthesis E (fun k => lerayMode k (lo k) i)) n = 0
    simp [mFourierCoeff_periodicModeSynthesis, lo, hnot, lerayMode_zero]
  exact (hu.periodicSectionInputAnalysisSum_eq_inner_finiteSourceTest ht S lowModes lowModes hlow₀ hlow₀
    (periodicSolenoidalSectionLinear E hE₀) (periodicSolenoidalSectionLinear E hE₀)
    (periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d) w hw hw₁).trans
    (periodicDyadicConvectionAnalysisSum_two_low_eq_localized_floor_strip K E hE₀ M hKM a ha ha₁ haK d S g hg w hw₁)

/-- The decomposition holds for the signed running integrals through
    every regular endpoint, including the first crossing time. -/
theorem SolvesOn.floorRemainder_running_eq_lowLow_add_highResidual
    {T ν r q : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hr : 0 ≤ r) (hrq : r ≤ q) (hq : q < T)
    (M : ℝ) (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (core : Set Phase) (hcore : MeasurableSet core)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ k l m, Measurable (w k l m))
    (hw₁ : ∀ k l m z, ‖w k l m z‖ ≤ 1) :
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    let work (G : ℝ → PhysicalPeriodicSource) := ∫ t in r..q, (⟪G t, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re
    let high (second : Bool) (t : ℝ) := periodicFloorHighResidualSourceTest M S N E hE₀ a ha ha₁ second
      (periodicFloorOutsideCoreSelector core second w) (c t)
    work (fun t => periodicFloorRemainderSourceTest M S N E hE₀ a ha ha₁ core w (c t)) =
      work (fun t => periodicFloorLowLowSourceTest M S N E hE₀ a ha ha₁ w (c t)) +
        work (high true) + work (high false) := by
  intro c work high
  let low (t : ℝ) := periodicFloorLowLowSourceTest M S N E hE₀ a ha ha₁ w (c t)
  let pair (G : ℝ → PhysicalPeriodicSource) (t : ℝ) :=
    (⟪G t, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re
  have hc := hu.continuousOn_velocityFourierCoeff hq
  have hF := hu.continuousOn_physicalPeriodicSource hq
  have hintegrable (G : ℝ → PhysicalPeriodicSource) (hG : ContinuousOn G (Icc 0 q)) :
      IntervalIntegrable (pair G) volume r q :=
    ((Complex.continuous_re.comp_continuousOn (hG.inner hF)).mono
      (Icc_subset_Icc_left hr)).intervalIntegrable_of_Icc hrq
  have hlow := hintegrable low
    (continuousOn_periodicFloorLowLowSourceTest M S N E hE₀ a ha ha₁ w hw hw₁ c hc)
  have hhigh (second : Bool) := hintegrable (high second)
    (continuousOn_periodicFloorHighResidualSourceTest M S N E hE₀ a ha ha₁ second
      (periodicFloorOutsideCoreSelector core second w)
      (measurable_periodicFloorOutsideCoreSelector hcore second w hw)
      (norm_periodicFloorOutsideCoreSelector_le second w hw₁) c hc M)
  change work _ = (∫ t in r..q, pair low t) + (∫ t in r..q, pair (high true) t) +
    ∫ t in r..q, pair (high false) t
  rw [← intervalIntegral.integral_add hlow (hhigh true),
    ← intervalIntegral.integral_add (hlow.add (hhigh true)) (hhigh false)]
  apply intervalIntegral.integral_congr
  intro t _
  change (⟪periodicFloorRemainderSourceTest M S N E hE₀ a ha ha₁ core w (c t),
    normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re = _
  rw [periodicFloorRemainderSourceTest_eq_lowLow_add_highResidual, inner_add_left, inner_add_left,
    Complex.add_re, Complex.add_re]
  rfl

/-- The complete bands of the high input labels lie above a quarter
    of the floor and within the fixed enlargement of the stage cutoff.
    Their physical gradient power can therefore be checked at reset on
    one Fourier band, independently of the active hull. -/
theorem SolvesOn.ownershipInputClusterPower_le_floorHighResetBand
    {T ν t M : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ht : t ∈ Ico 0 T) (N : ℕ)
    (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (P : Finset OwnershipInputPacketIndex)
    (hP : ∀ j ∈ P, (ownershipInputPacketModes j ∩
      (retainedRegistryInputModes N E).filter (fun n => M < frequencyMagnitude n)).Nonempty) :
    hu.ownershipInputClusterPower P t ≤
      ∑ n ∈ (annularCutoffModes (16 * periodicDyadicScale (N : ℤ))).filter (fun n => M / 4 < frequencyMagnitude n),
        frequencyMagnitude n ^ 2 * velocityModeEnergy (fun x => u (x, t)) n := by
  classical
  refine (hu.ownershipInputClusterPower_le_bandGradient ht P).trans
    (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ => mul_nonneg (sq_nonneg _) (velocityModeEnergy_nonneg _ n))
  intro n hn
  obtain ⟨j, hj, hn⟩ := Finset.mem_biUnion.mp hn
  obtain ⟨k, hk⟩ := hP j hj
  obtain ⟨hpacket, hcut⟩ := Finset.mem_inter.mp hk
  obtain ⟨hD, hM⟩ := Finset.mem_filter.mp hcut
  have hkE := Finset.filter_subset _ _ hD
  have hkN := (mem_annularCutoffModes.mp (retainedRegistryInputModes_subset_cutoff N E hE₀ hD)).2
  obtain ⟨j | j, i⟩ := j
  · have hzero : k = 0 := Finset.mem_singleton.mp hpacket
    exact (hE₀ (hzero ▸ hkE)).elim
  · obtain ⟨hnlo, hnhi⟩ := mem_periodicDyadicBandModes.mp hn
    obtain ⟨hklo, hkhi⟩ := mem_periodicDyadicBandModes.mp hpacket
    exact Finset.mem_filter.mpr ⟨mem_annularCutoffModes.mpr
      ⟨fun he => periodicDyadicBandModes_zero_notMem j.1 (he ▸ hn),
        by linarith only [hnhi, hklo, hkN]⟩, by linarith only [hM, hkhi, hnlo]⟩

set_option maxHeartbeats 1500000 in
/-- A terminal excess selects the first actual remainder crossing. If
    the two-low work fits its allocation, one of the two high residuals
    emits a nonempty cluster disjoint from the retained input labels. -/
theorem SolvesOn.exists_floorRemainder_new_input_record_or_lowLow
    {ι : Type*} {T ν r s minimumCharge : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (hr : 0 ≤ r) (hrs : r < s) (hs : s < T) (hmin : 0 < minimumCharge) (N : ℕ) :
    ∃ deficit > (0 : ℝ), ∃ frontier > (0 : ℝ), ∃ J : Finset OwnershipSpatialSourceIndex,
      let U := ownershipRegistryInputLabels J
      ∃ records : Finset (Finset OwnershipInputPacketIndex × ℝ), records.card ≤ 2 ^ U.card ∧
        (∀ x ∈ records, x.1 ⊆ U ∧ x.2 ∈ Ioc r s ∧ hu.ownershipInputClusterPower x.1 x.2 = frontier ∧
          ∀ t ∈ Ico r x.2, hu.ownershipInputClusterPower x.1 t < frontier) ∧
        ∀ (M : ℝ) (K : Finset ℤ) (S : Finset ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E),
        (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) → (∀ k ∈ S, k ≤ N) →
        ∀ (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
        (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
        ∀ (marked : Finset OwnershipInputPacketIndex),
        let D := retainedRegistryInputModes N E
        let Dₕ := D.filter (fun n => M < frequencyMagnitude n)
        (∀ j ∈ marked, j ∈ U →
          let f := periodicSolenoidalSectionSignal E hE₀ (ownershipInverseGradientPacket Dₕ j)
          16 * (∑ i : Fin 3, ∫ x, (1 - a x) ^ 2 * ‖periodicDyadicGaussianIsometry (f i) x‖ ^ 2
            ∂periodicMultiscaleMeasure) ≤ deficit ^ 2) →
        ∀ (core : Set Phase), MeasurableSet core →
        ∀ (cells : Finset ι) (w : ι → ℕ → ℕ → ℕ → PacketTriple → ℂ),
        (∀ i ∈ cells, ∀ k l m, Measurable (w i k l m)) →
        (∀ i ∈ cells, ∀ k l m z, ‖w i k l m z‖ ≤ 1) →
        ∀ (τ lowTolerance : ι → ℝ),
        (∀ i ∈ cells, 0 ≤ lowTolerance i ∧ lowTolerance i + 2 * minimumCharge ≤ τ i) →
        ∀ {stop : ℝ}, stop ∈ Ioc r s →
        let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
        let work (G : ℝ → PhysicalPeriodicSource) (q : ℝ) :=
          ∫ t in r..q, (⟪G t, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re
        let run (i : ι) := work (fun t => periodicFloorRemainderSourceTest M S N E hE₀ a ha ha₁ core (w i) (c t))
        let resetPower :=
          ∑ n ∈ (annularCutoffModes (16 * periodicDyadicScale (N : ℤ))).filter (fun n => M / 4 < frequencyMagnitude n),
            frequencyMagnitude n ^ 2 * velocityModeEnergy (fun x => u (x, r)) n
        (∑ i ∈ cells, τ i) < |∑ i ∈ cells, run i stop| →
        ∃ i ∈ cells, ∃ q ∈ Ioo r stop, |run i q| = τ i ∧
          (∀ j ∈ cells, ∀ t ∈ Ico r q, |run j t| < τ j) ∧
          (lowTolerance i < |work (fun t => periodicFloorLowLowSourceTest M S N E hE₀ a ha ha₁ (w i) (c t)) q| ∨
            ∃ second : Bool,
              minimumCharge ≤ |work (fun t => periodicFloorHighResidualSourceTest M S N E hE₀ a ha ha₁ second
                (periodicFloorOutsideCoreSelector core second (w i)) (c t)) q| ∧
              ∃ P ⊆ U, P.Nonempty ∧ (∀ j ∈ P, j ∉ marked ∧ (ownershipInputPacketModes j ∩ Dₕ).Nonempty) ∧
                ((frontier ≤ hu.ownershipInputClusterPower P r ∧ frontier ≤ resetPower) ∨
                  ∃ t ∈ Ioo r q, (P, t) ∈ records)) := by
  classical
  obtain ⟨C, hC, W, hW, frontier, hfrontier, J, records, hcard, hrecords, hfind⟩ :=
    hu.exists_floorHighResidual_new_input_record hν hr hrs hs hmin N
  let U := ownershipRegistryInputLabels J
  let modes := annularCutoffModes (4 * periodicDyadicScale (N : ℤ))
  obtain ⟨B, hB, hlowNorm⟩ := exists_uniform_norm_inverseGradientPacket_cuts modes
    (zero_notMem_annularCutoffModes _) U
  let cost := C * B * Real.sqrt (J.card : ℝ) * W * (s - r)
  have hlen : 0 ≤ s - r := sub_nonneg.mpr hrs.le
  have hcost : 0 ≤ cost := by dsimp only [cost]; positivity
  let deficit := minimumCharge / (8 * (cost + 1))
  have hdeficit : 0 < deficit := by dsimp only [deficit]; positivity
  have hbudget : C * B * deficit * Real.sqrt (J.card : ℝ) * W * (s - r) ≤ minimumCharge / 8 := by
    calc
      _ = deficit * cost := by dsimp only [cost]; ring
      _ ≤ deficit * (cost + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hdeficit.le
      _ = _ := by dsimp only [deficit]; field_simp
  refine ⟨deficit, hdeficit, frontier, hfrontier, J, records, hcard, hrecords, ?_⟩
  intro M K S E hE₀ hK hS a ha ha₁ haK marked D Dₕ hretain core hcore cells w hw hw₁
    τ lowTolerance hτ stop hstop c work run resetPower hexcess
  have hbad : ∃ i ∈ cells, τ i < |run i stop| := by
    by_contra! h
    exact hexcess.not_ge ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h))
  have hpos (i : ι) (hi : i ∈ cells) : 0 < τ i := by
    linarith only [hmin, (hτ i hi).1, (hτ i hi).2]
  obtain ⟨i, hi, q, hq, hhit, hfirst⟩ := hu.exists_first_floorRemainderRegistry_crossing hr hstop.1.le
    (hstop.2.trans_lt hs) M S N E hE₀ a ha ha₁ core hcore cells w hw hw₁ τ hpos hbad
  refine ⟨i, hi, q, hq, hhit, hfirst, ?_⟩
  let low := work (fun t => periodicFloorLowLowSourceTest M S N E hE₀ a ha ha₁ (w i) (c t)) q
  by_cases hlow : lowTolerance i < |low|
  · exact Or.inl hlow
  let high (second : Bool) := work (fun t => periodicFloorHighResidualSourceTest M S N E hE₀ a ha ha₁ second
    (periodicFloorOutsideCoreSelector core second (w i)) (c t)) q
  have heq : run i q = low + high true + high false :=
    hu.floorRemainder_running_eq_lowLow_add_highResidual hr hq.1.le (hq.2.trans (hstop.2.trans_lt hs))
      M S N E hE₀ a ha ha₁ core hcore (w i) (hw i hi) (hw₁ i hi)
  have hsum : τ i ≤ |low| + |high true| + |high false| := by
    have hhit' : |run i q| = τ i := hhit
    rw [← hhit', heq]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have hhigh : ∃ second : Bool, minimumCharge ≤ |high second| := by
    by_contra! hn
    linarith only [hsum, (hτ i hi).2, le_of_not_gt hlow, hn true, hn false]
  obtain ⟨second, hcharge⟩ := hhigh
  let lowModes := D.filter (fun n => frequencyMagnitude n ≤ M)
  have hcut : lowModes ⊆ D := Finset.filter_subset _ _
  have hDE : D ⊆ E := Finset.filter_subset _ _
  have hDmode : D ⊆ modes := retainedRegistryInputModes_subset_cutoff N E hE₀
  have hnorm (z : OwnershipSpatialSourceIndex) (hz : z ∈ J) (j : Fin 3) :
      ‖periodicSolenoidalSectionSignal E hE₀ (ownershipInverseGradientPacket lowModes (if second then z.1 else z.2)) j‖ ≤ B := by
    apply hlowNorm E hE₀ lowModes (hcut.trans hDmode) (hcut.trans hDE) _ _ j
    cases second
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hz)
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hz)
  obtain ⟨P, hP, hne, hnew, hrecord⟩ := hfind M M K S E hE₀ hK hS a ha ha₁ haK second
    (periodicFloorOutsideCoreSelector core second (w i))
    (measurable_periodicFloorOutsideCoreSelector hcore second _ (hw i hi))
    (norm_periodicFloorOutsideCoreSelector_le second _ (hw₁ i hi)) (marked ∩ U) B deficit hB hdeficit.le hnorm
    (fun j hj => hretain j (Finset.mem_inter.mp hj).1 (Finset.mem_inter.mp hj).2)
    hbudget ⟨hq.1, hq.2.le.trans hstop.2⟩ le_rfl hcharge
  refine Or.inr ⟨second, hcharge, P, hP, hne, ?_, ?_⟩
  · intro j hj
    exact ⟨fun hm => (hnew j hj).1 (Finset.mem_inter.mpr ⟨hm, hP hj⟩), (hnew j hj).2⟩
  · rcases hrecord with hreset | hhits
    · have ht : r ∈ Ico 0 T := ⟨hr, hrs.trans hs⟩
      exact Or.inl ⟨hreset, hreset.trans (hu.ownershipInputClusterPower_le_floorHighResetBand
        ht N E hE₀ P fun j hj => (hnew j hj).2)⟩
    · exact Or.inr hhits

end NavierStokes
