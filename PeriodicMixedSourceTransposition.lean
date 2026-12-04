import PeriodicTransitionContinuity
import PeriodicFiniteSourceTest

/-!
# Transposition of the mixed registry work

The localization and residual are fixed linear maps on each input section.
Applying those maps to Fourier basis vectors moves them to the finite
two-frequency test while keeping the localized output velocity as the test
field.
-/

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace NavierStokes

local notation "ModeField" => (WaveVector → ComplexVelocity)
local notation "ModeIndex" => (WaveVector × Fin 3)
local notation "VelocitySection" => (Fin 3 → PeriodicMeanZeroL2)
local notation "PacketPoint" => PacketTorus × WaveVector
local notation "PacketTriple" => PacketPoint × PacketPoint × PacketPoint

private noncomputable def periodicModeSynthesisLinear (E : Finset WaveVector) :
    (WaveVector → ℂ) →ₗ[ℂ] PeriodicSignalL2 where
  toFun := periodicModeSynthesis E
  map_add' c d := by
    simp only [periodicModeSynthesis, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r c := by
    simp only [periodicModeSynthesis, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

noncomputable def periodicSolenoidalSectionLinear (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) :
    ModeField →ₗ[ℂ] VelocitySection where
  toFun := periodicSolenoidalSectionSignal E hE₀
  map_add' c d := by
    funext j
    apply Subtype.ext
    let L := periodicModeSynthesisLinear E
    let c' (n : WaveVector) := periodicLerayModeLinear n (c n) j
    let d' (n : WaveVector) := periodicLerayModeLinear n (d n) j
    change L (fun n => periodicLerayModeLinear n ((c + d) n) j) = L c' + L d'
    rw [← L.map_add]
    congr 1
    funext n
    simp only [Pi.add_apply, map_add, c', d']
  map_smul' z c := by
    funext j
    apply Subtype.ext
    let L := periodicModeSynthesisLinear E
    let c' (n : WaveVector) := periodicLerayModeLinear n (c n) j
    change L (fun n => periodicLerayModeLinear n ((z • c) n) j) = z • L c'
    rw [← L.map_smul]
    congr 1
    funext n
    simp only [Pi.smul_apply, map_smul, c']

theorem periodicSolenoidalSectionLinear_apply (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (c : ModeField) : periodicSolenoidalSectionLinear E hE₀ c = periodicSolenoidalSectionSignal E hE₀ c := rfl

private noncomputable def periodicLocalizedModeLinear (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : PeriodicFramePhase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1) (n : WaveVector) :
    ModeField →ₗ[ℂ] ComplexVelocity :=
  if n ∈ E then (periodicLerayModeLinear n).comp (LinearMap.pi fun j =>
    (periodicModeFunctional n).toLinearMap.comp ((periodicDyadicAmbientAntiWick a ha ha₁).toLinearMap.comp
      (periodicMeanZero.subtype.comp ((LinearMap.proj j).comp (periodicSolenoidalSectionLinear E hE₀))))) else 0

private theorem periodicLocalizedModeLinear_apply (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : PeriodicFramePhase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1) (n : WaveVector) (c : ModeField) :
    periodicLocalizedModeLinear E hE₀ a ha ha₁ n c = periodicDyadicLerayLocalizedModes E a ha ha₁ c n := by
  unfold periodicLocalizedModeLinear periodicDyadicLerayLocalizedModes
  split_ifs <;> rfl

noncomputable def periodicLocalizedSectionLinear (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : PeriodicFramePhase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1) :
    ModeField →ₗ[ℂ] VelocitySection :=
  LinearMap.pi fun j => LinearMap.codRestrict periodicMeanZero
    ((periodicModeSynthesisLinear E).comp (LinearMap.pi fun n => (LinearMap.proj j).comp
      (periodicLocalizedModeLinear E hE₀ a ha ha₁ n)))
    (fun c => (mem_periodicMeanZero _).mpr (by
      change UnitAddTorus.mFourierCoeff (periodicModeSynthesis E _) 0 = 0
      rw [mFourierCoeff_periodicModeSynthesis, if_neg hE₀]))

theorem periodicLocalizedSectionLinear_apply (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : PeriodicFramePhase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1) (c : ModeField) :
    periodicLocalizedSectionLinear E hE₀ a ha ha₁ c = periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ c := by
  funext j
  apply Subtype.ext
  change periodicModeSynthesis E (fun n => periodicLocalizedModeLinear E hE₀ a ha ha₁ n c j) =
    periodicModeSynthesis E (fun n => periodicDyadicLerayLocalizedModes E a ha ha₁ c n j)
  simp only [periodicLocalizedModeLinear_apply]

/-- Localization is linear in the input Fourier coefficients. -/
theorem periodicDyadicLerayLocalizedModes_add_input (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : PeriodicFramePhase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1) (c d : ModeField) :
    periodicDyadicLerayLocalizedModes E a ha ha₁ (c + d) =
      periodicDyadicLerayLocalizedModes E a ha ha₁ c + periodicDyadicLerayLocalizedModes E a ha ha₁ d := by
  funext n
  simpa only [periodicLocalizedModeLinear_apply, Pi.add_apply] using
    (periodicLocalizedModeLinear E hE₀ a ha ha₁ n).map_add c d

private noncomputable def planeModeBasis (z : ModeIndex) : ModeField :=
  fun n => if n = z.1 then Pi.single z.2 1 else 0

/-- One Fourier mode in one velocity component. -/
noncomputable abbrev periodicSourcePlaneMode (z : ModeIndex) : ModeField := planeModeBasis z

private theorem sum_planeModeBasis_eq (E : Finset WaveVector) (c : ModeField)
    (hc : ∀ n ∉ E, c n = 0) :
    (∑ z ∈ E.product (Finset.univ : Finset (Fin 3)), c z.1 z.2 • planeModeBasis z) = c := by
  classical
  funext n j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine (Finset.sum_product E (Finset.univ : Finset (Fin 3)) (fun z => c z.1 z.2 * planeModeBasis z n j)).trans ?_
  simp only [planeModeBasis]
  by_cases hn : n ∈ E
  · rw [Finset.sum_eq_single_of_mem n hn]
    · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · simp
      · intro i _ hij
        simp [hij.symm]
    · intro m _ hmn
      simp [hmn.symm]
  · rw [hc n hn]
    exact Finset.sum_eq_zero fun m hm => by simp [show n ≠ m from fun h => hn (by rwa [h])]

/-- The finite two-frequency kernel of one mixed coefficient pairing. Each
    input basis vector is localized or subtracted before applying the original
    packet selector. -/
noncomputable def periodicSectionSourceKernel (S : Finset ℕ) (L₀ L₁ : ModeField →ₗ[ℂ] VelocitySection)
    (v : VelocitySection) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (z : PeriodicSourceIndex) : ℂ :=
  periodicDyadicConvectionAnalysisSum S ![L₀ (planeModeBasis z.1), L₁ (planeModeBasis z.2), v] w

theorem continuousOn_periodicSectionSourceKernel {X : Type*} [TopologicalSpace X] {I : Set X}
    (S : Finset ℕ) (L₀ L₁ : ModeField →ₗ[ℂ] VelocitySection) (v : X → VelocitySection)
    (hv : ∀ j, ContinuousOn (fun t => v t j) I) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ)
    (hw : ∀ k l m, Measurable (w k l m)) (hw₁ : ∀ k l m z, ‖w k l m z‖ ≤ 1) (z : PeriodicSourceIndex) :
    ContinuousOn (fun t => periodicSectionSourceKernel S L₀ L₁ (v t) w z) I := by
  unfold periodicSectionSourceKernel
  apply continuousOn_periodicDyadicConvectionAnalysisSum _ _ _ w hw hw₁
  intro i j
  fin_cases i
  · exact continuousOn_const
  · exact continuousOn_const
  · exact hv j

set_option maxHeartbeats 1300000 in
/-- Apply two fixed maps to the input Fourier modes and transpose the
    signed work to the corresponding finite bilinear kernel. -/
theorem periodicSectionInputAnalysisSum_eq_sum_sourceKernel
    (S : Finset ℕ) (D₀ D₁ : Finset WaveVector) (c₀ c₁ : ModeField)
    (hc₀ : ∀ n ∉ D₀, c₀ n = 0) (hc₁ : ∀ n ∉ D₁, c₁ n = 0)
    (L₀ L₁ : ModeField →ₗ[ℂ] VelocitySection) (v : VelocitySection)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ k l m, Measurable (w k l m))
    (hw₁ : ∀ k l m z, ‖w k l m z‖ ≤ 1) :
    let A₀ := D₀.product (Finset.univ : Finset (Fin 3))
    let A₁ := D₁.product (Finset.univ : Finset (Fin 3))
    periodicDyadicConvectionAnalysisSum S ![L₀ c₀, L₁ c₁, v] w =
      ∑ z ∈ A₀.product A₁, c₀ z.1.1 z.1.2 * c₁ z.2.1 z.2.2 *
        periodicSectionSourceKernel S L₀ L₁ v w z := by
  classical
  intro A₀ A₁
  let z₀ : ModeIndex := (0, 0)
  let J : Fin 3 → Finset ModeIndex := ![A₀, A₁, {z₀}]
  let d : Fin 3 → ModeIndex → ℂ := ![fun z => c₀ z.1 z.2, fun z => c₁ z.1 z.2, fun _ => 1]
  let G : Fin 3 → ModeIndex → VelocitySection := ![fun z => L₀ (planeModeBasis z), fun z => L₁ (planeModeBasis z), fun _ => v]
  have hL (D : Finset WaveVector) (L : ModeField →ₗ[ℂ] VelocitySection) (c : ModeField) (hc : ∀ n ∉ D, c n = 0) :
      ∑ z ∈ D.product (Finset.univ : Finset (Fin 3)), c z.1 z.2 • L (planeModeBasis z) = L c := by
    simp only [← map_smul]
    rw [← map_sum L, sum_planeModeBasis_eq D c hc]
  have hG : (fun i => ∑ x ∈ J i, d i x • G i x) = ![L₀ c₀, L₁ c₁, v] := by
    funext i
    fin_cases i
    · exact hL D₀ L₀ c₀ hc₀
    · exact hL D₁ L₁ c₁ hc₁
    · change (∑ z ∈ ({z₀} : Finset ModeIndex), (1 : ℂ) • v) = v
      rw [Finset.sum_singleton, one_smul]
  rw [← hG, periodicDyadicConvectionAnalysisSum_sum_smul S J d G w hw hw₁]
  refine Eq.trans ?_ (Finset.sum_product A₀ A₁ (fun z =>
    c₀ z.1.1 z.1.2 * c₁ z.2.1 z.2.2 * periodicSectionSourceKernel S L₀ L₁ v w z)).symm
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  change (∑ z ∈ ({z₀} : Finset ModeIndex), (c₀ x.1 x.2 * c₁ y.1 y.2 * (starRingEnd ℂ) 1) *
      periodicDyadicConvectionAnalysisSum S ![L₀ (planeModeBasis x), L₁ (planeModeBasis y), v] w) = _
  simp only [Finset.sum_singleton, map_one, mul_one, periodicSectionSourceKernel]

/-- The normalized source pairs exactly with two independently cut input
    sections after their linear maps are transposed to the test. -/
theorem SolvesOn.periodicSectionInputAnalysisSum_eq_inner_finiteSourceTest {T ν t : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (ht : t ∈ Ico 0 T) (S : Finset ℕ) (D₀ D₁ : Finset WaveVector)
    (hD₀ : (0 : WaveVector) ∉ D₀) (hD₁ : (0 : WaveVector) ∉ D₁)
    (L₀ L₁ : ModeField →ₗ[ℂ] VelocitySection) (v : VelocitySection)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ a b c, Measurable (w a b c))
    (hw₁ : ∀ a b c z, ‖w a b c z‖ ≤ 1) :
    let c := velocityFourierCoeff (fun x => u (x, t))
    let c₀ (n : WaveVector) := if n ∈ D₀ then c n else 0
    let c₁ (n : WaveVector) := if n ∈ D₁ then c n else 0
    let J := (D₀.product (Finset.univ : Finset (Fin 3))).product (D₁.product (Finset.univ : Finset (Fin 3)))
    ⟪finitePeriodicSourceTest 1 J (periodicSectionSourceKernel S L₀ L₁ v w),
        normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ =
      periodicDyadicConvectionAnalysisSum S ![L₀ c₀, L₁ c₁, v] w := by
  classical
  intro c c₀ c₁ J
  have hclock : physicalTime 1 0 t = t := by simp [physicalTime]
  have ht' : physicalTime 1 0 t ∈ Ico 0 T := by rwa [hclock]
  have hmem (z : PeriodicSourceIndex) (hz : z ∈ J) : z.1.1 ∈ D₀ ∧ z.2.1 ∈ D₁ := by simpa [J] using hz
  have hzero (z : PeriodicSourceIndex) (hz : z ∈ J) : z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 :=
    ⟨fun h => hD₀ (h ▸ (hmem z hz).1), fun h => hD₁ (h ▸ (hmem z hz).2)⟩
  have h₀ (n : WaveVector) (hn : n ∉ D₀) : c₀ n = 0 := if_neg hn
  have h₁ (n : WaveVector) (hn : n ∉ D₁) : c₁ n = 0 := if_neg hn
  rw [hu.inner_finitePeriodicSourceTest_normalizedFourierSourceAt zero_lt_one ht' J hzero _, hclock,
    periodicSectionInputAnalysisSum_eq_sum_sourceKernel S D₀ D₁ c₀ c₁ h₀ h₁ L₀ L₁ v w hw hw₁]
  change (∑ z ∈ J, c z.1.1 z.1.2 * c z.2.1 z.2.2 * periodicSectionSourceKernel S L₀ L₁ v w z) = _
  exact Finset.sum_congr rfl fun z hz => by simp only [c₀, c₁, if_pos (hmem z hz).1, if_pos (hmem z hz).2]

/-- A mixed registry cell with its given projected and residual inputs. -/
noncomputable def periodicMixedSourceKernel (S : Finset ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : PeriodicFramePhase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (v : VelocitySection) (second : Bool) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (z : PeriodicSourceIndex) : ℂ :=
  let U := periodicSolenoidalSectionLinear E hE₀
  let V := periodicLocalizedSectionLinear E hE₀ a ha ha₁
  let L₀ := if second then V else U - V
  let L₁ := if second then U - V else U
  periodicSectionSourceKernel S L₀ L₁ v w z

/-- A uniform norm bound for the projected finite localization. The
    constant does not depend on the Fourier section or mask. -/
theorem exists_norm_periodicLerayLocalizedSectionSignal_le :
    ∃ C ≥ (0 : ℝ), ∀ (K : Finset ℤ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E),
      (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) →
      ∀ (a : PeriodicFramePhase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
      (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
      ∀ (c : ModeField) (B : ℝ), 0 ≤ B → (∀ j, ‖periodicSolenoidalSectionSignal E hE₀ c j‖ ≤ B) →
      ∀ j, ‖periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ c j‖ ≤ C * B := by
  obtain ⟨C₀, hC₀, C, hC, h⟩ := periodicDyadicCoefficientPower_lerayLocalized_mask_le 0
  have hpos : 0 ≤ C₀ + C := add_nonneg hC₀ hC
  refine ⟨3 * (C₀ + C), by positivity, ?_⟩
  intro K E hE₀ hK a ha ha₁ haK c B hB hf j
  let f := periodicSolenoidalSectionSignal E hE₀ c
  let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ c
  have hraw := h 0 K E hE₀ hK univ MeasurableSet.univ (L := 1) (δ := 1) (by norm_num) zero_le_one
    a ha ha₁ haK (fun _ _ w _ _ _ => ha₁ w) c j
  have hv : ENNReal.ofReal (‖v j‖ ^ 2) ≤
      3 * ENNReal.ofReal ((C₀ + C) ^ 2) * ∑ i : Fin 3, ENNReal.ofReal (‖f i‖ ^ 2) := by
    simpa only [pow_zero, div_one, mul_one, one_mul, periodicDyadicCoefficientPower_zero_univ, v, f,
      ENNReal.ofReal_pow hpos] using hraw
  have hsum : (∑ i : Fin 3, ENNReal.ofReal (‖f i‖ ^ 2)) ≤ ENNReal.ofReal (3 * B ^ 2) := by
    calc
      _ ≤ ∑ _ : Fin 3, ENNReal.ofReal (B ^ 2) := Finset.sum_le_sum fun i _ =>
        ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hf i) 2)
      _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg B)]
        simp [Finset.sum_const, nsmul_eq_mul]
  apply le_of_sq_le_sq _ (by positivity)
  apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp
  calc
    _ ≤ 3 * ENNReal.ofReal ((C₀ + C) ^ 2) * ENNReal.ofReal (3 * B ^ 2) := hv.trans (mul_le_mul_right hsum _)
    _ = _ := by
      rw [← (show ENNReal.ofReal (3 : ℝ) = 3 by norm_num)]
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

/-- The two Fourier input slots can be measured in their weighted square
    norms directly. The estimate has no constant depending on the shell cutoff. -/
theorem exists_norm_periodicSolenoidalInputAnalysisSum_le_weighted :
    ∃ C ≥ (0 : ℝ), ∀ (S : Finset ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
      (c₀ c₁ : ModeField) (v : VelocitySection) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ),
      (∀ k l m z, ‖w k l m z‖ ≤ 1) → ∀ V : ℝ, 0 ≤ V → (∀ j, ‖v j‖ ≤ V) →
      let power (c : ModeField) := ∑ n ∈ E, ∑ i : Fin 3, (frequencyMagnitude n ^ 2 * ‖c n i‖) ^ 2
      ‖periodicDyadicConvectionAnalysisSum S
        ![periodicSolenoidalSectionLinear E hE₀ c₀, periodicSolenoidalSectionLinear E hE₀ c₁, v] w‖ ≤
        C * Real.sqrt (power c₀) * Real.sqrt (power c₁) * V := by
  obtain ⟨C, hC, hconv⟩ := norm_convectionAnalysisBox_le
  refine ⟨16 * C, by positivity, ?_⟩
  intro S E hE₀ c₀ c₁ v w hw V hV hv power
  let F := periodicSolenoidalSectionLinear E hE₀
  let cut : ℕ ↪ ℤ := ⟨Int.ofNat, fun _ _ h => Int.ofNat.inj h⟩
  have hinput (c : ModeField) (j : Fin 3) :
      Real.sqrt (∑ k ∈ S, (((2 : ℝ) ^ k) ^ (2 : ℕ) * ‖periodicDyadicUnmaskedShellCoefficients k (F c j)‖) ^ 2) ≤
        4 * Real.sqrt (power c) := by
    have hfourier : (∑ k ∈ S, (((2 : ℝ) ^ k) ^ (2 : ℕ) * ‖periodicDyadicUnmaskedShellCoefficients k (F c j)‖) ^ 2) ≤
        ∑ n ∈ E, (frequencyMagnitude n ^ 2 * ‖lerayMode n (c n) j‖) ^ 2 := by
      simpa only [Finset.sum_map, cut, Function.Embedding.coeFn_mk, periodicDyadicScale, zpow_natCast] using
        sum_periodicDyadicWeightedCoefficient_norm_sq_le (S.map cut) E (fun n => lerayMode n (c n) j) 2
    refine (Real.sqrt_le_sqrt hfourier).trans ?_
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), mul_pow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    let q := ∑ i : Fin 3, ‖c n i‖ ^ 2
    have hq : 0 ≤ q := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hc : ‖c n‖ ≤ Real.sqrt q := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg q)).mpr fun i =>
      Real.le_sqrt_of_sq_le (Finset.single_le_sum (fun j _ => sq_nonneg ‖c n j‖) (Finset.mem_univ i))
    have hmode := ((norm_le_pi_norm _ j).trans (norm_lerayMode_le n (c n))).trans
      (mul_le_mul_of_nonneg_left hc (by norm_num))
    calc
      _ ≤ (frequencyMagnitude n ^ 2 * (4 * Real.sqrt q)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hmode (sq_nonneg _)) 2
      _ = (4 : ℝ) ^ 2 * ∑ i : Fin 3, (frequencyMagnitude n ^ 2 * ‖c n i‖) ^ 2 := by
        simp only [mul_pow, Real.sq_sqrt hq, q, ← Finset.mul_sum]
        ring
  let powers : Fin 3 → ℝ := ![4 * Real.sqrt (power c₀), 4 * Real.sqrt (power c₁), V]
  let input : Fin 3 → VelocitySection := ![F c₀, F c₁, v]
  have hnonneg (i : Fin 3) : 0 ≤ powers i := by
    fin_cases i
    · exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    · exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    · exact hV
  have hcoeff (i j : Fin 3) : Real.sqrt (∑ k ∈ S, (((2 : ℝ) ^ k) ^ periodicConvectionAnalysisWeight i *
      ‖periodicDyadicUnmaskedShellCoefficients k (input i j)‖) ^ 2) ≤ powers i := by
    fin_cases i
    · exact hinput c₀ j
    · exact hinput c₁ j
    · apply sqrt_sum_periodicDyadicCoefficient_norm_sq_le 0 S (v j) V hV
      rw [periodicDyadicCoefficientPower_zero_univ]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hv j) 2)
  change ‖periodicDyadicConvectionAnalysisBox S S S input w‖ ≤ _
  exact (hconv (fun _ => S) input w hw powers hnonneg hcoeff).trans_eq (by
    change C * ((4 * Real.sqrt (power c₀)) * (4 * Real.sqrt (power c₁)) * V) =
      16 * C * Real.sqrt (power c₀) * Real.sqrt (power c₁) * V
    ring)

private theorem norm_periodicSolenoidalSectionSignal_planeModeBasis_le
    (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (z : ModeIndex) (j : Fin 3) :
    ‖periodicSolenoidalSectionSignal E hE₀ (planeModeBasis z) j‖ ≤ 4 := by
  classical
  apply le_of_sq_le_sq _ (by norm_num)
  change ‖periodicModeSynthesis E (fun n => lerayMode n (planeModeBasis z n) j)‖ ^ 2 ≤ 4 ^ 2
  rw [norm_sq_periodicModeSynthesis]
  by_cases hz : z.1 ∈ E
  · rw [Finset.sum_eq_single_of_mem z.1 hz]
    · apply pow_le_pow_left₀ (norm_nonneg _)
      exact (norm_le_pi_norm _ j).trans ((norm_lerayMode_le _ _).trans_eq (by
        simp [planeModeBasis, Pi.norm_single]))
    · intro n _ hn
      simp [planeModeBasis, hn]
  · rw [Finset.sum_eq_zero (fun n hn => by simp [planeModeBasis, show n ≠ z.1 from fun h => hz (h ▸ hn)])]
    norm_num

/-- A single kernel bound applies to both mixed placements and all bounded
    selectors on the retained shells, independently of the active mask. -/
theorem exists_norm_periodicMixedSourceKernel_le_pow :
    ∃ C ≥ (0 : ℝ), ∀ (N : ℕ) (K : Finset ℤ) (S : Finset ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E),
      (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) → (∀ l ∈ S, l ≤ N) →
      ∀ (a : PeriodicFramePhase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
      (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
      ∀ (v : VelocitySection) (second : Bool) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ),
      (∀ k l m z, ‖w k l m z‖ ≤ 1) → ∀ B : ℝ, 0 ≤ B → (∀ j, ‖v j‖ ≤ B) →
      ∀ z : PeriodicSourceIndex, ‖periodicMixedSourceKernel S E hE₀ a ha ha₁ v second w z‖ ≤ C * ((2 : ℝ) ^ N) ^ 4 * B := by
  obtain ⟨C₀, hC₀, hnorm⟩ := norm_periodicDyadicConvectionAnalysisSum_le_of_bounded_shells_pow
  obtain ⟨C₁, hC₁, hloc⟩ := exists_norm_periodicLerayLocalizedSectionSignal_le
  let A := 4 + C₁ * 4
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨C₀ * A ^ 2, by positivity, ?_⟩
  intro N K S E hE₀ hK hS a ha ha₁ haK v second w hw B hB hv z
  let U := periodicSolenoidalSectionLinear E hE₀
  let V := periodicLocalizedSectionLinear E hE₀ a ha ha₁
  have hU (x : ModeIndex) (j : Fin 3) : ‖U (planeModeBasis x) j‖ ≤ 4 :=
    norm_periodicSolenoidalSectionSignal_planeModeBasis_le E hE₀ x j
  have hV (x : ModeIndex) (j : Fin 3) : ‖V (planeModeBasis x) j‖ ≤ C₁ * 4 := by
    change ‖periodicLocalizedSectionLinear E hE₀ a ha ha₁ (planeModeBasis x) j‖ ≤ C₁ * 4
    rw [periodicLocalizedSectionLinear_apply]
    exact hloc K E hE₀ hK a ha ha₁ haK (planeModeBasis x) 4 (by norm_num) (hU x) j
  let X : Fin 3 → VelocitySection := ![
    (if second then V else U - V) (planeModeBasis z.1),
    (if second then U - V else U) (planeModeBasis z.2), v]
  let M : Fin 3 → ℝ := ![A, A, B]
  have hM (i : Fin 3) : 0 ≤ M i := by fin_cases i <;> first | exact hA | exact hB
  have hX (i j : Fin 3) : ‖X i j‖ ≤ M i := by
    have hres (x : ModeIndex) : ‖(U - V) (planeModeBasis x) j‖ ≤ A :=
      (norm_sub_le _ _).trans (add_le_add (hU x j) (hV x j))
    cases second <;> fin_cases i
    · exact hres z.1
    · exact (hU z.2 j).trans (le_add_of_nonneg_right (by positivity))
    · exact hv j
    · exact (hV z.1 j).trans (le_add_of_nonneg_left (by norm_num))
    · exact hres z.2
    · exact hv j
  change ‖periodicDyadicConvectionAnalysisSum S X w‖ ≤ C₀ * A ^ 2 * ((2 : ℝ) ^ N) ^ 4 * B
  have hM₀ : M 0 = A := rfl
  have hM₁ : M 1 = A := rfl
  have hM₂ : M 2 = B := rfl
  exact (hnorm N S X w hS hw M hM hX).trans_eq (by rw [hM₀, hM₁, hM₂]; ring)

/-- A fixed cutoff gives a common mixed kernel bound. -/
theorem exists_norm_periodicMixedSourceKernel_le (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (K : Finset ℤ) (S : Finset ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E),
      (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) → (∀ l ∈ S, l ≤ N) →
      ∀ (a : PeriodicFramePhase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
      (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
      ∀ (v : VelocitySection) (second : Bool) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ),
      (∀ k l m z, ‖w k l m z‖ ≤ 1) → ∀ B : ℝ, 0 ≤ B → (∀ j, ‖v j‖ ≤ B) →
      ∀ z : PeriodicSourceIndex, ‖periodicMixedSourceKernel S E hE₀ a ha ha₁ v second w z‖ ≤ C * B := by
  obtain ⟨C, hC, h⟩ := exists_norm_periodicMixedSourceKernel_le_pow
  exact ⟨C * ((2 : ℝ) ^ N) ^ 4, by positivity, h N⟩

/-- An unlocalized or residual input has a uniform bound on each Fourier
    basis vector. This controls the three terms of the floor remainder. -/
theorem exists_norm_periodicSectionSourceKernel_le_of_residual_pow :
    ∃ C ≥ (0 : ℝ), ∀ (N : ℕ) (K : Finset ℤ) (S : Finset ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E),
      (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) → (∀ l ∈ S, l ≤ N) →
      ∀ (a : PeriodicFramePhase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
      (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
      ∀ (v : VelocitySection) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ),
      (∀ k l m z, ‖w k l m z‖ ≤ 1) → ∀ B : ℝ, 0 ≤ B → (∀ j, ‖v j‖ ≤ B) →
      let F := periodicSolenoidalSectionLinear E hE₀
      let R := F - periodicLocalizedSectionLinear E hE₀ a ha ha₁
      ∀ b₀ b₁ : Bool, ∀ z : PeriodicSourceIndex,
        ‖periodicSectionSourceKernel S (if b₀ then R else F) (if b₁ then R else F) v w z‖ ≤
          C * ((2 : ℝ) ^ N) ^ 4 * B := by
  obtain ⟨C₀, hC₀, hnorm⟩ := norm_periodicDyadicConvectionAnalysisSum_le_of_bounded_shells_pow
  obtain ⟨C₁, hC₁, hloc⟩ := exists_norm_periodicLerayLocalizedSectionSignal_le
  let A := 4 + C₁ * 4
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨C₀ * A ^ 2, by positivity, ?_⟩
  intro N K S E hE₀ hK hS a ha ha₁ haK v w hw B hB hv F R b₀ b₁ z
  let V := periodicLocalizedSectionLinear E hE₀ a ha ha₁
  have hF (x : ModeIndex) (j : Fin 3) : ‖F (planeModeBasis x) j‖ ≤ 4 :=
    norm_periodicSolenoidalSectionSignal_planeModeBasis_le E hE₀ x j
  have hV (x : ModeIndex) (j : Fin 3) : ‖V (planeModeBasis x) j‖ ≤ C₁ * 4 := by
    dsimp only [V]
    rw [periodicLocalizedSectionLinear_apply]
    exact hloc K E hE₀ hK a ha ha₁ haK (planeModeBasis x) 4 (by norm_num) (hF x) j
  have hL (b : Bool) (x : ModeIndex) (j : Fin 3) : ‖(if b then R else F) (planeModeBasis x) j‖ ≤ A := by
    cases b
    · exact (hF x j).trans (le_add_of_nonneg_right (by positivity))
    · exact (norm_sub_le _ _).trans (add_le_add (hF x j) (hV x j))
  let X : Fin 3 → VelocitySection := ![(if b₀ then R else F) (planeModeBasis z.1),
    (if b₁ then R else F) (planeModeBasis z.2), v]
  let M : Fin 3 → ℝ := ![A, A, B]
  have hM (i : Fin 3) : 0 ≤ M i := by fin_cases i <;> first | exact hA | exact hB
  have hX (i j : Fin 3) : ‖X i j‖ ≤ M i := by
    fin_cases i
    · exact hL b₀ z.1 j
    · exact hL b₁ z.2 j
    · exact hv j
  change ‖periodicDyadicConvectionAnalysisSum S X w‖ ≤ C₀ * A ^ 2 * ((2 : ℝ) ^ N) ^ 4 * B
  have hM₀ : M 0 = A := rfl
  have hM₁ : M 1 = A := rfl
  have hM₂ : M 2 = B := rfl
  exact (hnorm N S X w hS hw M hM hX).trans_eq (by rw [hM₀, hM₁, hM₂]; ring)

theorem exists_norm_periodicSectionSourceKernel_le_of_residual (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (K : Finset ℤ) (S : Finset ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E),
      (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) → (∀ l ∈ S, l ≤ N) →
      ∀ (a : PeriodicFramePhase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
      (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
      ∀ (v : VelocitySection) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ),
      (∀ k l m z, ‖w k l m z‖ ≤ 1) → ∀ B : ℝ, 0 ≤ B → (∀ j, ‖v j‖ ≤ B) →
      let F := periodicSolenoidalSectionLinear E hE₀
      let R := F - periodicLocalizedSectionLinear E hE₀ a ha ha₁
      ∀ b₀ b₁ : Bool, ∀ z : PeriodicSourceIndex,
        ‖periodicSectionSourceKernel S (if b₀ then R else F) (if b₁ then R else F) v w z‖ ≤ C * B := by
  obtain ⟨C, hC, h⟩ := exists_norm_periodicSectionSourceKernel_le_of_residual_pow
  exact ⟨C * ((2 : ℝ) ^ N) ^ 4, by positivity, h N⟩

/-- The two inputs of the mixed work can be varied independently while the
    localized output test stays fixed. -/
noncomputable def periodicMixedInputSignals (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : PeriodicFramePhase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (c₀ c₁ : ModeField) (v : VelocitySection) (second : Bool) : Fin 3 → VelocitySection :=
  let f₀ := periodicSolenoidalSectionSignal E hE₀ c₀
  let f₁ := periodicSolenoidalSectionSignal E hE₀ c₁
  let v₀ := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ c₀
  let v₁ := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ c₁
  if second then ![v₀, f₁ - v₁, v] else ![f₀ - v₀, f₁, v]

set_option maxHeartbeats 1500000 in
/-- Transpose the independent inputs to the finite Fourier source kernel. -/
theorem periodicMixedInputAnalysisSum_eq_sum_sourceKernel
    (S : Finset ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : PeriodicFramePhase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (D : Finset WaveVector) (c₀ c₁ : ModeField)
    (hc₀ : ∀ n ∉ D, c₀ n = 0) (hc₁ : ∀ n ∉ D, c₁ n = 0)
    (v : VelocitySection) (second : Bool)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ k l m, Measurable (w k l m))
    (hw₁ : ∀ k l m z, ‖w k l m z‖ ≤ 1) :
    let A := D.product (Finset.univ : Finset (Fin 3))
    periodicDyadicConvectionAnalysisSum S (periodicMixedInputSignals E hE₀ a ha ha₁ c₀ c₁ v second) w =
      ∑ z ∈ A.product A, c₀ z.1.1 z.1.2 * c₁ z.2.1 z.2.2 *
        periodicMixedSourceKernel S E hE₀ a ha ha₁ v second w z := by
  intro A
  let U := periodicSolenoidalSectionLinear E hE₀
  let V := periodicLocalizedSectionLinear E hE₀ a ha ha₁
  let L₀ := if second then V else U - V
  let L₁ := if second then U - V else U
  have hG : (![L₀ c₀, L₁ c₁, v] : Fin 3 → VelocitySection) = periodicMixedInputSignals E hE₀ a ha ha₁ c₀ c₁ v second := by
    cases second <;> simp only [L₀, L₁, periodicMixedInputSignals, if_true, Bool.false_eq_true, if_false,
      LinearMap.sub_apply, U, V, periodicSolenoidalSectionLinear_apply, periodicLocalizedSectionLinear_apply]
  rw [← hG]
  exact periodicSectionInputAnalysisSum_eq_sum_sourceKernel S D D c₀ c₁ hc₀ hc₁ L₀ L₁ v w hw hw₁

/-- Both input slots of the selected mixed work transpose to a finite
    physical Fourier kernel, including the localization and residual masks. -/
theorem periodicMixedConvectionAnalysisSum_eq_sum_sourceKernel
    (S : Finset ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : PeriodicFramePhase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (c : ModeField) (hc : ∀ n ∉ E, c n = 0) (second : Bool)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ k l m, Measurable (w k l m))
    (hw₁ : ∀ k l m z, ‖w k l m z‖ ≤ 1) :
    let f := periodicSolenoidalSectionSignal E hE₀ c
    let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ c
    let D := E.product (Finset.univ : Finset (Fin 3))
    periodicDyadicConvectionAnalysisSum S (periodicMixedConvectionSignals f v second) w =
      ∑ z ∈ D.product D, c z.1.1 z.1.2 * c z.2.1 z.2.2 * periodicMixedSourceKernel S E hE₀ a ha ha₁ v second w z := by
  intro f v D
  have h := periodicMixedInputAnalysisSum_eq_sum_sourceKernel S E hE₀ a ha ha₁ E c c hc hc v second w hw hw₁
  have heq : periodicMixedInputSignals E hE₀ a ha ha₁ c c v second = periodicMixedConvectionSignals f v second := by
    cases second <;> rfl
  rwa [heq] at h

/-- The signed work of an actual mixed registry cell equals its finite test
    against the normalized source of the full velocity, before taking a real
    part or absolute value. -/
theorem periodicMixedConvectionAnalysisSum_eq_inner_finiteSourceTest
    {u : Space → Space} (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) (hper : PeriodicField u)
    {scale : ℝ} (hscale : 0 < scale) (S : Finset ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : PeriodicFramePhase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1) (second : Bool)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ k l m, Measurable (w k l m))
    (hw₁ : ∀ k l m z, ‖w k l m z‖ ≤ 1) :
    let cut (n : WaveVector) := if n ∈ E then velocityFourierCoeff u n else 0
    let f := periodicSolenoidalSectionSignal E hE₀ cut
    let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ cut
    let D := E.product (Finset.univ : Finset (Fin 3))
    let H := periodicMixedSourceKernel S E hE₀ a ha ha₁ v second w
    periodicDyadicConvectionAnalysisSum S (periodicMixedConvectionSignals f v second) w =
      ⟪finitePeriodicSourceTest scale (D.product D) H, normalizedFourierSource hu hper hscale⟫_ℂ := by
  intro cut f v D H
  have hD (z : PeriodicSourceIndex) (hz : z ∈ D.product D) : z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hz
    exact ⟨fun h => hE₀ (h ▸ (Finset.mem_product.mp h₁).1), fun h => hE₀ (h ▸ (Finset.mem_product.mp h₂).1)⟩
  rw [periodicMixedConvectionAnalysisSum_eq_sum_sourceKernel S E hE₀ a ha ha₁ cut (fun n hn => if_neg hn) second w hw hw₁,
    inner_finitePeriodicSourceTest_normalizedFourierSource hu hper hscale _ hD]
  apply Finset.sum_congr rfl
  intro z hz
  obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hz
  simp only [cut, if_pos (Finset.mem_product.mp h₁).1, if_pos (Finset.mem_product.mp h₂).1]
  rfl

set_option maxHeartbeats 1050000 in
/-- A signed mixed registry pairing on a regular ownership interval yields
    a physical dissipation payment when its transposed test has the stated
    normalized norm bound. -/
theorem SolvesOn.root_payment_of_periodicMixedRegistry_charge {T ν scale origin r s K d : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hscale : 0 < scale) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (x₀ : Space) (hK : 0 < K)
    (S : Finset ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : PeriodicFramePhase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1) (second : Bool)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ k l m, Measurable (w k l m))
    (hw₁ : ∀ k l m z, ‖w k l m z‖ ≤ 1) :
    let I := Ioc (normalizedTime scale origin r) (normalizedTime scale origin s)
    let cut (τ : ℝ) (n : WaveVector) :=
      if n ∈ E then velocityFourierCoeff (fun x => u (x, physicalTime scale origin τ)) n else 0
    let f (τ : ℝ) := periodicSolenoidalSectionSignal E hE₀ (cut τ)
    let v (τ : ℝ) := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ (cut τ)
    let D := E.product (Finset.univ : Finset (Fin 3))
    let G (τ : ℝ) := finitePeriodicSourceTest scale (D.product D)
      (periodicMixedSourceKernel S E hE₀ a ha ha₁ (v τ) second w)
    let work (τ : ℝ) := periodicDyadicConvectionAnalysisSum S (periodicMixedConvectionSignals (f τ) (v τ) second) w
    (∀ᵐ τ ∂volume.restrict I, ‖G τ‖ ≤ K) →
    d ≤ |∫ τ in I, (work τ).re| →
    (ν * d / K) * scale⁻¹ ≤ (dissipationMeasure T ν x₀ u (Ioc r s)).toReal := by
  intro I cut f v D G work hG hcharge
  let block := Icc (normalizedTime scale origin r) (normalizedTime scale origin s)
  have htime : Continuous (physicalTime scale origin) := by
    unfold physicalTime
    fun_prop
  have hmap : MapsTo (physicalTime scale origin) block (Icc 0 s) := fun τ hτ =>
    ⟨hr.trans ((physicalTime_normalizedTime hscale.ne' origin r).symm.trans_le
      (physicalTime_monotone scale origin hτ.1)),
      (physicalTime_monotone scale origin hτ.2).trans_eq (physicalTime_normalizedTime hscale.ne' origin s)⟩
  have hc (n : WaveVector) : ContinuousOn (fun τ => cut τ n) block := by
    by_cases hn : n ∈ E
    · simpa only [cut, if_pos hn] using (hu.continuousOn_velocityFourierCoeff hs n).comp htime.continuousOn hmap
    · simpa only [cut, if_neg hn] using (continuousOn_const (c := (0 : ComplexVelocity)) (s := block))
  have hf (j : Fin 3) : ContinuousOn (fun τ => f τ j) block := continuousOn_periodicSolenoidalSectionSignal E hE₀ cut hc j
  have hv (j : Fin 3) : ContinuousOn (fun τ => v τ j) block :=
    continuousOn_periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ cut hc j
  have hmv (i j : Fin 3) : ContinuousOn (fun τ => periodicMixedConvectionSignals (f τ) (v τ) second i j) block := by
    cases second
    · fin_cases i
      · exact (hf j).sub (hv j)
      · exact hf j
      · exact hv j
    · fin_cases i
      · exact hv j
      · exact (hf j).sub (hv j)
      · exact hv j
  have hwork : IntegrableOn work I :=
    ((continuousOn_periodicDyadicConvectionAnalysisSum S _ hmv w hw hw₁).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  let F := normalizedFourierSourceAt hu hscale origin
  have hworkEq : work =ᶠ[ae (volume.restrict I)] fun τ => ⟪G τ, F τ⟫_ℂ := by
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Ioc)] with τ hτ
    have ht := physicalTime_mem_Ico hscale.ne' hr hs (Ioc_subset_Icc_self hτ)
    have hper : PeriodicField (fun x => u (x, physicalTime scale origin τ)) :=
      fun x j => hu.velocityPeriodic (x, physicalTime scale origin τ) ((mem_before (x, physicalTime scale origin τ) T).mpr ht) j
    have h := periodicMixedConvectionAnalysisSum_eq_inner_finiteSourceTest
      (smooth_space_slice hu.velocitySmooth ht) hper hscale S E hE₀ a ha ha₁ second w hw hw₁
    change work τ = ⟪G τ, F τ⟫_ℂ
    simpa only [F, normalizedFourierSourceAt, dif_pos ht] using h
  have hconj : (fun τ => (starRingEnd ℂ) (work τ)) =ᶠ[ae (volume.restrict I)] fun τ => ⟪F τ, G τ⟫_ℂ := by
    filter_upwards [hworkEq] with τ hτ
    rw [hτ, inner_conj_symm]
  have hpair : IntegrableOn (fun τ => ⟪F τ, G τ⟫_ℂ) I :=
    (Complex.conjCLE.toContinuousLinearMap.integrable_comp hwork).congr hconj
  refine root_payment_of_periodic_source_charge hu hν hscale hr hrs hs x₀ hK G hpair hG ?_
  change d ≤ ‖∫ τ in I, ⟪F τ, G τ⟫_ℂ‖
  calc
    d ≤ |∫ τ in I, (work τ).re| := hcharge
    _ = |(∫ τ in I, work τ).re| := congrArg abs (Complex.reCLM.integral_comp_comm hwork)
    _ ≤ ‖∫ τ in I, work τ‖ := Complex.abs_re_le_norm _
    _ = ‖(starRingEnd ℂ) (∫ τ in I, work τ)‖ := (Complex.norm_conj _).symm
    _ = _ := congrArg norm ((integral_conj (μ := volume.restrict I) (f := work)).symm.trans (integral_congr_ae hconj))

/-- A crossing measured in physical time gives the ownership payment with
    the corresponding parabolic time factor. -/
theorem SolvesOn.root_payment_of_periodicMixedRegistry_physical_charge {T ν scale origin r s K b : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hscale : 0 < scale) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (x₀ : Space) (hK : 0 < K)
    (S : Finset ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : PeriodicFramePhase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1) (second : Bool)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ k l m, Measurable (w k l m))
    (hw₁ : ∀ k l m z, ‖w k l m z‖ ≤ 1) :
    let I := Ioc (normalizedTime scale origin r) (normalizedTime scale origin s)
    let cut (t : ℝ) (n : WaveVector) := if n ∈ E then velocityFourierCoeff (fun x => u (x, t)) n else 0
    let f (t : ℝ) := periodicSolenoidalSectionSignal E hE₀ (cut t)
    let v (t : ℝ) := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ (cut t)
    let D := E.product (Finset.univ : Finset (Fin 3))
    let G (t : ℝ) := finitePeriodicSourceTest scale (D.product D)
      (periodicMixedSourceKernel S E hE₀ a ha ha₁ (v t) second w)
    let work (t : ℝ) := (periodicDyadicConvectionAnalysisSum S (periodicMixedConvectionSignals (f t) (v t) second) w).re
    (∀ᵐ τ ∂volume.restrict I, ‖G (physicalTime scale origin τ)‖ ≤ K) →
    b ≤ |∫ t in r..s, work t| →
    ν * scale * b / K ≤ (dissipationMeasure T ν x₀ u (Ioc r s)).toReal := by
  intro I cut f v D G work hG hcharge
  have h := intervalIntegral.integral_comp_mul_add
    (a := normalizedTime scale origin r) (b := normalizedTime scale origin s)
    (c := scale⁻¹ ^ 2) work (pow_ne_zero _ (inv_ne_zero hscale.ne')) origin
  change (∫ τ in normalizedTime scale origin r..normalizedTime scale origin s, work (physicalTime scale origin τ)) =
    (scale⁻¹ ^ 2)⁻¹ • (∫ t in physicalTime scale origin (normalizedTime scale origin r)..
      physicalTime scale origin (normalizedTime scale origin s), work t) at h
  rw [physicalTime_normalizedTime hscale.ne', physicalTime_normalizedTime hscale.ne', inv_pow, inv_inv,
    smul_eq_mul, intervalIntegral.integral_of_le (normalizedTime_monotone scale origin hrs)] at h
  have hscaled : scale ^ 2 * b ≤ |∫ τ in I, work (physicalTime scale origin τ)| := by
    rw [h, abs_mul, abs_of_nonneg (sq_nonneg scale)]
    exact mul_le_mul_of_nonneg_left hcharge (sq_nonneg scale)
  have hpay := hu.root_payment_of_periodicMixedRegistry_charge (d := scale ^ 2 * b)
    hν hscale hr hrs hs x₀ hK S E hE₀ a ha ha₁ second w hw hw₁ hG hscaled
  convert hpay using 1
  field_simp [hscale.ne', hK.ne']

end NavierStokes
