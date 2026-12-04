import PeriodicFiniteRegistrySource

/-!
# Retention of the inputs of a mixed registry cell

A spatial source packet transposes back to two velocity packets, each
weighted by the inverse of the gradient multiplier. The packet in the
residual slot controls the size of the resulting mixed coefficient.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

local notation "Phase" => PeriodicFramePhase
local notation "PacketPoint" => PacketTorus × WaveVector
local notation "PacketTriple" => PacketPoint × PacketPoint × PacketPoint
local notation "VelocitySection" => (Fin 3 → PeriodicMeanZeroL2)

/-- The velocity profile corresponding to a finite section of a normalized
    dissipation packet. -/
noncomputable def ownershipInverseGradientPacket (D : Finset WaveVector) (z : OwnershipInputPacketIndex)
    (n : WaveVector) : ComplexVelocity :=
  if n ∈ D then fun j => ownershipInputPacketFourier z (n, j) / (frequencyMagnitude n : ℂ) else 0

/-- Passing the anti-Wick deficit through the finite Fourier section and
    Leray projection preserves its smallness in the physical velocity norm. -/
theorem norm_sq_periodicLerayLocalizedSectionSignal_sub_le (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (c : WaveVector → ComplexVelocity) (i : Fin 3) :
    let f := periodicSolenoidalSectionSignal E hE₀ c
    let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ c
    let g (j : Fin 3) := (f j : PeriodicSignalL2) - periodicDyadicAmbientAntiWick a ha ha₁ (f j)
    ‖f i - v i‖ ^ 2 ≤ 16 * ∑ j : Fin 3, ‖g j‖ ^ 2 := by
  intro f v g
  let d (n : WaveVector) (j : Fin 3) := periodicModeFunctional n (g j)
  have hd (n : WaveVector) (hn : n ∈ E) :
      d n = lerayMode n (c n) - fun j => UnitAddTorus.mFourierCoeff
        (periodicDyadicAmbientAntiWick a ha ha₁ (f j)) n := by
    funext j
    simp only [d, g, Pi.sub_apply, map_sub, periodicModeFunctional_apply]
    change UnitAddTorus.mFourierCoeff (periodicModeSynthesis E (fun m => lerayMode m (c m) j)) n - _ = _
    rw [mFourierCoeff_periodicModeSynthesis, if_pos hn]
  have hm (n : WaveVector) (hn : n ∈ E) :
      lerayMode n (c n) i - periodicDyadicLerayLocalizedModes E a ha ha₁ c n i = lerayMode n (d n) i := by
    rw [hd n hn, periodicDyadicLerayLocalizedModes, if_pos hn]
    change _ = periodicLerayModeLinear n (_ - _) i
    rw [map_sub]
    change _ = lerayMode n (lerayMode n (c n)) i - _
    rw [lerayMode_of_solenoidal (waveDot_lerayMode _ _)]
    rfl
  have heq : ((f i - v i : PeriodicMeanZeroL2) : PeriodicSignalL2) =
      periodicModeSynthesis E (fun n => lerayMode n (d n) i) := by
    change periodicModeSynthesis E (fun n => lerayMode n (c n) i) -
      periodicModeSynthesis E (fun n => periodicDyadicLerayLocalizedModes E a ha ha₁ c n i) = _
    simp only [periodicModeSynthesis, ← Finset.sum_sub_distrib, ← sub_smul]
    exact Finset.sum_congr rfl fun n hn => congrArg (fun z : ℂ => z • UnitAddTorus.mFourierBasis n) (hm n hn)
  change ‖((f i - v i : PeriodicMeanZeroL2) : PeriodicSignalL2)‖ ^ 2 ≤ _
  rw [heq, norm_sq_periodicModeSynthesis]
  calc
    _ ≤ ∑ n ∈ E, 16 * ∑ j : Fin 3, ‖d n j‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro n _
      let B := Real.sqrt (∑ j : Fin 3, ‖d n j‖ ^ 2)
      have hB : ‖d n‖ ≤ B := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j =>
        (Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).mpr
          (Finset.single_le_sum (fun k _ => sq_nonneg (‖d n k‖)) (Finset.mem_univ j))
      have hb := (norm_le_pi_norm _ i).trans ((norm_lerayMode_le n (d n)).trans
        (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℝ) ≤ 4)))
      calc
        _ ≤ (4 * B) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
        _ = _ := by rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]; norm_num
    _ = 16 * ∑ j : Fin 3, ∑ n ∈ E, ‖d n j‖ ^ 2 := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
      sum_norm_sq_periodicModeFunctional_le E (g j)) (by norm_num)

set_option maxHeartbeats 800000 in
/-- A weighted frame leakage bound certifies retention in the residual
    slot, including the pressure projection. -/
theorem norm_sq_periodicLerayLocalizedSectionSignal_sub_le_frame_deficit
    (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (c : WaveVector → ComplexVelocity) (i : Fin 3) :
    let f := periodicSolenoidalSectionSignal E hE₀ c
    let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ c
    ‖f i - v i‖ ^ 2 ≤ 16 * ∑ j : Fin 3,
      ∫ z, (1 - a z) ^ 2 * ‖periodicDyadicGaussianIsometry (f j) z‖ ^ 2 ∂periodicMultiscaleMeasure := by
  intro f v
  refine (norm_sq_periodicLerayLocalizedSectionSignal_sub_le E hE₀ a ha ha₁ c i).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro j _
  change ‖(f j : PeriodicSignalL2) - periodicDyadicAmbientAntiWick a ha ha₁ (f j)‖ ^ 2 ≤ _
  unfold periodicDyadicAmbientAntiWick
  rw [periodicAmbientAntiWick_apply_meanZero]
  change ‖f j - (periodicMultiscaleAntiWick _ _ _ _ _ a ha ha₁) (f j)‖ ^ 2 ≤ _
  have h := @norm_sq_antiWick_sub_apply_le PeriodicMeanZeroL2 Phase _ _ periodicMeanZeroComplete
    _ periodicMultiscaleMeasure periodicDyadicGaussianIsometry a (fun _ => 1) ha measurable_const
    ha₁ (fun _ => by norm_num) (f j)
  simpa only [antiWick_one, ContinuousLinearMap.one_apply] using h

/-- Pairing the finite section test with a packet atom applies the two
    section maps to the corresponding inverse-gradient packet profiles. -/
theorem inner_finiteSectionSourceTest_physicalSourcePacketAtom
    (S : Finset ℕ) (D₀ D₁ : Finset WaveVector) (L₀ L₁ : (WaveVector → ComplexVelocity) →ₗ[ℂ] VelocitySection)
    (v : VelocitySection) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ)
    (hw : ∀ k l m, Measurable (w k l m)) (hw₁ : ∀ k l m z, ‖w k l m z‖ ≤ 1)
    (z : OwnershipSpatialSourceIndex) :
    let A₀ := D₀.product (Finset.univ : Finset (Fin 3))
    let A₁ := D₁.product (Finset.univ : Finset (Fin 3))
    let H := periodicSectionSourceKernel S L₀ L₁ v w
    ⟪finitePeriodicSourceTest 1 (A₀.product A₁) H, physicalSourcePacketAtom z⟫_ℂ =
      periodicDyadicConvectionAnalysisSum S ![L₀ (ownershipInverseGradientPacket D₀ z.1),
        L₁ (ownershipInverseGradientPacket D₁ z.2), v] w := by
  intro A₀ A₁ H
  have hzero (D : Finset WaveVector) (x : OwnershipInputPacketIndex) (n : WaveVector) (hn : n ∉ D) :
      ownershipInverseGradientPacket D x n = 0 := if_neg hn
  rw [periodicSectionInputAnalysisSum_eq_sum_sourceKernel S D₀ D₁ _ _ (hzero D₀ z.1) (hzero D₁ z.2)
    L₀ L₁ v w hw hw₁, finitePeriodicSourceTest_one_eq_sum, sum_inner]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨hi₀, hi₁⟩ := Finset.mem_product.mp hi
  have hd₀ : i.1.1 ∈ D₀ := (Finset.mem_product.mp hi₀).1
  have hd₁ : i.2.1 ∈ D₁ := (Finset.mem_product.mp hi₁).1
  rw [inner_smul_left, ← HilbertBasis.repr_apply_apply, physicalPeriodicSourceBasis_repr,
    physicalSourcePacketAtom_fourier]
  change (starRingEnd ℂ) ((starRingEnd ℂ) (H i) /
      ((frequencyMagnitude i.1.1 : ℂ) * (frequencyMagnitude i.2.1 : ℂ))) * _ = _
  simp only [div_eq_mul_inv, mul_inv_rev, map_mul, map_inv₀, Complex.conj_conj, Complex.conj_ofReal,
    ownershipInverseGradientPacket, if_pos hd₀, if_pos hd₁, H]
  ring

theorem inner_finiteMixedSourceTest_physicalSourcePacketAtom
    (S : Finset ℕ) (E D : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (v : VelocitySection) (second : Bool) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ)
    (hw : ∀ k l m, Measurable (w k l m)) (hw₁ : ∀ k l m z, ‖w k l m z‖ ≤ 1)
    (z : OwnershipSpatialSourceIndex) :
    let A := D.product (Finset.univ : Finset (Fin 3))
    let H := periodicMixedSourceKernel S E hE₀ a ha ha₁ v second w
    ⟪finitePeriodicSourceTest 1 (A.product A) H, physicalSourcePacketAtom z⟫_ℂ =
      periodicDyadicConvectionAnalysisSum S (periodicMixedInputSignals E hE₀ a ha ha₁
        (ownershipInverseGradientPacket D z.1) (ownershipInverseGradientPacket D z.2) v second) w := by
  intro A H
  let U := periodicSolenoidalSectionLinear E hE₀
  let V := periodicLocalizedSectionLinear E hE₀ a ha ha₁
  let L₀ := if second then V else U - V
  let L₁ := if second then U - V else U
  have h := inner_finiteSectionSourceTest_physicalSourcePacketAtom S D D L₀ L₁ v w hw hw₁ z
  cases second <;> simpa only [periodicMixedInputSignals, H, periodicMixedSourceKernel, L₀, L₁, U, V,
    Bool.false_eq_true, if_true, if_false, LinearMap.sub_apply, periodicSolenoidalSectionLinear_apply,
    periodicLocalizedSectionLinear_apply] using h

/-- The source packet coefficient uses the same localized output as the
    original retained registry cell. -/
theorem inner_periodicLowMixedRegistrySourceTest_physicalSourcePacketAtom
    (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (second : Bool) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ)
    (hw : ∀ k l m, Measurable (w k l m)) (hw₁ : ∀ k l m z, ‖w k l m z‖ ≤ 1)
    (c : WaveVector → ComplexVelocity) (z : OwnershipSpatialSourceIndex) :
    let D := retainedRegistryInputModes N E
    let d (n : WaveVector) := if n ∈ D then c n else 0
    let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
    ⟪periodicLowMixedRegistrySourceTest S N E hE₀ a ha ha₁ second w c, physicalSourcePacketAtom z⟫_ℂ =
      periodicDyadicConvectionAnalysisSum S (periodicMixedInputSignals E hE₀ a ha ha₁
        (ownershipInverseGradientPacket D z.1) (ownershipInverseGradientPacket D z.2) v second) w := by
  intro D d v
  exact inner_finiteMixedSourceTest_physicalSourcePacketAtom S E D hE₀ a ha ha₁ v second w hw hw₁ z

/-- After the floor split, the two inverse-gradient packet profiles only
    use modes above the floor. The spatial packet index is unchanged. -/
theorem inner_periodicHighMixedRegistrySourceTest_physicalSourcePacketAtom
    (M : ℝ) (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (second : Bool) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ)
    (hw : ∀ k l m, Measurable (w k l m)) (hw₁ : ∀ k l m z, ‖w k l m z‖ ≤ 1)
    (c : WaveVector → ComplexVelocity) (z : OwnershipSpatialSourceIndex) :
    let D := (retainedRegistryInputModes N E).filter (fun n => M < frequencyMagnitude n)
    let d (n : WaveVector) := if n ∈ D then c n else 0
    let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
    ⟪periodicHighMixedRegistrySourceTest M S N E hE₀ a ha ha₁ second w c, physicalSourcePacketAtom z⟫_ℂ =
      periodicDyadicConvectionAnalysisSum S (periodicMixedInputSignals E hE₀ a ha ha₁
        (ownershipInverseGradientPacket D z.1) (ownershipInverseGradientPacket D z.2) v second) w := by
  intro D d v
  exact inner_finiteMixedSourceTest_physicalSourcePacketAtom S E D hE₀ a ha ha₁ v second w hw hw₁ z

/-- Retaining the packet in the residual slot bounds the source coefficient
    for any fixed receiver and bounded registry selector. -/
theorem exists_norm_inner_finiteMixedSourceTest_le_with_receiver (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (K : Finset ℤ) (S : Finset ℕ) (E : Finset WaveVector)
      (hE₀ : (0 : WaveVector) ∉ E),
      (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) → (∀ l ∈ S, l ≤ N) →
      ∀ (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
      (∀ k ∉ K, ∀ x : PacketPoint, a (k, x) = 0) →
      ∀ (second : Bool) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ),
      (∀ k l m, Measurable (w k l m)) → (∀ k l m z, ‖w k l m z‖ ≤ 1) →
      ∀ (D : Finset WaveVector) (v : VelocitySection) (z : OwnershipSpatialSourceIndex) (B V δ : ℝ),
      0 ≤ B → 0 ≤ V → 0 ≤ δ →
      let b := ownershipInverseGradientPacket D (if second then z.1 else z.2)
      let q := ownershipInverseGradientPacket D (if second then z.2 else z.1)
      (∀ j, ‖periodicSolenoidalSectionSignal E hE₀ b j‖ ≤ B) →
      (∀ j, ‖v j‖ ≤ V) →
      (∀ j, ‖periodicSolenoidalSectionSignal E hE₀ q j -
        periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ q j‖ ≤ δ) →
      ‖⟪finitePeriodicSourceTest 1 (sourceInputPairs D) (periodicMixedSourceKernel S E hE₀ a ha ha₁ v second w),
        physicalSourcePacketAtom z⟫_ℂ‖ ≤ C * B * V * δ := by
  obtain ⟨C₀, hC₀, hform⟩ := norm_periodicDyadicConvectionAnalysisSum_le_of_bounded_shells N
  obtain ⟨C₁, hC₁, hloc⟩ := exists_norm_periodicLerayLocalizedSectionSignal_le
  let L := max 1 C₁
  have hL : 0 ≤ L := zero_le_one.trans (le_max_left _ _)
  refine ⟨C₀ * L, mul_nonneg hC₀ hL, ?_⟩
  intro K S E hE₀ hK hS a ha ha₁ haK second w hw hw₁ D v z B V δ hB hV hδ b q hb hv hq
  rw [inner_finiteMixedSourceTest_physicalSourcePacketAtom S E D hE₀ a ha ha₁ v second w hw hw₁]
  let X := periodicMixedInputSignals E hE₀ a ha ha₁ (ownershipInverseGradientPacket D z.1)
    (ownershipInverseGradientPacket D z.2) v second
  change ‖periodicDyadicConvectionAnalysisSum S X w‖ ≤ C₀ * L * B * V * δ
  let M : Fin 3 → ℝ := if second then ![L * B, δ, V] else ![δ, L * B, V]
  have hLB : 0 ≤ L * B := mul_nonneg hL hB
  have hM (i : Fin 3) : 0 ≤ M i := by
    cases second <;> fin_cases i <;> first | exact hδ | exact hLB | exact hV
  have hX (i j : Fin 3) : ‖X i j‖ ≤ M i := by
    cases second <;> fin_cases i
    · exact hq j
    · exact (hb j).trans (le_mul_of_one_le_left hB (le_max_left 1 C₁))
    · exact hv j
    · exact (hloc K E hE₀ hK a ha ha₁ haK b B hB hb j).trans
        (mul_le_mul_of_nonneg_right (le_max_right 1 C₁) hB)
    · exact hq j
    · exact hv j
  refine (hform S X w hS hw₁ M hM hX).trans_eq ?_
  cases second
  · change C₀ * (δ * (L * B) * V) = _
    ring
  · change C₀ * (L * B * δ * V) = _
    ring

/-- Retaining the packet in the residual slot makes the corresponding
    physical source coefficient small for every bounded registry selector. -/
theorem exists_norm_inner_finiteMixedSourceTest_le_of_retention (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (K : Finset ℤ) (S : Finset ℕ) (E : Finset WaveVector)
      (hE₀ : (0 : WaveVector) ∉ E),
      (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) → (∀ l ∈ S, l ≤ N) →
      ∀ (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
      (∀ k ∉ K, ∀ x : PacketPoint, a (k, x) = 0) →
      ∀ (second : Bool) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ),
      (∀ k l m, Measurable (w k l m)) → (∀ k l m z, ‖w k l m z‖ ≤ 1) →
      ∀ (D : Finset WaveVector) (c : WaveVector → ComplexVelocity) (z : OwnershipSpatialSourceIndex) (B V δ : ℝ),
      0 ≤ B → 0 ≤ V → 0 ≤ δ →
      let b := ownershipInverseGradientPacket D (if second then z.1 else z.2)
      let q := ownershipInverseGradientPacket D (if second then z.2 else z.1)
      let d (n : WaveVector) := if n ∈ D then c n else 0
      (∀ j, ‖periodicSolenoidalSectionSignal E hE₀ b j‖ ≤ B) →
      (∀ j, ‖periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d j‖ ≤ V) →
      (∀ j, ‖periodicSolenoidalSectionSignal E hE₀ q j -
        periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ q j‖ ≤ δ) →
      let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
      ‖⟪finitePeriodicSourceTest 1 (sourceInputPairs D) (periodicMixedSourceKernel S E hE₀ a ha ha₁ v second w),
        physicalSourcePacketAtom z⟫_ℂ‖ ≤ C * B * V * δ := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_inner_finiteMixedSourceTest_le_with_receiver N
  refine ⟨C, hC, ?_⟩
  intro K S E hE₀ hK hS a ha ha₁ haK second w hw hw₁ D c z B V δ hB hV hδ b q d hb hv hq v
  exact hbound K S E hE₀ hK hS a ha ha₁ haK second w hw hw₁ D v z B V δ hB hV hδ hb hv hq

/-- The retention bound on the original retained input cut. -/
theorem exists_norm_inner_periodicLowMixedRegistrySourceTest_le_of_retention (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (K : Finset ℤ) (S : Finset ℕ) (E : Finset WaveVector)
      (hE₀ : (0 : WaveVector) ∉ E),
      (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) → (∀ l ∈ S, l ≤ N) →
      ∀ (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
      (∀ k ∉ K, ∀ x : PacketPoint, a (k, x) = 0) →
      ∀ (second : Bool) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ),
      (∀ k l m, Measurable (w k l m)) → (∀ k l m z, ‖w k l m z‖ ≤ 1) →
      ∀ (c : WaveVector → ComplexVelocity) (z : OwnershipSpatialSourceIndex) (B V δ : ℝ),
      0 ≤ B → 0 ≤ V → 0 ≤ δ →
      let D := retainedRegistryInputModes N E
      let b := ownershipInverseGradientPacket D (if second then z.1 else z.2)
      let q := ownershipInverseGradientPacket D (if second then z.2 else z.1)
      let d (n : WaveVector) := if n ∈ D then c n else 0
      (∀ j, ‖periodicSolenoidalSectionSignal E hE₀ b j‖ ≤ B) →
      (∀ j, ‖periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d j‖ ≤ V) →
      (∀ j, ‖periodicSolenoidalSectionSignal E hE₀ q j -
        periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ q j‖ ≤ δ) →
      ‖⟪periodicLowMixedRegistrySourceTest S N E hE₀ a ha ha₁ second w c,
        physicalSourcePacketAtom z⟫_ℂ‖ ≤ C * B * V * δ := by
  obtain ⟨C, hC, hpair⟩ := exists_norm_inner_finiteMixedSourceTest_le_of_retention N
  exact ⟨C, hC, fun K S E hE₀ hK hS a ha ha₁ haK second w hw hw₁ =>
    hpair K S E hE₀ hK hS a ha ha₁ haK second w hw hw₁ (retainedRegistryInputModes N E)⟩

set_option maxHeartbeats 900000 in
/-- On a regular prefix, a common finite packet list reduces the integrated
    mixed work estimate to retention in the active residual slot. -/
theorem SolvesOn.exists_lowMixedRegistry_work_bound_of_packet_retention {T ν s ε : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (hs : s < T) (hε : 0 < ε) (N : ℕ) :
    ∃ M > (0 : ℝ), ∃ C > (0 : ℝ), ∃ A ≥ (0 : ℝ), ∃ J : Finset OwnershipSpatialSourceIndex,
      ∀ (K : Finset ℤ) (S : Finset ℕ), (∀ k ∈ S, k < N) →
      ∀ (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E),
      (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) → (∀ k ∈ S, periodicDyadicBandModes (k : ℤ) ⊆ E) →
      ∀ (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
      (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
      ∀ (second : Bool) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ),
      (∀ k l m, Measurable (w k l m)) → (∀ k l m z, ‖w k l m z‖ ≤ 1) →
      ∀ {r q B V δ : ℝ}, 0 ≤ r → q ∈ Ioc r s → 0 ≤ B → 0 ≤ V → 0 ≤ δ →
      let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
      let D := retainedRegistryInputModes N E
      let d (t : ℝ) (n : WaveVector) := if n ∈ D then c t n else 0
      let f (t : ℝ) := periodicSolenoidalSectionSignal E hE₀ (c t)
      let v (t : ℝ) := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ (c t)
      let b (z : OwnershipSpatialSourceIndex) := ownershipInverseGradientPacket D (if second then z.1 else z.2)
      let e (z : OwnershipSpatialSourceIndex) := ownershipInverseGradientPacket D (if second then z.2 else z.1)
      (∀ z ∈ J, ∀ j, ‖periodicSolenoidalSectionSignal E hE₀ (b z) j‖ ≤ B) →
      (∀ t ∈ Ioc r q, ∀ j, ‖periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ (d t) j‖ ≤ V) →
      (∀ z ∈ J, 16 * ∑ j : Fin 3, ∫ x, (1 - a x) ^ 2 *
        ‖periodicDyadicGaussianIsometry (periodicSolenoidalSectionSignal E hE₀ (e z) j) x‖ ^ 2
          ∂periodicMultiscaleMeasure ≤ δ ^ 2) →
      |∫ t in r..q, (periodicDyadicConvectionAnalysisSum S (periodicMixedConvectionSignals (f t) (v t) second) w).re| ≤
        (Real.sqrt (J.card : ℝ) * (A * B * V * δ) + ε * M) * C * (q - r) := by
  obtain ⟨M, hM, C, hC, J, hWork⟩ := hu.exists_lowMixedRegistry_work_bound_of_spatial_retention hν hs hε N
  obtain ⟨A, hA, hPair⟩ := exists_norm_inner_periodicLowMixedRegistrySourceTest_le_of_retention N
  refine ⟨M, hM, C, hC, A, hA, J, ?_⟩
  intro K S hN E hE₀ hK hS a ha ha₁ haK second w hw hw₁ r q B V δ hr hq hB hV hδ c D d f v b e hb hv he
  apply hWork K S hN E hE₀ hK hS a ha ha₁ haK second w hw hw₁ hr hq (by positivity : 0 ≤ A * B * V * δ)
  intro t ht z hz
  have hres j := le_of_sq_le_sq
    ((norm_sq_periodicLerayLocalizedSectionSignal_sub_le_frame_deficit E hE₀ a ha ha₁ (e z) j).trans (he z hz)) hδ
  exact hPair K S E hE₀ hK (fun k hk => (hN k hk).le) a ha ha₁ haK second w hw hw₁ (c t) z
    B V δ hB hV hδ (hb z hz) (hv t ht) hres

/-- The norms of the inverse-gradient packets cut from a finite Fourier
    universe are bounded uniformly over padded Fourier sections. -/
theorem exists_uniform_norm_inverseGradientPacket_cuts (U : Finset WaveVector) (hU₀ : (0 : WaveVector) ∉ U)
    (P : Finset OwnershipInputPacketIndex) :
    ∃ B ≥ (0 : ℝ), ∀ (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (D : Finset WaveVector),
      D ⊆ U → D ⊆ E → ∀ j ∈ P, ∀ i : Fin 3,
      ‖periodicSolenoidalSectionSignal E hE₀ (ownershipInverseGradientPacket D j) i‖ ≤ B := by
  let f (D : Finset WaveVector) (j : OwnershipInputPacketIndex) (i : Fin 3) :=
    periodicSolenoidalSectionSignal U hU₀ (ownershipInverseGradientPacket D j) i
  let B := ∑ D ∈ U.powerset, ∑ j ∈ P, ∑ i : Fin 3, ‖f D j i‖
  refine ⟨B, Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _), ?_⟩
  intro E hE₀ D hDU hDE j hj i
  have hD₀ : (0 : WaveVector) ∉ D := fun h => hU₀ (hDU h)
  have hzero (n : WaveVector) (hn : n ∉ D) : ownershipInverseGradientPacket D j n = 0 := if_neg hn
  have hf : periodicSolenoidalSectionSignal E hE₀ (ownershipInverseGradientPacket D j) i = f D j i :=
    (periodicSolenoidalSectionSignal_eq_on_support hD₀ hE₀ hDE _ hzero i).trans
      (periodicSolenoidalSectionSignal_eq_on_support hD₀ hU₀ hDU _ hzero i).symm
  rw [hf]
  calc
    _ ≤ ∑ l : Fin 3, ‖f D j l‖ := Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    _ ≤ ∑ l ∈ P, ∑ i : Fin 3, ‖f D l i‖ := Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) hj
    _ ≤ B := Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.mem_powerset.mpr hDU)

/-- When the active shells cover the high part of a packet, its inactive
    coefficients come entirely from the low Fourier cut. -/
theorem periodicDyadic_inverseGradientPacket_ae_eq_lowCut_off_cover (K : Finset ℤ)
    {D E : Finset WaveVector} (hDE : D ⊆ E) (hE₀ : (0 : WaveVector) ∉ E) (Λ : ℝ)
    (hcover : ∀ n ∈ D, Λ ≤ frequencyMagnitude n → ∀ k, n ∈ periodicDyadicBandModes k → k ∈ K)
    (j : OwnershipInputPacketIndex) (i : Fin 3) :
    let Dlow := D.filter (fun n => frequencyMagnitude n < Λ)
    ∀ᵐ z ∂periodicMultiscaleMeasure, z.1 ∉ K →
      periodicDyadicGaussianIsometry
        (periodicSolenoidalSectionSignal E hE₀ (ownershipInverseGradientPacket D j) i) z =
      periodicDyadicGaussianIsometry
        (periodicSolenoidalSectionSignal E hE₀ (ownershipInverseGradientPacket Dlow j) i) z := by
  classical
  intro Dlow
  let Dhigh := D.filter (fun n => Λ ≤ frequencyMagnitude n)
  let V := periodicDyadicGaussianIsometry
  let F := periodicSolenoidalSectionLinear E hE₀
  let low := ownershipInverseGradientPacket Dlow j
  let high := ownershipInverseGradientPacket Dhigh j
  have hsplit : ownershipInverseGradientPacket D j = low + high := by
    funext n
    by_cases hn : n ∈ D
    · by_cases hΛ : Λ ≤ frequencyMagnitude n
      · simp [low, high, Dlow, Dhigh, ownershipInverseGradientPacket, hn, hΛ, not_lt.mpr hΛ]
      · simp [low, high, Dlow, Dhigh, ownershipInverseGradientPacket, hn, hΛ, lt_of_not_ge hΛ]
    · simp [low, high, Dlow, Dhigh, ownershipInverseGradientPacket, hn]
  have hHighE : Dhigh ⊆ E := (Finset.filter_subset _ _).trans hDE
  have hHigh₀ : (0 : WaveVector) ∉ Dhigh := fun h => hE₀ (hHighE h)
  have hHighCov (n : WaveVector) (hn : n ∈ Dhigh) :
      ∀ k, n ∈ periodicDyadicBandModes k → k ∈ K := by
    obtain ⟨hnD, hnΛ⟩ := Finset.mem_filter.mp hn
    exact hcover n hnD hnΛ
  have hHigh (n : WaveVector) (hn : n ∉ Dhigh) : high n = 0 := if_neg hn
  have hzero : ∀ᵐ z ∂periodicMultiscaleMeasure, z.1 ∉ K → V (F high i) z = 0 := by
    change ∀ᵐ z ∂periodicMultiscaleMeasure, z.1 ∉ K →
      V (periodicSolenoidalSectionSignal E hE₀ high i) z = 0
    rw [periodicSolenoidalSectionSignal_eq_on_support hHigh₀ hE₀ hHighE high hHigh]
    exact periodicDyadicGaussianIsometry_ae_eq_zero_off_cover K Dhigh hHigh₀ hHighCov
      (fun n => lerayMode n (high n) i)
  filter_upwards [hzero, Lp.coeFn_add (V (F low i)) (V (F high i))] with z hz hadd hk
  change V (F (ownershipInverseGradientPacket D j) i) z = V (F low i) z
  rw [hsplit, F.map_add, Pi.add_apply, V.map_add, hadd, Pi.add_apply, hz hk, add_zero]

end NavierStokes
