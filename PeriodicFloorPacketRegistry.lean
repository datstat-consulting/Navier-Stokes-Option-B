import PeriodicFloorResiduals
import PeriodicFiniteClusterRegistry

/-!
# Packet records for the recurrent floor remainder

A shell cutoff fixes one Fourier support for the remainder tests before
the hull is chosen. Their charge can then be detected on a common finite
list of spatial packet pairs with their actual input support.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

local notation "Phase" => PeriodicFramePhase
local notation "PacketPoint" => PacketTorus × WaveVector
local notation "PacketTriple" => PacketPoint × PacketPoint × PacketPoint

private theorem sourceInputPairs_subset_of_factors {D₀ D₁ D : Finset WaveVector} (h₀ : D₀ ⊆ D) (h₁ : D₁ ⊆ D) :
    (D₀.product (Finset.univ : Finset (Fin 3))).product (D₁.product (Finset.univ : Finset (Fin 3))) ⊆ sourceInputPairs D := by
  intro z hz
  obtain ⟨hz₀, hz₁⟩ := Finset.mem_product.mp hz
  exact mem_sourceInputPairs.mpr ⟨h₀ (Finset.mem_product.mp hz₀).1, h₁ (Finset.mem_product.mp hz₁).1⟩

theorem periodicFloorRemainderSourceTest_repr_eq_zero_of_notMem (M : ℝ) (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector)
    (hE₀ : (0 : WaveVector) ∉ E) (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (core : Set Phase) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (c : WaveVector → ComplexVelocity)
    (z : PeriodicSourceIndex) (hz : z ∉ sourceInputPairs (retainedRegistryInputModes N E)) :
    physicalPeriodicSourceBasis.repr (periodicFloorRemainderSourceTest M S N E hE₀ a ha ha₁ core w c) z = 0 := by
  let D := retainedRegistryInputModes N E
  let Dₗ := D.filter (fun n => frequencyMagnitude n ≤ M)
  let Dₕ := D.filter (fun n => M < frequencyMagnitude n)
  have hₗ : Dₗ ⊆ D := Finset.filter_subset _ _
  have hₕ : Dₕ ⊆ D := Finset.filter_subset _ _
  have hzero (J : Finset PeriodicSourceIndex) (hJ : J ⊆ sourceInputPairs D) (H : PeriodicSourceIndex → ℂ) :
      physicalPeriodicSourceBasis.repr (finitePeriodicSourceTest 1 J H) z = 0 :=
    finitePeriodicSourceTest_one_repr_eq_zero_of_notMem J H z (fun h => hz (hJ h))
  unfold periodicFloorRemainderSourceTest
  simp only [map_add, lp.coeFn_add, Pi.add_apply]
  rw [hzero _ (sourceInputPairs_subset_of_factors hₗ hₗ) _, hzero _ (sourceInputPairs_subset_of_factors hₗ hₕ) _,
    hzero _ (sourceInputPairs_subset_of_factors hₕ hₗ) _, add_zero, add_zero]

set_option maxHeartbeats 900000 in
theorem continuousOn_periodicFloorRemainderSourceTest {I : Set ℝ} (M : ℝ) (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector)
    (hE₀ : (0 : WaveVector) ∉ E) (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (core : Set Phase) (hcore : MeasurableSet core)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ k l m, Measurable (w k l m))
    (hw₁ : ∀ k l m z, ‖w k l m z‖ ≤ 1) (c : ℝ → WaveVector → ComplexVelocity)
    (hc : ∀ n, ContinuousOn (fun t => c t n) I) :
    ContinuousOn (fun t => periodicFloorRemainderSourceTest M S N E hE₀ a ha ha₁ core w (c t)) I := by
  let D := retainedRegistryInputModes N E
  let d (t : ℝ) (n : WaveVector) := if n ∈ D then c t n else 0
  let v (t : ℝ) := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ (d t)
  have hd (n : WaveVector) : ContinuousOn (fun t => d t n) I := by
    by_cases hn : n ∈ D
    · simpa only [d, if_pos hn] using hc n
    · simp only [d, if_neg hn]; exact continuousOn_const
  have hv := continuousOn_periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d hd
  let U₁ (_ l _ : ℕ) : Set PacketTriple := {z | ((l : ℤ), z.2.1) ∈ core}
  let U₀ (k _ _ : ℕ) : Set PacketTriple := {z | ((k : ℤ), z.1) ∈ core}
  have hU₁ (k l m : ℕ) : MeasurableSet (U₁ k l m) :=
    hcore.preimage (measurable_const.prodMk (measurable_fst.comp measurable_snd))
  have hU₀ (k l m : ℕ) : MeasurableSet (U₀ k l m) := hcore.preimage (measurable_const.prodMk measurable_fst)
  have htest (J : Finset PeriodicSourceIndex) (L₀ L₁ : (WaveVector → ComplexVelocity) →ₗ[ℂ] (Fin 3 → PeriodicMeanZeroL2))
      (w' : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hwm : ∀ k l m, Measurable (w' k l m)) (hwn : ∀ k l m z, ‖w' k l m z‖ ≤ 1) :
      ContinuousOn (fun t => finitePeriodicSourceTest 1 J (periodicSectionSourceKernel S L₀ L₁ (v t) w')) I :=
    continuousOn_finitePeriodicSourceTest_one J _ fun z _ => continuousOn_periodicSectionSourceKernel S L₀ L₁ v hv w' hwm hwn z
  exact ((htest _ _ _ w hw hw₁).add
    (htest _ _ _ (fun k l m => (U₁ k l m)ᶜ.indicator (w k l m))
      (fun k l m => (hw k l m).indicator (hU₁ k l m).compl)
      (fun k l m z => (norm_indicator_le_norm_self _ _).trans (hw₁ k l m z)))).add
    (htest _ _ _ (fun k l m => (U₀ k l m)ᶜ.indicator (w k l m))
      (fun k l m => (hw k l m).indicator (hU₀ k l m).compl)
      (fun k l m z => (norm_indicator_le_norm_self _ _).trans (hw₁ k l m z)))

set_option maxHeartbeats 1150000 in
/-- The residual source tests grow at most as the fifth power of the
    retained frequency radius, uniformly in the selector and the input pairs. -/
theorem SolvesOn.exists_uniform_retainedSectionSourceTest_bound_pow {T ν : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) (t : ℝ), t ∈ Ico 0 T → ∀ (K : Finset ℤ) (S : Finset ℕ) (E : Finset WaveVector)
      (hE₀ : (0 : WaveVector) ∉ E), (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) → (∀ k ∈ S, k ≤ N) →
      ∀ (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
      (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
      ∀ (w : ℕ → ℕ → ℕ → PacketTriple → ℂ), (∀ k l m z, ‖w k l m z‖ ≤ 1) →
      let D := retainedRegistryInputModes N E
      let d (n : WaveVector) := if n ∈ D then velocityFourierCoeff (fun x => u (x, t)) n else 0
      let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
      let F := periodicSolenoidalSectionLinear E hE₀
      let R := F - periodicLocalizedSectionLinear E hE₀ a ha ha₁
      ∀ (J : Finset PeriodicSourceIndex), J ⊆ sourceInputPairs D → ∀ b₀ b₁ : Bool,
      ‖finitePeriodicSourceTest 1 J (periodicSectionSourceKernel S (if b₀ then R else F) (if b₁ then R else F) v w)‖ ≤
        C * periodicDyadicScale (N : ℤ) ^ 5 := by
  obtain ⟨C₀, hC₀, hkernel⟩ := exists_norm_periodicSectionSourceKernel_le_of_residual_pow
  obtain ⟨C₁, hC₁, hloc⟩ := exists_norm_periodicLerayLocalizedSectionSignal_le
  let A := Real.sqrt (cellEnergy 0 u₀)
  let V := C₁ * A
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hV : 0 ≤ V := mul_nonneg hC₁ hA
  let C := 1 + 24 * C₀ * V
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro N t ht K S E hE₀ hK hS a ha ha₁ haK w hw D d v F R J hJ b₀ b₁
  let ρ := periodicDyadicScale (N : ℤ)
  have hρ : 0 < ρ := periodicDyadicScale_pos _
  have hρ₁ : 1 ≤ ρ := by
    simpa only [ρ, periodicDyadicScale, zpow_natCast] using
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := N))
  let U := annularCutoffModes (4 * ρ)
  let W (z : PeriodicSourceIndex) := (frequencyMagnitude z.1.1 ^ 2 * frequencyMagnitude z.2.1 ^ 2)⁻¹
  let Z := ∑ z ∈ sourceInputPairs U, W z
  let Y := C₀ * ρ ^ 4 * V
  let B := Y * Real.sqrt Z
  have hY : 0 ≤ Y := by dsimp only [Y]; positivity
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun _ _ => by dsimp only [W]; positivity
  have hB : 0 ≤ B := mul_nonneg hY (Real.sqrt_nonneg _)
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
  have hroot : Real.sqrt Z ≤ 24 * ρ := by
    have hsum := sum_inv_frequency_sq_le_of_radius U (show 1 ≤ 4 * ρ by linarith only [hρ₁])
      (fun n hn => (mem_annularCutoffModes.mp hn).2)
    rw [hZfactor, Real.sqrt_sq (Finset.sum_nonneg fun _ _ => by dsimp only [weight]; positivity), hmodeSum]
    linarith only [hsum]
  have hDE : D ⊆ E := Finset.filter_subset _ _
  have hDU : D ⊆ U := retainedRegistryInputModes_subset_cutoff N E hE₀
  have hv (j : Fin 3) : ‖v j‖ ≤ V := hloc K E hE₀ hK a ha ha₁ haK d A hA
    (fun i => hu.norm_cutSolenoidalSection_le_initial hν ht D E hE₀ hDE i) j
  have htest (J : Finset PeriodicSourceIndex) (hJ : J ⊆ sourceInputPairs D) (H : PeriodicSourceIndex → ℂ)
      (hH : ∀ z, ‖H z‖ ≤ Y) : ‖finitePeriodicSourceTest 1 J H‖ ≤ B := by
    have hzero (z : PeriodicSourceIndex) (hz : z ∈ J) : z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 := by
      obtain ⟨h₀, h₁⟩ := mem_sourceInputPairs.mp (hJ hz)
      exact ⟨fun h => hE₀ (h ▸ hDE h₀), fun h => hE₀ (h ▸ hDE h₁)⟩
    have hJU : J ⊆ sourceInputPairs U := fun z hz => by
      obtain ⟨h₀, h₁⟩ := mem_sourceInputPairs.mp (hJ hz)
      exact mem_sourceInputPairs.mpr ⟨hDU h₀, hDU h₁⟩
    apply le_of_sq_le_sq _ hB
    rw [norm_sq_finitePeriodicSourceTest zero_lt_one _ hzero, one_pow, one_mul,
      show B ^ 2 = Y ^ 2 * Z by dsimp only [B]; rw [mul_pow, Real.sq_sqrt hZ]]
    calc
      _ ≤ ∑ z ∈ J, Y ^ 2 * W z := by
        apply Finset.sum_le_sum
        intro z _
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hH z) 2)
          (inv_nonneg.mpr (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
      _ ≤ ∑ z ∈ sourceInputPairs U, Y ^ 2 * W z :=
        Finset.sum_le_sum_of_subset_of_nonneg hJU (fun z _ _ => by dsimp only [W]; positivity)
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hH (z : PeriodicSourceIndex) :
      ‖periodicSectionSourceKernel S (if b₀ then R else F) (if b₁ then R else F) v w z‖ ≤ Y := by
    simpa only [Y, ρ, periodicDyadicScale, zpow_natCast] using
      hkernel N K S E hE₀ hK hS a ha ha₁ haK v w hw V hV hv b₀ b₁ z
  exact (htest J hJ _ hH).trans (show B ≤ C * ρ ^ 5 from calc
    _ ≤ Y * (24 * ρ) := mul_le_mul_of_nonneg_left hroot hY
    _ = (24 * C₀ * V) * ρ ^ 5 := by dsimp only [Y]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) (by positivity))

/-- A fixed cutoff gives a common bound for the retained source tests. -/
theorem SolvesOn.exists_uniform_retainedSectionSourceTest_bound {T ν : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (N : ℕ) :
    ∃ B > (0 : ℝ), ∀ t ∈ Ico 0 T, ∀ (K : Finset ℤ) (S : Finset ℕ) (E : Finset WaveVector)
      (hE₀ : (0 : WaveVector) ∉ E), (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) → (∀ k ∈ S, k ≤ N) →
      ∀ (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
      (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
      ∀ (w : ℕ → ℕ → ℕ → PacketTriple → ℂ), (∀ k l m z, ‖w k l m z‖ ≤ 1) →
      let D := retainedRegistryInputModes N E
      let d (n : WaveVector) := if n ∈ D then velocityFourierCoeff (fun x => u (x, t)) n else 0
      let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
      let F := periodicSolenoidalSectionLinear E hE₀
      let R := F - periodicLocalizedSectionLinear E hE₀ a ha ha₁
      ∀ (J : Finset PeriodicSourceIndex), J ⊆ sourceInputPairs D → ∀ b₀ b₁ : Bool,
      ‖finitePeriodicSourceTest 1 J (periodicSectionSourceKernel S (if b₀ then R else F) (if b₁ then R else F) v w)‖ ≤ B := by
  obtain ⟨C, hC, htest⟩ := hu.exists_uniform_retainedSectionSourceTest_bound_pow hν
  exact ⟨C * periodicDyadicScale (N : ℤ) ^ 5, mul_pos hC (pow_pos (periodicDyadicScale_pos _) 5), htest N⟩

/-- The bound for each retained source test also bounds their three-term
    floor remainder. -/
theorem SolvesOn.exists_uniform_floorRemainderSourceTest_bound {T ν : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (N : ℕ) :
    ∃ B > (0 : ℝ), ∀ t ∈ Ico 0 T, ∀ (M : ℝ) (K : Finset ℤ) (S : Finset ℕ) (E : Finset WaveVector)
      (hE₀ : (0 : WaveVector) ∉ E), (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) → (∀ k ∈ S, k ≤ N) →
      ∀ (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
      (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
      ∀ (core : Set Phase) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ), (∀ k l m z, ‖w k l m z‖ ≤ 1) →
      ‖periodicFloorRemainderSourceTest M S N E hE₀ a ha ha₁ core w (velocityFourierCoeff (fun x => u (x, t)))‖ ≤ B := by
  obtain ⟨B, hB, htest⟩ := hu.exists_uniform_retainedSectionSourceTest_bound hν N
  refine ⟨3 * B, by positivity, ?_⟩
  intro t ht M K S E hE₀ hK hS a ha ha₁ haK core w hw
  let D := retainedRegistryInputModes N E
  let Dₗ := D.filter (fun n => frequencyMagnitude n ≤ M)
  let Dₕ := D.filter (fun n => M < frequencyMagnitude n)
  let Jₗ := Dₗ.product (Finset.univ : Finset (Fin 3))
  let Jₕ := Dₕ.product (Finset.univ : Finset (Fin 3))
  let d (n : WaveVector) := if n ∈ D then velocityFourierCoeff (fun x => u (x, t)) n else 0
  let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
  let F := periodicSolenoidalSectionLinear E hE₀
  let R := F - periodicLocalizedSectionLinear E hE₀ a ha ha₁
  let w₁ (k l m : ℕ) := ({z : PacketTriple | ((l : ℤ), z.2.1) ∈ core}ᶜ).indicator (w k l m)
  let w₀ (k l m : ℕ) := ({z : PacketTriple | ((k : ℤ), z.1) ∈ core}ᶜ).indicator (w k l m)
  have hₗ : Dₗ ⊆ D := Finset.filter_subset _ _
  have hₕ : Dₕ ⊆ D := Finset.filter_subset _ _
  have h₁ (k l m : ℕ) (z : PacketTriple) : ‖w₁ k l m z‖ ≤ 1 := (norm_indicator_le_norm_self _ _).trans (hw k l m z)
  have h₀ (k l m : ℕ) (z : PacketTriple) : ‖w₀ k l m z‖ ≤ 1 := (norm_indicator_le_norm_self _ _).trans (hw k l m z)
  let Tₗₗ := finitePeriodicSourceTest 1 (Jₗ.product Jₗ) (periodicSectionSourceKernel S F F v w)
  let Tₗₕ := finitePeriodicSourceTest 1 (Jₗ.product Jₕ) (periodicSectionSourceKernel S F R v w₁)
  let Tₕₗ := finitePeriodicSourceTest 1 (Jₕ.product Jₗ) (periodicSectionSourceKernel S R F v w₀)
  have hll : ‖Tₗₗ‖ ≤ B := htest t ht K S E hE₀ hK hS a ha ha₁ haK w hw _ (sourceInputPairs_subset_of_factors hₗ hₗ) false false
  have hlh : ‖Tₗₕ‖ ≤ B := htest t ht K S E hE₀ hK hS a ha ha₁ haK w₁ h₁ _ (sourceInputPairs_subset_of_factors hₗ hₕ) false true
  have hhl : ‖Tₕₗ‖ ≤ B := htest t ht K S E hE₀ hK hS a ha ha₁ haK w₀ h₀ _ (sourceInputPairs_subset_of_factors hₕ hₗ) true false
  change ‖Tₗₗ + Tₗₕ + Tₕₗ‖ ≤ 3 * B
  have h := (norm_add_le (Tₗₗ + Tₗₕ) Tₕₗ).trans
    (add_le_add ((norm_add_le Tₗₗ Tₗₕ).trans (add_le_add hll hlh)) hhl)
  linarith only [h]

set_option maxHeartbeats 900000 in
/-- Every sufficiently charged floor remainder emits a packet bundle
    from the same spatial list, chosen before the hull and selector. -/
theorem SolvesOn.exists_floorRemainder_spatial_packet_registry {T ν s minimumCharge : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (hs : s < T) (hmin : 0 < minimumCharge) (N : ℕ) :
    ∃ B > (0 : ℝ), ∃ J : Finset OwnershipSpatialSourceIndex,
      ∀ (M : ℝ) (K : Finset ℤ) (S : Finset ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E),
      (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) → (∀ k ∈ S, k ≤ N) →
      ∀ (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
      (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
      ∀ (core : Set Phase), MeasurableSet core → ∀ (w : ℕ → ℕ → ℕ → PacketTriple → ℂ),
      (∀ k l m, Measurable (w k l m)) → (∀ k l m z, ‖w k l m z‖ ≤ 1) →
      ∀ {r q b : ℝ}, 0 ≤ r → q ∈ Ioc r s → minimumCharge ≤ b →
      let D := retainedRegistryInputModes N E
      let G (t : ℝ) := periodicFloorRemainderSourceTest M S N E hE₀ a ha ha₁ core w
        (velocityFourierCoeff (fun x => u (x, t)))
      b ≤ |∫ t in r..q, (⟪G t, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re| →
      ∃ P : Finset OwnershipInteractionPacketIndex,
        (∀ z ∈ P, z.2 ∈ J ∧ (ownershipInputPacketModes z.2.1 ∩ D).Nonempty ∧
          (ownershipInputPacketModes z.2.2 ∩ D).Nonempty) ∧
        (b / (2 * B * Real.sqrt (q - r))) ^ 2 ≤
          ∑ z ∈ P, ‖∫ t in Ioc r q, ⟪ownershipInteractionPacketAtom (r := r) (s := q) z t,
            normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2 := by
  obtain ⟨B, hB, htest⟩ := hu.exists_uniform_floorRemainderSourceTest_bound hν N
  let U := annularCutoffModes (4 * periodicDyadicScale (N : ℤ))
  obtain ⟨J, hJ⟩ := hu.exists_finiteSupportedSource_spatial_packet_registry hs hmin hB U
  refine ⟨B, hB, J, ?_⟩
  intro M K S E hE₀ hK hS a ha ha₁ haK core hcore w hw hw₁ r q b hr hq hbmin D G hcharge
  have hG := continuousOn_periodicFloorRemainderSourceTest M S N E hE₀ a ha ha₁ core hcore w hw hw₁
    (fun t => velocityFourierCoeff (fun x => u (x, t))) (hu.continuousOn_velocityFourierCoeff hs)
  refine hJ D (retainedRegistryInputModes_subset_cutoff N E hE₀) G hG hr hq hbmin ?_ ?_ hcharge
  · intro t ht
    exact htest t ⟨hr.trans ht.1.le, ht.2.trans_lt (hq.2.trans_lt hs)⟩ M K S E hE₀ hK hS a ha ha₁ haK core w hw₁
  · intro t _ z hz
    exact periodicFloorRemainderSourceTest_repr_eq_zero_of_notMem M S N E hE₀ a ha ha₁ core w _ z hz

set_option maxHeartbeats 900000 in
/-- The common spatial list fixes the below-frontier input records before
    any floor remainder is selected. A charged remainder detects either
    an input already above its frontier at reset or a strictly earlier hit. -/
theorem SolvesOn.exists_floorRemainder_input_crossing_registry {T ν r s minimumCharge : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (hr : 0 ≤ r) (hrs : r < s) (hs : s < T) (hmin : 0 < minimumCharge) (N : ℕ) :
    ∃ frontier > (0 : ℝ), ∃ J : Finset OwnershipSpatialSourceIndex,
      let U := ownershipRegistryInputLabels J
      ∃ records : Finset (Finset OwnershipInputPacketIndex × ℝ), records.card ≤ 2 ^ U.card ∧
        (∀ x ∈ records, x.1 ⊆ U ∧ x.2 ∈ Ioc r s ∧ hu.ownershipInputClusterPower x.1 x.2 = frontier ∧
          ∀ t ∈ Ico r x.2, hu.ownershipInputClusterPower x.1 t < frontier) ∧
        ∀ (M : ℝ) (K : Finset ℤ) (S : Finset ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E),
        (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) → (∀ k ∈ S, k ≤ N) →
        ∀ (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
        (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
        ∀ (core : Set Phase), MeasurableSet core → ∀ (w : ℕ → ℕ → ℕ → PacketTriple → ℂ),
        (∀ k l m, Measurable (w k l m)) → (∀ k l m z, ‖w k l m z‖ ≤ 1) →
        ∀ {q b : ℝ}, q ∈ Ioc r s → minimumCharge ≤ b →
        let G (t : ℝ) := periodicFloorRemainderSourceTest M S N E hE₀ a ha ha₁ core w
          (velocityFourierCoeff (fun x => u (x, t)))
        b ≤ |∫ t in r..q, (⟪G t, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re| →
        ∃ P ⊆ U, (∀ z ∈ P, (ownershipInputPacketModes z ∩ retainedRegistryInputModes N E).Nonempty) ∧
          (frontier ≤ hu.ownershipInputClusterPower P r ∨ ∃ t ∈ Ioo r q, (P, t) ∈ records) := by
  obtain ⟨B, hB, J, hpacket⟩ := hu.exists_floorRemainder_spatial_packet_registry hν hs hmin N
  obtain ⟨frontier, hfrontier, records, hcard, hrec, hfind⟩ :=
    hu.exists_registry_input_crossing_records_of_spatial_packets hr hrs hs hmin hB J
  refine ⟨frontier, hfrontier, J, records, hcard, hrec, ?_⟩
  intro M K S E hE₀ hK hS a ha ha₁ haK core hcore w hw hw₁ q b hq hbmin G hcharge
  obtain ⟨P, hP, hmass⟩ := hpacket M K S E hE₀ hK hS a ha ha₁ haK core hcore w hw hw₁ hr hq hbmin hcharge
  exact hfind (retainedRegistryInputModes N E) hq hbmin P hP hmass

set_option maxHeartbeats 1150000 in
/-- An excess over the sum of cell tolerances selects the first charged
    floor cell and its input cluster from the preassigned record list. -/
theorem SolvesOn.exists_floorRemainder_input_record_of_terminal_excess {ι : Type*} {T ν r s minimumCharge : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (hr : 0 ≤ r) (hrs : r < s) (hs : s < T) (hmin : 0 < minimumCharge) (N : ℕ) :
    ∃ frontier > (0 : ℝ), ∃ J : Finset OwnershipSpatialSourceIndex,
      let U := ownershipRegistryInputLabels J
      ∃ records : Finset (Finset OwnershipInputPacketIndex × ℝ), records.card ≤ 2 ^ U.card ∧
        (∀ x ∈ records, x.1 ⊆ U ∧ x.2 ∈ Ioc r s ∧ hu.ownershipInputClusterPower x.1 x.2 = frontier ∧
          ∀ t ∈ Ico r x.2, hu.ownershipInputClusterPower x.1 t < frontier) ∧
        ∀ (M : ℝ) (K : Finset ℤ) (S : Finset ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E),
        (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) → (∀ k ∈ S, k ≤ N) →
        ∀ (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
        (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
        ∀ (core : Set Phase), MeasurableSet core →
        ∀ (cells : Finset ι) (w : ι → ℕ → ℕ → ℕ → PacketTriple → ℂ),
        (∀ i ∈ cells, ∀ k l m, Measurable (w i k l m)) → (∀ i ∈ cells, ∀ k l m z, ‖w i k l m z‖ ≤ 1) →
        ∀ τ : ι → ℝ, (∀ i ∈ cells, minimumCharge ≤ τ i) →
        let run (i : ι) (q : ℝ) := ∫ t in r..q,
          (⟪periodicFloorRemainderSourceTest M S N E hE₀ a ha ha₁ core (w i)
            (velocityFourierCoeff (fun x => u (x, t))), normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re
        (∑ i ∈ cells, τ i) < |∑ i ∈ cells, run i s| →
        ∃ i ∈ cells, ∃ q ∈ Ioo r s, |run i q| = τ i ∧ (∀ j ∈ cells, ∀ t ∈ Ico r q, |run j t| < τ j) ∧
          ∃ P ⊆ U, (∀ z ∈ P, (ownershipInputPacketModes z ∩ retainedRegistryInputModes N E).Nonempty) ∧
            (frontier ≤ hu.ownershipInputClusterPower P r ∨ ∃ t ∈ Ioo r q, (P, t) ∈ records) := by
  obtain ⟨frontier, hfrontier, J, records, hcard, hrec, hinput⟩ :=
    hu.exists_floorRemainder_input_crossing_registry hν hr hrs hs hmin N
  refine ⟨frontier, hfrontier, J, records, hcard, hrec, ?_⟩
  intro M K S E hE₀ hK hS a ha ha₁ haK core hcore cells w hw hw₁ τ hτ run hexcess
  have hbad : ∃ i ∈ cells, τ i < |run i s| := by
    by_contra! h
    exact hexcess.not_ge ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h))
  obtain ⟨i, hi, q, hq, hhit, hfirst⟩ := hu.exists_first_floorRemainderRegistry_crossing hr hrs.le hs M S N E hE₀
    a ha ha₁ core hcore cells w hw hw₁ τ (fun j hj => hmin.trans_le (hτ j hj)) hbad
  exact ⟨i, hi, q, hq, hhit, hfirst,
    hinput M K S E hE₀ hK hS a ha ha₁ haK core hcore (w i) (hw i hi) (hw₁ i hi) ⟨hq.1, hq.2.le⟩ (hτ i hi) hhit.ge⟩

set_option maxHeartbeats 970000 in
/-- A charged remainder pays physical dissipation on its reset interval.
    The detector bound is fixed before the hull, at the retained cutoff. -/
theorem SolvesOn.exists_floorRemainder_charge_payment {T ν : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (N : ℕ) :
    ∃ B > (0 : ℝ), ∀ (M : ℝ) (K : Finset ℤ) (S : Finset ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E),
      (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) → (∀ k ∈ S, k ≤ N) →
      ∀ (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
      (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
      ∀ (core : Set Phase), MeasurableSet core → ∀ (w : ℕ → ℕ → ℕ → PacketTriple → ℂ),
      (∀ k l m, Measurable (w k l m)) → (∀ k l m z, ‖w k l m z‖ ≤ 1) →
      ∀ {r q b : ℝ}, 0 ≤ r → r ≤ q → q < T →
      let G (t : ℝ) := periodicFloorRemainderSourceTest M S N E hE₀ a ha ha₁ core w
        (velocityFourierCoeff (fun x => u (x, t)))
      b ≤ |∫ t in r..q, (⟪G t, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re| →
      ν * b / B ≤ (dissipationMeasure T ν 0 u (Ioc r q)).toReal := by
  obtain ⟨B, hB, htest⟩ := hu.exists_uniform_floorRemainderSourceTest_bound hν.le N
  refine ⟨B, hB, ?_⟩
  intro M K S E hE₀ hK hS a ha ha₁ haK core hcore w hw hw₁ r q b hr hrq hq G hcharge
  let F := normalizedFourierSourceAt hu zero_lt_one 0
  have hc : ContinuousOn (fun t => ⟪G t, F t⟫_ℂ) (Icc r q) :=
    hu.continuousOn_floorRemainderSourcePairing hr hq M S N E hE₀ a ha ha₁ core hcore w hw hw₁
  have hrev (t : ℝ) : ⟪F t, G t⟫_ℂ = (starRingEnd ℂ) (⟪G t, F t⟫_ℂ) := (inner_conj_symm _ _).symm
  have hI : IntegrableOn (fun t => ⟪F t, G t⟫_ℂ) (Ioc r q) := by
    have hc' : ContinuousOn (fun t => ⟪F t, G t⟫_ℂ) (Icc r q) :=
      (Complex.continuous_conj.comp_continuousOn hc).congr (fun t _ => hrev t)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hrq).mp (hc'.intervalIntegrable_of_Icc hrq)
  have hNorm : ∀ᵐ t ∂volume.restrict (Ioc r q), ‖G t‖ ≤ B := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (Ioc r q) from measurableSet_Ioc)] with t ht
    exact htest t ⟨hr.trans ht.1.le, ht.2.trans_lt hq⟩ M K S E hE₀ hK hS a ha ha₁ haK core w hw₁
  have hReal : (∫ t in Ioc r q, ⟪F t, G t⟫_ℂ).re = ∫ t in r..q, (⟪G t, F t⟫_ℂ).re := by
    rw [intervalIntegral.integral_of_le hrq]
    change Complex.reCLM (∫ t in Ioc r q, ⟪F t, G t⟫_ℂ) = _
    rw [← Complex.reCLM.integral_comp_comm hI]
    simp only [hrev, Complex.reCLM_apply, Complex.conj_re]
  have hWork : b ≤ ‖∫ t in Ioc r q, ⟪F t, G t⟫_ℂ‖ :=
    (hcharge.trans_eq (congrArg abs hReal.symm)).trans (Complex.abs_re_le_norm _)
  have hp := root_payment_of_periodic_source_charge (origin := 0) (d := b) hu hν zero_lt_one hr hrq hq 0 hB G
  simp only [normalizedTime, one_pow, one_mul, sub_zero, inv_one, mul_one] at hp
  exact hp hI hNorm hWork

end NavierStokes
