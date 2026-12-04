import PeriodicDiscreteConvectionKernel
import PeriodicConvectionSchur
import PeriodicPacketGridSchur

open scoped ENNReal

namespace NavierStokes

abbrev PeriodicConvectionGridPacket (k : ℤ) :=
  PeriodicPacketGrid (periodicDyadicGridSize k) × WaveVector

noncomputable def periodicConvectionGridPacketPoint (k : ℤ) (z : PeriodicConvectionGridPacket k) :
    PacketTorus × WaveVector :=
  periodicConvectionGridPhase ⟨k, z⟩

noncomputable def periodicConvectionGridWeight (k : ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (periodicConvectionGridAmplitude k ^ 2)

/-- The weighted norm of the signed kernel at actual sampled labels. -/
noncomputable def periodicDiscreteConvectionWeightedNorm (m : ℕ) (k : Fin 3 → ℤ)
    (e : Fin 3 → ComplexVelocity) (z : ∀ i, PeriodicConvectionGridPacket (k i)) : ℝ≥0∞ :=
  let p (i : Fin 3) := periodicConvectionGridPacketPoint (k i) (z i)
  ENNReal.ofReal ((1 + periodicDyadicConvectionPhaseDistance (k 0) (k 1) (k 2) (p 0) (p 1) (p 2)) ^ m) *
    ‖periodicDiscreteConvectionKernel ⟨k 0, z 0⟩ ⟨k 1, z 1⟩ ⟨k 2, z 2⟩ (e 0) (e 1) (e 2)‖ₑ

theorem periodicDiscreteConvectionWeightedNorm_eq (m : ℕ) (k : Fin 3 → ℤ)
    (e : Fin 3 → ComplexVelocity) (z : ∀ i, PeriodicConvectionGridPacket (k i)) :
    periodicDiscreteConvectionWeightedNorm m k e z =
      ENNReal.ofReal (periodicConvectionGridAmplitude (k 0) * periodicConvectionGridAmplitude (k 1) *
        periodicConvectionGridAmplitude (k 2)) *
      periodicDyadicConvectionWeightedNorm m k e (fun i => periodicConvectionGridPacketPoint (k i) (z i)) := by
  let d := periodicConvectionGridAmplitude (k 0) * periodicConvectionGridAmplitude (k 1) *
    periodicConvectionGridAmplitude (k 2)
  have hd : 0 ≤ d := mul_nonneg
    (mul_nonneg (periodicConvectionGridAmplitude_nonneg _) (periodicConvectionGridAmplitude_nonneg _))
    (periodicConvectionGridAmplitude_nonneg _)
  unfold periodicDiscreteConvectionWeightedNorm periodicDyadicConvectionWeightedNorm
  rw [← ofReal_norm, norm_periodicDiscreteConvectionKernel_eq_gridNormalization]
  change _ * ENNReal.ofReal (d * _) = ENNReal.ofReal d * _
  rw [ENNReal.ofReal_mul hd, ofReal_norm]
  simp only [periodicConvectionGridPacketPoint]
  ring

private theorem periodicConvectionGrid_mesh_le (k : ℤ) (hk : 0 ≤ k) {R : ℝ}
    (hR : R ≤ periodicDyadicScale k) : R / (periodicDyadicGridSize k : ℝ) ≤ Real.pi / 4 := by
  have hk₁ : 1 ≤ periodicDyadicScale k := by
    simpa only [periodicDyadicScale, zpow_zero] using periodicDyadicScale_mono hk
  have hN : 0 < (periodicDyadicGridSize k : ℝ) := by
    exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne (periodicDyadicGridSize k)))
  have hrow := (periodicDyadicGridSize_bounds k hk₁).1
  apply (div_le_iff₀ hN).2
  refine hR.trans ?_
  have hmul := mul_le_mul_of_nonneg_left hrow (by positivity : 0 ≤ Real.pi / 4)
  convert hmul using 1
  field_simp [Real.pi_ne_zero] <;> norm_num

/-- The two-frequency weighted row on a sampled shell, with the squared
    ownership-atom normalization as the spatial counting weight. -/
theorem periodicConvectionGridWeight_sum_inversePow_le :
    ∃ A ≥ (0 : ℝ), ∀ (k : ℤ) (_ : 0 ≤ k) {R S : ℝ},
      0 < R → R ≤ periodicDyadicScale k → 1 ≤ S →
      ∀ (x : PacketTorus × WaveVector) (P : Finset (PeriodicConvectionGridPacket k)),
      periodicConvectionGridWeight k *
        (∑ z ∈ P, ENNReal.ofReal (1 / (1 + periodicPacketMixedDistance R S x
          (periodicConvectionGridPacketPoint k z)) ^ (8 : ℕ))) ≤
        ENNReal.ofReal (A * (S / R) ^ 3) := by
  obtain ⟨A, hA, hrow⟩ := periodicPacketGrid_mixedInversePow_row_tail_le
  refine ⟨(1 + Real.pi / 4) ^ 8 * A, by positivity, ?_⟩
  intro k hk R S hR hRk hS x P
  have hs (z : PeriodicConvectionGridPacket k) :
      0 ≤ 1 / (1 + periodicPacketMixedDistance R S x (periodicConvectionGridPacketPoint k z)) ^ (8 : ℕ) :=
    div_nonneg zero_le_one (pow_nonneg (add_nonneg zero_le_one
      (periodicPacketMixedDistance_nonneg hR.le (zero_le_one.trans hS) _ _)) _)
  have h := (hrow hR hS (by positivity : 0 ≤ Real.pi / 4)
    (periodicConvectionGrid_mesh_le k hk hRk) x).1 P
  unfold periodicConvectionGridWeight
  rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => hs z), ← ENNReal.ofReal_mul (sq_nonneg _),
    periodicConvectionGridAmplitude_sq, ← inv_pow]
  apply ENNReal.ofReal_le_ofReal
  have hsym (z : PeriodicConvectionGridPacket k) :
      periodicPacketMixedDistance R S x (periodicConvectionGridPacketPoint k z) =
        periodicPacketGridMixedDistance R S x z := by
    unfold periodicPacketGridMixedDistance periodicConvectionGridPacketPoint periodicConvectionGridPhase
    unfold periodicPacketMixedDistance
    rw [norm_sub_rev x.1 (periodicPacketGridPoint z.1),
      show x.2 - z.2 = -(z.2 - x.2) by abel, frequencyMagnitude_neg]
  simp_rw [hsym]
  exact h.trans_eq (by ring)

set_option maxHeartbeats 3600000 in
/-- Fixing a largest leg gives a uniformly bounded double row over
    independent finite subsets of the other two ownership grids. -/
theorem sum_periodicConvectionGridWeightedNorm_pair_le (m : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ (k : Fin 3 → ℤ), (∀ i, 0 ≤ k i) →
      ∀ (e : Fin 3 → ComplexVelocity) {i j l : Fin 3},
      i ≠ j → i ≠ l → j ≠ l → k j ≤ k i → k l ≤ k i →
      ∀ (z : Fin 3 → PacketTorus × WaveVector)
        (P : Finset (PeriodicConvectionGridPacket (k j))) (Q : Finset (PeriodicConvectionGridPacket (k l))),
      periodicConvectionGridWeight (k j) * (∑ u ∈ P,
        periodicConvectionGridWeight (k l) * (∑ v ∈ Q, periodicDyadicConvectionWeightedNorm m k e
          (Function.update (Function.update z j (periodicConvectionGridPacketPoint (k j) u))
            l (periodicConvectionGridPacketPoint (k l) v)))) ≤
      ENNReal.ofReal (B * periodicDyadicConvectionSliceWeight k e) := by
  obtain ⟨A, hA, hGrid⟩ := periodicConvectionGridWeight_sum_inversePow_le
  obtain ⟨C, hC, hKernel⟩ := periodicDyadicConvectionWeightedNorm_le m
  refine ⟨C * A ^ 2, by positivity, ?_⟩
  intro k hk e i j l hij hil hjl hj hl z P Q
  let R (p : Fin 3) := periodicDyadicScale (k p)
  let W := periodicDyadicConvectionSliceWeight k e
  have hCW : 0 ≤ C * W := mul_nonneg hC (periodicDyadicConvectionSliceWeight_nonneg k e)
  have hR (p : Fin 3) : 0 < R p := periodicDyadicScale_pos _
  have hR₁ (p : Fin 3) : 1 ≤ R p := by
    simpa only [R, periodicDyadicScale, zpow_zero] using periodicDyadicScale_mono (hk p)
  have hmj : min (periodicDyadicScale (k i)) (periodicDyadicScale (k j)) = R j :=
    min_eq_right (periodicDyadicScale_mono hj)
  have hml : min (periodicDyadicScale (k i)) (periodicDyadicScale (k l)) = R l :=
    min_eq_right (periodicDyadicScale_mono hl)
  let U := periodicConvectionGridPacketPoint (k j)
  let V := periodicConvectionGridPacketPoint (k l)
  let Z u v := Function.update (Function.update z j (U u)) l (V v)
  let D (w : Fin 3 → PacketTorus × WaveVector) :=
    periodicDyadicConvectionPhaseDistance (k 0) (k 1) (k 2) (w 0) (w 1) (w 2)
  let F u := ENNReal.ofReal (1 / (1 + periodicPacketMixedDistance (R j) (R j) ((z i).1, 0) (U u)) ^ (8 : ℕ))
  let G v := ENNReal.ofReal (1 / (1 + periodicPacketMixedDistance (R l) (R l) ((z i).1, 0) (V v)) ^ (8 : ℕ))
  let wj := periodicConvectionGridWeight (k j)
  let wl := periodicConvectionGridWeight (k l)
  have hF : wj * (∑ u ∈ P, F u) ≤ ENNReal.ofReal A := by
    simpa only [wj, F, U, div_self (hR j).ne', one_pow, mul_one] using
      hGrid (k j) (hk j) (hR j) (le_refl (R j)) (hR₁ j) ((z i).1, 0) P
  have hG : wl * (∑ v ∈ Q, G v) ≤ ENNReal.ofReal A := by
    simpa only [wl, G, V, div_self (hR l).ne', one_pow, mul_one] using
      hGrid (k l) (hk l) (hR l) (le_refl (R l)) (hR₁ l) ((z i).1, 0) Q
  have hdom (u : PeriodicConvectionGridPacket (k j)) (v : PeriodicConvectionGridPacket (k l)) :
      periodicDyadicConvectionWeightedNorm m k e (Z u v) ≤ ENNReal.ofReal (C * W) * F u * G v := by
    let a := periodicPacketMixedDistance (R j) (R j) ((z i).1, 0) (U u)
    let b := periodicPacketMixedDistance (R l) (R l) ((z i).1, 0) (V v)
    have haD : a ≤ D (Z u v) := by
      simpa only [Z, Function.update_of_ne hij, Function.update_of_ne hil, Function.update_of_ne hjl,
        Function.update_self, hmj] using periodicPacketMixedDistance_le_convectionPhaseDistance k (Z u v) hij
    have hbD : b ≤ D (Z u v) := by
      simpa only [Z, Function.update_of_ne hij, Function.update_of_ne hil, Function.update_self, hml] using
        periodicPacketMixedDistance_le_convectionPhaseDistance k (Z u v) hil
    exact (hKernel k hk e (Z u v)).trans (radial_inverse_pow_le_mul hCW
      (periodicPacketMixedDistance_nonneg (hR j).le (hR j).le _ _)
      (periodicPacketMixedDistance_nonneg (hR l).le (hR l).le _ _) haD hbD)
  change wj * (∑ u ∈ P, wl * (∑ v ∈ Q, periodicDyadicConvectionWeightedNorm m k e (Z u v))) ≤ _
  calc
    _ ≤ wj * (∑ u ∈ P, wl * (∑ v ∈ Q, ENNReal.ofReal (C * W) * F u * G v)) :=
      mul_le_mul' le_rfl (Finset.sum_le_sum fun u _ =>
        mul_le_mul' le_rfl (Finset.sum_le_sum fun v _ => hdom u v))
    _ = wj * (∑ u ∈ P, F u * (ENNReal.ofReal (C * W) * (wl * (∑ v ∈ Q, G v)))) := by
      congr 1
      exact Finset.sum_congr rfl fun u _ => by rw [← Finset.mul_sum]; ring
    _ = (ENNReal.ofReal (C * W) * (wj * (∑ u ∈ P, F u))) * (wl * (∑ v ∈ Q, G v)) := by
      rw [← Finset.sum_mul]
      ring
    _ ≤ (ENNReal.ofReal (C * W) * ENNReal.ofReal A) * ENNReal.ofReal A :=
      mul_le_mul' (mul_le_mul' le_rfl hF) hG
    _ = _ := by
      rw [← ENNReal.ofReal_mul hCW, ← ENNReal.ofReal_mul (mul_nonneg hCW hA)]
      congr 1
      ring

set_option maxHeartbeats 3300000 in
/-- The row over the largest sampled leg is bounded uniformly as well.
    If the two remaining bands are too small, the row vanishes. -/
theorem sum_periodicConvectionGridWeightedNorm_single_le (m : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ (k : Fin 3 → ℤ), (∀ i, 0 ≤ k i) →
      ∀ (e : Fin 3 → ComplexVelocity) {i j l : Fin 3},
      i ≠ j → i ≠ l → j ≠ l → k j ≤ k i → k l ≤ k i →
      ∀ (z : Fin 3 → PacketTorus × WaveVector) (P : Finset (PeriodicConvectionGridPacket (k i))),
      periodicConvectionGridWeight (k i) * (∑ u ∈ P, periodicDyadicConvectionWeightedNorm m k e
        (Function.update z i (periodicConvectionGridPacketPoint (k i) u))) ≤
      ENNReal.ofReal (B * periodicDyadicConvectionSliceWeight k e) := by
  obtain ⟨A, hA, hGrid⟩ := periodicConvectionGridWeight_sum_inversePow_le
  obtain ⟨C, hC, hKernel⟩ := periodicDyadicConvectionWeightedNorm_le m
  refine ⟨C * (64 * A), by positivity, ?_⟩
  intro k hk e i j l hij hil hjl hj hl z P
  by_cases hgap : max (k j) (k l) + 3 ≤ k i
  · simp only [periodicDyadicConvectionWeightedNorm_eq_zero_of_index_gap m k e _ hij hil hjl hgap,
      Finset.sum_const_zero, mul_zero, zero_le]
  obtain ⟨p, hpi, hpi₁, hpi₂⟩ : ∃ p, p ≠ i ∧ k p ≤ k i ∧ k i ≤ k p + 2 := by
    rcases le_total (k j) (k l) with h | h
    · rw [max_eq_right h] at hgap
      exact ⟨l, hil.symm, hl, by omega⟩
    · rw [max_eq_left h] at hgap
      exact ⟨j, hij.symm, hj, by omega⟩
  let R (a : Fin 3) := periodicDyadicScale (k a)
  let W := periodicDyadicConvectionSliceWeight k e
  have hCW : 0 ≤ C * W := mul_nonneg hC (periodicDyadicConvectionSliceWeight_nonneg k e)
  have hR (a : Fin 3) : 0 < R a := periodicDyadicScale_pos _
  have hR₁ (a : Fin 3) : 1 ≤ R a := by
    simpa only [R, periodicDyadicScale, zpow_zero] using periodicDyadicScale_mono (hk a)
  have hRp : R p ≤ R i := periodicDyadicScale_mono hpi₁
  have hminp : min (periodicDyadicScale (k p)) (periodicDyadicScale (k i)) = R p := min_eq_left hRp
  have hratio : R i / R p ≤ 4 := by
    apply (div_le_iff₀ (hR p)).mpr
    calc
      _ ≤ periodicDyadicScale (k p + 2) := periodicDyadicScale_mono hpi₂
      _ = _ := by
        dsimp only [R, periodicDyadicScale]
        rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        norm_num [mul_comm]
  let U := periodicConvectionGridPacketPoint (k i)
  let Z u := Function.update z i (U u)
  let F u := ENNReal.ofReal (1 / (1 + periodicPacketMixedDistance (R p) (R i) ((z p).1, 0) (U u)) ^ (8 : ℕ))
  let wi := periodicConvectionGridWeight (k i)
  have hF : wi * (∑ u ∈ P, F u) ≤ ENNReal.ofReal (64 * A) := by
    refine (hGrid (k i) (hk i) (hR p) hRp (hR₁ i) ((z p).1, 0) P).trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ A * (4 : ℝ) ^ 3 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (div_nonneg (hR i).le (hR p).le) hratio _) hA
      _ = _ := by ring
  have hdom (u : PeriodicConvectionGridPacket (k i)) :
      periodicDyadicConvectionWeightedNorm m k e (Z u) ≤ ENNReal.ofReal (C * W) * F u := by
    let a := periodicPacketMixedDistance (R p) (R i) ((z p).1, 0) (U u)
    let D := periodicDyadicConvectionPhaseDistance (k 0) (k 1) (k 2) ((Z u) 0) ((Z u) 1) ((Z u) 2)
    have ha : 0 ≤ a := periodicPacketMixedDistance_nonneg (hR p).le (hR i).le _ _
    have haD : a ≤ D := by
      simpa only [Z, Function.update_of_ne hpi, Function.update_self, hminp] using
        periodicPacketMixedDistance_le_convectionPhaseDistance k (Z u) hpi
    rw [show F u = ENNReal.ofReal (1 / (1 + a) ^ 8) from rfl, ← ENNReal.ofReal_mul hCW, mul_one_div]
    refine (hKernel k hk e (Z u)).trans (ENNReal.ofReal_le_ofReal ?_)
    exact div_le_div_of_nonneg_left hCW (by positivity) (calc
      _ ≤ (1 + D) ^ 8 := pow_le_pow_left₀ (by positivity) (by linarith only [haD]) _
      _ ≤ _ := pow_le_pow_right₀ (by linarith only [ha.trans haD]) (by decide))
  change wi * (∑ u ∈ P, periodicDyadicConvectionWeightedNorm m k e (Z u)) ≤ _
  calc
    _ ≤ wi * (∑ u ∈ P, ENNReal.ofReal (C * W) * F u) :=
      mul_le_mul' le_rfl (Finset.sum_le_sum fun u _ => hdom u)
    _ = ENNReal.ofReal (C * W) * (wi * ∑ u ∈ P, F u) := by rw [← Finset.mul_sum]; ring
    _ ≤ ENNReal.ofReal (C * W) * ENNReal.ofReal (64 * A) := mul_le_mul' le_rfl hF
    _ = _ := by rw [← ENNReal.ofReal_mul hCW]; congr 1; ring

private theorem periodicDyadicConvectionWeightedNorm_ne_top (m : ℕ) (k : Fin 3 → ℤ)
    (e : Fin 3 → ComplexVelocity) (z : Fin 3 → PacketTorus × WaveVector) :
    periodicDyadicConvectionWeightedNorm m k e z ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top enorm_ne_top

private theorem sum_periodicDyadicConvectionWeightedNorm_ne_top {ι : Type*}
    (m : ℕ) (k : Fin 3 → ℤ) (e : Fin 3 → ComplexVelocity)
    (S : Finset ι) (z : ι → Fin 3 → PacketTorus × WaveVector) :
    (∑ v ∈ S, periodicDyadicConvectionWeightedNorm m k e (z v)) ≠ ⊤ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert v S hS ih =>
    rw [Finset.sum_insert hS]
    exact ENNReal.add_ne_top.mpr ⟨periodicDyadicConvectionWeightedNorm_ne_top m k e (z v), ih⟩

/-- The real two-variable row bound supplies the squared grid weights
    used in the normalized trilinear Schur estimate. -/
theorem sum_periodicConvectionGridWeightedNorm_pair_toReal_le (m : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ (k : Fin 3 → ℤ), (∀ i, 0 ≤ k i) →
      ∀ (e : Fin 3 → ComplexVelocity) {i j l : Fin 3},
      i ≠ j → i ≠ l → j ≠ l → k j ≤ k i → k l ≤ k i →
      ∀ (z : Fin 3 → PacketTorus × WaveVector)
        (P : Finset (PeriodicConvectionGridPacket (k j))) (Q : Finset (PeriodicConvectionGridPacket (k l))),
      periodicConvectionGridAmplitude (k j) ^ 2 * periodicConvectionGridAmplitude (k l) ^ 2 *
        (∑ u ∈ P, ∑ v ∈ Q, (periodicDyadicConvectionWeightedNorm m k e
          (Function.update (Function.update z j (periodicConvectionGridPacketPoint (k j) u))
            l (periodicConvectionGridPacketPoint (k l) v))).toReal) ≤
      B * periodicDyadicConvectionSliceWeight k e := by
  obtain ⟨B, hB, hrow⟩ := sum_periodicConvectionGridWeightedNorm_pair_le m
  refine ⟨B, hB, ?_⟩
  intro k hk e i j l hij hil hjl hj hl z P Q
  let Z (u : PeriodicConvectionGridPacket (k j)) (v : PeriodicConvectionGridPacket (k l)) :=
    Function.update (Function.update z j (periodicConvectionGridPacketPoint (k j) u))
      l (periodicConvectionGridPacketPoint (k l) v)
  have hfin (u : PeriodicConvectionGridPacket (k j)) :
      (periodicConvectionGridWeight (k l) * (∑ v ∈ Q, periodicDyadicConvectionWeightedNorm m k e (Z u v))) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (sum_periodicDyadicConvectionWeightedNorm_ne_top m k e Q (Z u))
  have hrow' := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hrow k hk e hij hil hjl hj hl z P Q)
  change (periodicConvectionGridWeight (k j) * (∑ u ∈ P,
    periodicConvectionGridWeight (k l) * (∑ v ∈ Q, periodicDyadicConvectionWeightedNorm m k e (Z u v)))).toReal ≤ _ at hrow'
  rw [ENNReal.toReal_mul, ENNReal.toReal_sum (fun u _ => hfin u)] at hrow'
  have hinner (u : PeriodicConvectionGridPacket (k j)) :
      (∑ v ∈ Q, periodicDyadicConvectionWeightedNorm m k e (Z u v)).toReal =
        ∑ v ∈ Q, (periodicDyadicConvectionWeightedNorm m k e (Z u v)).toReal :=
    ENNReal.toReal_sum fun v _ => periodicDyadicConvectionWeightedNorm_ne_top m k e (Z u v)
  simp only [ENNReal.toReal_mul, hinner, periodicConvectionGridWeight, ENNReal.toReal_ofReal (sq_nonneg _),
    ENNReal.toReal_ofReal (mul_nonneg hB (periodicDyadicConvectionSliceWeight_nonneg k e))] at hrow'
  rw [← Finset.mul_sum, ← mul_assoc] at hrow'
  exact hrow'

/-- The real one-variable row bound on the largest sampled grid. -/
theorem sum_periodicConvectionGridWeightedNorm_single_toReal_le (m : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ (k : Fin 3 → ℤ), (∀ i, 0 ≤ k i) →
      ∀ (e : Fin 3 → ComplexVelocity) {i j l : Fin 3},
      i ≠ j → i ≠ l → j ≠ l → k j ≤ k i → k l ≤ k i →
      ∀ (z : Fin 3 → PacketTorus × WaveVector) (P : Finset (PeriodicConvectionGridPacket (k i))),
      periodicConvectionGridAmplitude (k i) ^ 2 *
        (∑ u ∈ P, (periodicDyadicConvectionWeightedNorm m k e
          (Function.update z i (periodicConvectionGridPacketPoint (k i) u))).toReal) ≤
      B * periodicDyadicConvectionSliceWeight k e := by
  obtain ⟨B, hB, hrow⟩ := sum_periodicConvectionGridWeightedNorm_single_le m
  refine ⟨B, hB, ?_⟩
  intro k hk e i j l hij hil hjl hj hl z P
  have hfin (u : PeriodicConvectionGridPacket (k i)) :
      periodicDyadicConvectionWeightedNorm m k e
        (Function.update z i (periodicConvectionGridPacketPoint (k i) u)) ≠ ⊤ :=
    periodicDyadicConvectionWeightedNorm_ne_top m k e _
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hrow k hk e hij hil hjl hj hl z P)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_sum (fun u _ => hfin u),
    periodicConvectionGridWeight, ENNReal.toReal_ofReal (sq_nonneg _),
    ENNReal.toReal_ofReal (mul_nonneg hB (periodicDyadicConvectionSliceWeight_nonneg k e))] using h

end NavierStokes
