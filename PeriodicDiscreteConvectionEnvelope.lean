import PeriodicDiscreteConvectionRows

open scoped ENNReal

namespace NavierStokes

local notation "PhasePoint" => PacketTorus × WaveVector

private theorem periodicConvectionGridAmplitude_sq_sum_inversePow_le :
    ∃ A ≥ (0 : ℝ), ∀ (k : ℤ), 0 ≤ k → ∀ {R S : ℝ}, 0 < R → R ≤ periodicDyadicScale k → 1 ≤ S →
      ∀ (x : PhasePoint) (P : Finset (PeriodicConvectionGridPacket k)),
      periodicConvectionGridAmplitude k ^ 2 *
        (∑ z ∈ P, 1 / (1 + periodicPacketMixedDistance R S x
          (periodicConvectionGridPacketPoint k z)) ^ (8 : ℕ)) ≤ A * (S / R) ^ 3 := by
  obtain ⟨A, hA, hGrid⟩ := periodicConvectionGridWeight_sum_inversePow_le
  refine ⟨A, hA, ?_⟩
  intro k hk R S hR hRk hS x P
  have hnonneg (z : PeriodicConvectionGridPacket k) :
      0 ≤ 1 / (1 + periodicPacketMixedDistance R S x (periodicConvectionGridPacketPoint k z)) ^ (8 : ℕ) :=
    div_nonneg zero_le_one (pow_nonneg (add_nonneg zero_le_one
      (periodicPacketMixedDistance_nonneg hR.le (zero_le_one.trans hS) _ _)) _)
  have h := hGrid k hk hR hRk hS x P
  rw [periodicConvectionGridWeight, ← ENNReal.ofReal_sum_of_nonneg (fun z _ => hnonneg z),
    ← ENNReal.ofReal_mul (sq_nonneg _)] at h
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hA (pow_nonneg (div_nonneg (zero_le_one.trans hS) hR.le) _))).mp h

/-- The radial factor left after paying the desired power of phase decay. -/
noncomputable def periodicDiscreteConvectionRadial (k : Fin 3 → ℤ) (z : Fin 3 → PhasePoint) : ℝ :=
  1 / (1 + periodicDyadicConvectionPhaseDistance (k 0) (k 1) (k 2) (z 0) (z 1) (z 2)) ^ (16 : ℕ)

private theorem periodicDiscreteConvectionRadial_nonneg (k : Fin 3 → ℤ) (z : Fin 3 → PhasePoint) :
    0 ≤ periodicDiscreteConvectionRadial k z := by
  unfold periodicDiscreteConvectionRadial
  exact div_nonneg zero_le_one (pow_nonneg (add_nonneg zero_le_one
    (periodicDyadicConvectionPhaseDistance_nonneg k z)) _)

private theorem radial_le_product {a b D : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (haD : a ≤ D) (hbD : b ≤ D) :
    1 / (1 + D) ^ (16 : ℕ) ≤ 1 / (1 + a) ^ (8 : ℕ) * (1 / (1 + b) ^ (8 : ℕ)) := by
  have hpow : (1 + a) ^ (8 : ℕ) * (1 + b) ^ (8 : ℕ) ≤ (1 + D) ^ (16 : ℕ) := by
    rw [show (16 : ℕ) = 8 + 8 by decide, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith only [haD]) _)
      (pow_le_pow_left₀ (by positivity) (by linarith only [hbD]) _) (by positivity)
      (pow_nonneg (add_nonneg zero_le_one (ha.trans haD)) _)
  calc
    _ ≤ 1 / ((1 + a) ^ (8 : ℕ) * (1 + b) ^ (8 : ℕ)) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) hpow
    _ = _ := by simp only [one_div, mul_inv_rev, mul_comm]

/-- The lattice double row for the radial envelope, independent of the
    Fourier multipliers in the signed kernel. -/
theorem sum_periodicDiscreteConvectionRadial_pair_le :
    ∃ C ≥ (0 : ℝ), ∀ (k : Fin 3 → ℤ), (∀ r, 0 ≤ k r) →
      ∀ {i j l : Fin 3}, i ≠ j → i ≠ l → j ≠ l → k j ≤ k i → k l ≤ k i →
      ∀ (z : Fin 3 → PhasePoint) (P : Finset (PeriodicConvectionGridPacket (k j)))
        (Q : Finset (PeriodicConvectionGridPacket (k l))),
      periodicConvectionGridAmplitude (k j) ^ 2 * periodicConvectionGridAmplitude (k l) ^ 2 *
        (∑ u ∈ P, ∑ v ∈ Q, periodicDiscreteConvectionRadial k
          (Function.update (Function.update z j (periodicConvectionGridPacketPoint (k j) u))
            l (periodicConvectionGridPacketPoint (k l) v))) ≤ C := by
  obtain ⟨A, hA, hGrid⟩ := periodicConvectionGridAmplitude_sq_sum_inversePow_le
  refine ⟨A ^ 2, sq_nonneg _, ?_⟩
  intro k hk i j l hij hil hjl hj hl z P Q
  let R (r : Fin 3) := periodicDyadicScale (k r)
  let d (r : Fin 3) := periodicConvectionGridAmplitude (k r)
  let π (r : Fin 3) := periodicConvectionGridPacketPoint (k r)
  let Z u v := Function.update (Function.update z j (π j u)) l (π l v)
  let F u := 1 / (1 + periodicPacketMixedDistance (R j) (R j) ((z i).1, 0) (π j u)) ^ (8 : ℕ)
  let G v := 1 / (1 + periodicPacketMixedDistance (R l) (R l) ((z i).1, 0) (π l v)) ^ (8 : ℕ)
  have hR (r : Fin 3) : 0 < R r := periodicDyadicScale_pos _
  have hR₁ (r : Fin 3) : 1 ≤ R r := by
    simpa only [R, periodicDyadicScale, zpow_zero] using periodicDyadicScale_mono (hk r)
  have hF : d j ^ 2 * (∑ u ∈ P, F u) ≤ A := by
    simpa only [d, F, π, div_self (hR j).ne', one_pow, mul_one] using
      hGrid (k j) (hk j) (hR j) (le_refl (R j)) (hR₁ j) ((z i).1, 0) P
  have hG : d l ^ 2 * (∑ v ∈ Q, G v) ≤ A := by
    simpa only [d, G, π, div_self (hR l).ne', one_pow, mul_one] using
      hGrid (k l) (hk l) (hR l) (le_refl (R l)) (hR₁ l) ((z i).1, 0) Q
  have hG₀ : 0 ≤ d l ^ 2 * (∑ v ∈ Q, G v) :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun v _ =>
      div_nonneg zero_le_one (pow_nonneg (add_nonneg zero_le_one
        (periodicPacketMixedDistance_nonneg (hR l).le (hR l).le _ _)) _))
  have hmj : min (periodicDyadicScale (k i)) (periodicDyadicScale (k j)) = R j :=
    min_eq_right (periodicDyadicScale_mono hj)
  have hml : min (periodicDyadicScale (k i)) (periodicDyadicScale (k l)) = R l :=
    min_eq_right (periodicDyadicScale_mono hl)
  have hdom (u : PeriodicConvectionGridPacket (k j)) (v : PeriodicConvectionGridPacket (k l)) :
      periodicDiscreteConvectionRadial k (Z u v) ≤ F u * G v := by
    apply radial_le_product
    · exact periodicPacketMixedDistance_nonneg (hR j).le (hR j).le _ _
    · exact periodicPacketMixedDistance_nonneg (hR l).le (hR l).le _ _
    · simpa only [Z, Function.update_of_ne hij, Function.update_of_ne hil, Function.update_of_ne hjl,
        Function.update_self, hmj] using periodicPacketMixedDistance_le_convectionPhaseDistance k (Z u v) hij
    · simpa only [Z, Function.update_of_ne hij, Function.update_of_ne hil, Function.update_self, hml] using
        periodicPacketMixedDistance_le_convectionPhaseDistance k (Z u v) hil
  change d j ^ 2 * d l ^ 2 * (∑ u ∈ P, ∑ v ∈ Q, periodicDiscreteConvectionRadial k (Z u v)) ≤ _
  calc
    _ ≤ d j ^ 2 * d l ^ 2 * (∑ u ∈ P, ∑ v ∈ Q, F u * G v) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hdom u v)
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = (d j ^ 2 * (∑ u ∈ P, F u)) * (d l ^ 2 * (∑ v ∈ Q, G v)) := by
      rw [← Finset.sum_mul_sum]
      ring
    _ ≤ _ := (mul_le_mul hF hG hG₀ hA).trans_eq (by ring)

/-- The lattice row for the largest shell. A live convolution has a
    second shell within two dyadic indices. -/
theorem sum_periodicDiscreteConvectionRadial_single_le :
    ∃ C ≥ (0 : ℝ), ∀ (k : Fin 3 → ℤ), (∀ r, 0 ≤ k r) →
      ∀ {i p : Fin 3}, p ≠ i → k p ≤ k i → k i ≤ k p + 2 →
      ∀ (z : Fin 3 → PhasePoint) (U : Finset (PeriodicConvectionGridPacket (k i))),
      periodicConvectionGridAmplitude (k i) ^ 2 *
        (∑ u ∈ U, periodicDiscreteConvectionRadial k
          (Function.update z i (periodicConvectionGridPacketPoint (k i) u))) ≤ C := by
  obtain ⟨A, hA, hGrid⟩ := periodicConvectionGridAmplitude_sq_sum_inversePow_le
  refine ⟨64 * A, mul_nonneg (by norm_num) hA, ?_⟩
  intro k hk i p hpi hpi₁ hpi₂ z U
  let R (r : Fin 3) := periodicDyadicScale (k r)
  let π := periodicConvectionGridPacketPoint (k i)
  let Z u := Function.update z i (π u)
  let F u := 1 / (1 + periodicPacketMixedDistance (R p) (R i) ((z p).1, 0) (π u)) ^ (8 : ℕ)
  have hR (r : Fin 3) : 0 < R r := periodicDyadicScale_pos _
  have hRi : 1 ≤ R i := by
    simpa only [R, periodicDyadicScale, zpow_zero] using periodicDyadicScale_mono (hk i)
  have hRp : R p ≤ R i := periodicDyadicScale_mono hpi₁
  have hmin : min (periodicDyadicScale (k p)) (periodicDyadicScale (k i)) = R p := min_eq_left hRp
  have hratio : R i / R p ≤ 4 := by
    apply (div_le_iff₀ (hR p)).mpr
    calc
      _ ≤ periodicDyadicScale (k p + 2) := periodicDyadicScale_mono hpi₂
      _ = _ := by
        dsimp only [R, periodicDyadicScale]
        rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        norm_num [mul_comm]
  have hdom (u : PeriodicConvectionGridPacket (k i)) : periodicDiscreteConvectionRadial k (Z u) ≤ F u := by
    let a := periodicPacketMixedDistance (R p) (R i) ((z p).1, 0) (π u)
    let D := periodicDyadicConvectionPhaseDistance (k 0) (k 1) (k 2) ((Z u) 0) ((Z u) 1) ((Z u) 2)
    have ha : 0 ≤ a := periodicPacketMixedDistance_nonneg (hR p).le (hR i).le _ _
    have haD : a ≤ D := by
      simpa only [Z, Function.update_of_ne hpi, Function.update_self, hmin] using
        periodicPacketMixedDistance_le_convectionPhaseDistance k (Z u) hpi
    change 1 / (1 + D) ^ (16 : ℕ) ≤ 1 / (1 + a) ^ (8 : ℕ)
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (calc
      _ ≤ (1 + D) ^ (8 : ℕ) := pow_le_pow_left₀ (by positivity) (by linarith only [haD]) _
      _ ≤ _ := pow_le_pow_right₀ (by linarith only [ha.trans haD]) (by decide))
  calc
    _ ≤ periodicConvectionGridAmplitude (k i) ^ 2 * (∑ u ∈ U, F u) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => hdom u) (sq_nonneg _)
    _ ≤ A * (R i / R p) ^ 3 := hGrid (k i) (hk i) (hR p) hRp hRi ((z p).1, 0) U
    _ ≤ A * (4 : ℝ) ^ 3 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg (hR i).le (hR p).le) hratio _) hA
    _ = _ := by ring

end NavierStokes
