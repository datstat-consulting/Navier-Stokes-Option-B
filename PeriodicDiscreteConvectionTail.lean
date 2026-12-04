import PeriodicDiscreteConvectionRows
import PeriodicDiscreteConvectionSchur

open scoped ENNReal

namespace NavierStokes

private theorem periodicGridPhase_update (k : Fin 3 → ℤ)
    (z : ∀ i, PeriodicConvectionGridPacket (k i)) (j : Fin 3) (w : PeriodicConvectionGridPacket (k j)) :
    (fun i => periodicConvectionGridPacketPoint (k i) (Function.update z j w i)) =
      Function.update (fun i => periodicConvectionGridPacketPoint (k i) (z i))
        j (periodicConvectionGridPacketPoint (k j) w) := by
  funext i
  by_cases h : i = j
  · subst i
    simp only [Function.update_self]
  · simp only [Function.update_of_ne h]

private theorem periodicGridPhase_update_move (z : Fin 3 → PacketTorus × WaveVector)
    {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (a b c : PacketTorus × WaveVector) :
    Function.update (Function.update (Function.update z i c) j a) l b =
      Function.update (Function.update (Function.update z j a) l b) i c := by
  funext p
  by_cases hi : p = i
  · subst p
    simp only [Function.update_of_ne hij, Function.update_of_ne hil, Function.update_self]
  by_cases hj : p = j
  · subst p
    simp only [Function.update_of_ne hi, Function.update_of_ne hjl, Function.update_self]
  by_cases hl : p = l
  · subst p
    simp only [Function.update_of_ne hi, Function.update_self]
  simp only [Function.update_of_ne hi, Function.update_of_ne hj, Function.update_of_ne hl]

set_option maxHeartbeats 5100000 in
/-- The weighted three-leg bound on the actual finite ownership grid.
    The largest shell can be any leg of the interaction. -/
theorem sum_periodicDiscreteConvectionWeightedNorm_le (m : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ (k : Fin 3 → ℤ), (∀ i, 0 ≤ k i) →
      ∀ (e : Fin 3 → ComplexVelocity) {i j l : Fin 3},
      i ≠ j → i ≠ l → j ≠ l → k j ≤ k i → k l ≤ k i →
      ∀ (z : ∀ a, PeriodicConvectionGridPacket (k a))
        (P : Finset (PeriodicConvectionGridPacket (k j)))
        (Q : Finset (PeriodicConvectionGridPacket (k l)))
        (U : Finset (PeriodicConvectionGridPacket (k i)))
        (f : PeriodicConvectionGridPacket (k j) → ℝ) (g : PeriodicConvectionGridPacket (k l) → ℝ)
        (h : PeriodicConvectionGridPacket (k i) → ℝ),
      (∀ u ∈ P, 0 ≤ f u) → (∀ v ∈ Q, 0 ≤ g v) →
      let Z u v w := Function.update (Function.update (Function.update z i w) j u) l v
      (∑ u ∈ P, ∑ v ∈ Q, ∑ w ∈ U,
        (periodicDiscreteConvectionWeightedNorm m k e (Z u v w)).toReal * (f u * g v * h w)) ≤
        B * periodicDyadicConvectionSliceWeight k e *
          (Real.sqrt (∑ u ∈ P, f u ^ 2) * Real.sqrt (∑ v ∈ Q, g v ^ 2) *
            Real.sqrt (∑ w ∈ U, h w ^ 2)) := by
  obtain ⟨A, hA, hSingle⟩ := sum_periodicConvectionGridWeightedNorm_single_toReal_le m
  obtain ⟨B, hB, hPair⟩ := sum_periodicConvectionGridWeightedNorm_pair_toReal_le m
  let C := max A B
  have hC : 0 ≤ C := hA.trans (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro k hk e i j l hij hil hjl hj hl z P Q U f g h hf hg Z
  let d (a : Fin 3) := periodicConvectionGridAmplitude (k a)
  let π (a : Fin 3) := periodicConvectionGridPacketPoint (k a)
  let z₀ (a : Fin 3) := π a (z a)
  let Z₀ u v w := Function.update (Function.update (Function.update z₀ i (π i w)) j (π j u)) l (π l v)
  let W := periodicDyadicConvectionSliceWeight k e
  have hW : 0 ≤ W := periodicDyadicConvectionSliceWeight_nonneg k e
  let K u v w := (periodicDyadicConvectionWeightedNorm m k e (Z₀ u v w)).toReal
  have hrow (u : PeriodicConvectionGridPacket (k j)) (_ : u ∈ P)
      (v : PeriodicConvectionGridPacket (k l)) (_ : v ∈ Q) :
      d i ^ 2 * (∑ w ∈ U, K u v w) ≤ C * W := by
    have h := hSingle k hk e hij hil hjl hj hl
      (Function.update (Function.update z₀ j (π j u)) l (π l v)) U
    have hZ (w : PeriodicConvectionGridPacket (k i)) :
        Z₀ u v w = Function.update (Function.update (Function.update z₀ j (π j u)) l (π l v)) i (π i w) :=
      periodicGridPhase_update_move z₀ hij hil hjl (π j u) (π l v) (π i w)
    simpa only [d, W, K, hZ] using h.trans (mul_le_mul_of_nonneg_right (le_max_left A B) hW)
  have hcol (w : PeriodicConvectionGridPacket (k i)) (_ : w ∈ U) :
      d j ^ 2 * d l ^ 2 * (∑ u ∈ P, ∑ v ∈ Q, K u v w) ≤ C * W := by
    exact (hPair k hk e hij hil hjl hj hl (Function.update z₀ i (π i w)) P Q).trans
      (mul_le_mul_of_nonneg_right (le_max_right A B) hW)
  have hraw := sum_mul_le_finite_trilinear_schur_grid_normalized P Q U K f g h
    (periodicConvectionGridAmplitude_pos (k j)) (periodicConvectionGridAmplitude_pos (k l))
    (periodicConvectionGridAmplitude_pos (k i)) (mul_nonneg hC hW) (mul_nonneg hC hW)
    (fun _ _ _ _ _ _ => ENNReal.toReal_nonneg) hf hg hrow hcol
  have hprod : d 0 * d 1 * d 2 = d j * d l * d i := by
    have h₀ : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
    have h₁ : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
    have h₂ : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
    fin_cases i <;> fin_cases j <;> fin_cases l <;>
      first
      | exact (hij rfl).elim
      | exact (hil rfl).elim
      | exact (hjl rfl).elim
      | simp only [h₀, h₁, h₂] <;> ring
  have hpoint (u : PeriodicConvectionGridPacket (k j)) (v : PeriodicConvectionGridPacket (k l))
      (w : PeriodicConvectionGridPacket (k i)) :
      (periodicDiscreteConvectionWeightedNorm m k e (Z u v w)).toReal = d j * d l * d i * K u v w := by
    rw [periodicDiscreteConvectionWeightedNorm_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by
      exact mul_nonneg (mul_nonneg (periodicConvectionGridAmplitude_nonneg _)
        (periodicConvectionGridAmplitude_nonneg _)) (periodicConvectionGridAmplitude_nonneg _))]
    change (d 0 * d 1 * d 2) * (periodicDyadicConvectionWeightedNorm m k e
      (fun a => π a (Z u v w a))).toReal = _
    rw [hprod]
    simp only [Z, π, periodicGridPhase_update, Z₀, z₀, K]
  simp_rw [hpoint]
  change _ ≤ C * W * _
  rw [← sq, Real.sq_sqrt (mul_nonneg hC hW)] at hraw
  exact hraw

set_option maxHeartbeats 3600000 in
/-- The far part of the signed sampled work loses an arbitrary polynomial
    in the collar width, with a bound independent of all finite label sets. -/
theorem norm_sum_periodicDiscreteConvectionKernel_far_le (m : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ (k : Fin 3 → ℤ), (∀ i, 0 ≤ k i) →
      ∀ (e : Fin 3 → ComplexVelocity) {i j l : Fin 3},
      i ≠ j → i ≠ l → j ≠ l → k j ≤ k i → k l ≤ k i →
      ∀ (z : ∀ a, PeriodicConvectionGridPacket (k a))
        (P : Finset (PeriodicConvectionGridPacket (k j)))
        (Q : Finset (PeriodicConvectionGridPacket (k l)))
        (U : Finset (PeriodicConvectionGridPacket (k i)))
        (f : PeriodicConvectionGridPacket (k j) → ℂ) (g : PeriodicConvectionGridPacket (k l) → ℂ)
        (h : PeriodicConvectionGridPacket (k i) → ℂ)
        {L : ℝ}, 0 ≤ L →
      ∀ w : PeriodicConvectionGridPacket (k j) → PeriodicConvectionGridPacket (k l) →
        PeriodicConvectionGridPacket (k i) → ℂ,
      (∀ u v s, ‖w u v s‖ ≤ 1) →
      let Z u v s := Function.update (Function.update (Function.update z i s) j u) l v
      let phase u v s (a : Fin 3) := periodicConvectionGridPacketPoint (k a) (Z u v s a)
      (∀ u v s, periodicDyadicConvectionPhaseDistance (k 0) (k 1) (k 2)
        (phase u v s 0) (phase u v s 1) (phase u v s 2) < L → w u v s = 0) →
      ‖∑ u ∈ P, ∑ v ∈ Q, ∑ s ∈ U, w u v s *
        periodicDiscreteConvectionKernel ⟨k 0, Z u v s 0⟩ ⟨k 1, Z u v s 1⟩ ⟨k 2, Z u v s 2⟩
          (e 0) (e 1) (e 2) * (f u * g v * h s)‖ ≤
        (B * periodicDyadicConvectionSliceWeight k e *
          (Real.sqrt (∑ u ∈ P, ‖f u‖ ^ 2) * Real.sqrt (∑ v ∈ Q, ‖g v‖ ^ 2) *
            Real.sqrt (∑ s ∈ U, ‖h s‖ ^ 2))) / (1 + L) ^ m := by
  obtain ⟨B, hB, hSchur⟩ := sum_periodicDiscreteConvectionWeightedNorm_le m
  refine ⟨B, hB, ?_⟩
  intro k hk e i j l hij hil hjl hj hl z P Q U f g h L hL w hw Z phase hfar
  let K u v s := periodicDiscreteConvectionKernel ⟨k 0, Z u v s 0⟩ ⟨k 1, Z u v s 1⟩ ⟨k 2, Z u v s 2⟩
    (e 0) (e 1) (e 2)
  let D u v s := periodicDyadicConvectionPhaseDistance (k 0) (k 1) (k 2)
    (phase u v s 0) (phase u v s 1) (phase u v s 2)
  let G u v s := (periodicDiscreteConvectionWeightedNorm m k e (Z u v s)).toReal *
    (‖f u‖ * ‖g v‖ * ‖h s‖)
  have hden : 0 < (1 + L) ^ m := by positivity
  have hterm (u : PeriodicConvectionGridPacket (k j)) (v : PeriodicConvectionGridPacket (k l))
      (s : PeriodicConvectionGridPacket (k i)) :
      ‖w u v s * K u v s * (f u * g v * h s)‖ ≤ G u v s / (1 + L) ^ m := by
    by_cases hn : D u v s < L
    · rw [hfar u v s hn, zero_mul, zero_mul, norm_zero]
      dsimp only [G]
      positivity
    apply (le_div_iff₀ hden).mpr
    have hD : 0 ≤ D u v s := periodicDyadicConvectionPhaseDistance_nonneg k (phase u v s)
    have hweight : (periodicDiscreteConvectionWeightedNorm m k e (Z u v s)).toReal =
        (1 + D u v s) ^ m * ‖K u v s‖ := by
      unfold periodicDiscreteConvectionWeightedNorm
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (by positivity) _), ← ofReal_norm,
        ENNReal.toReal_ofReal (norm_nonneg _)]
    simp only [G, hweight, norm_mul]
    have hnorm : ‖w u v s‖ * ‖K u v s‖ ≤ ‖K u v s‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (hw u v s)
    calc
      _ ≤ ‖K u v s‖ * (‖f u‖ * ‖g v‖ * ‖h s‖) * (1 + L) ^ m := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnorm (by positivity)) hden.le
      _ ≤ ‖K u v s‖ * (‖f u‖ * ‖g v‖ * ‖h s‖) * (1 + D u v s) ^ m := by
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by linarith only [le_of_not_gt hn]) _) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑ u ∈ P, ∑ v ∈ Q, ∑ s ∈ U, G u v s / (1 + L) ^ m := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
      exact hterm u v s
    _ = (∑ u ∈ P, ∑ v ∈ Q, ∑ s ∈ U, G u v s) / (1 + L) ^ m := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
    _ ≤ _ :=
      div_le_div_of_nonneg_right (hSchur k hk e hij hil hjl hj hl z P Q U (fun u => ‖f u‖)
        (fun v => ‖g v‖) (fun s => ‖h s‖) (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)) hden.le

end NavierStokes
