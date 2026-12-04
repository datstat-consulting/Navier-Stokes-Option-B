import PeriodicDiscreteConvectionEnvelope
import PeriodicDiscreteConvectionCanonicalTail

namespace NavierStokes

local notation "PhasePoint" => PacketTorus × WaveVector

private theorem convectionEnvelope_update_swap (z : Fin 3 → PhasePoint)
    {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (u v s : PhasePoint) :
    Function.update (Function.update (Function.update z i s) j u) l v =
      Function.update (Function.update (Function.update z j u) l v) i s := by
  funext r
  by_cases hi : r = i
  · subst r
    simp only [Function.update_of_ne hij, Function.update_of_ne hil, Function.update_self]
  by_cases hj : r = j
  · subst r
    simp only [Function.update_of_ne hi, Function.update_of_ne hjl, Function.update_self]
  by_cases hl : r = l
  · subst r
    simp only [Function.update_of_ne hi, Function.update_self]
  simp only [Function.update_of_ne hi, Function.update_of_ne hj, Function.update_of_ne hl]

private theorem sum_periodicDiscreteConvectionRadial_schur :
    ∃ C ≥ (0 : ℝ), ∀ (k : Fin 3 → ℤ), (∀ r, 0 ≤ k r) →
      ∀ {i j l : Fin 3}, i ≠ j → i ≠ l → j ≠ l → k j ≤ k i → k l ≤ k i →
      k i ≤ max (k j) (k l) + 2 →
      ∀ (z : Fin 3 → PhasePoint) (P : Finset (PeriodicConvectionGridPacket (k j)))
        (Q : Finset (PeriodicConvectionGridPacket (k l))) (U : Finset (PeriodicConvectionGridPacket (k i)))
        (f : PeriodicConvectionGridPacket (k j) → ℝ) (g : PeriodicConvectionGridPacket (k l) → ℝ)
        (h : PeriodicConvectionGridPacket (k i) → ℝ),
      (∀ x ∈ P, 0 ≤ f x) → (∀ y ∈ Q, 0 ≤ g y) →
      let d (r : Fin 3) := periodicConvectionGridAmplitude (k r)
      let Z x y s := Function.update
        (Function.update (Function.update z i (periodicConvectionGridPacketPoint (k i) s))
          j (periodicConvectionGridPacketPoint (k j) x)) l (periodicConvectionGridPacketPoint (k l) y)
      (∑ x ∈ P, ∑ y ∈ Q, ∑ s ∈ U,
          (d 0 * d 1 * d 2 * periodicDiscreteConvectionRadial k (Z x y s)) * (f x * g y * h s)) ≤
        C * (Real.sqrt (∑ x ∈ P, f x ^ 2) * Real.sqrt (∑ y ∈ Q, g y ^ 2) *
          Real.sqrt (∑ s ∈ U, h s ^ 2)) := by
  obtain ⟨A, hA, hSingle⟩ := sum_periodicDiscreteConvectionRadial_single_le
  obtain ⟨B, hB, hPair⟩ := sum_periodicDiscreteConvectionRadial_pair_le
  refine ⟨Real.sqrt A * Real.sqrt B, mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  intro k hk i j l hij hil hjl hj hl hGap z P Q U f g h hf hg d Z
  let π (r : Fin 3) := periodicConvectionGridPacketPoint (k r)
  obtain ⟨p, hpi, hpi₁, hpi₂⟩ : ∃ p, p ≠ i ∧ k p ≤ k i ∧ k i ≤ k p + 2 := by
    rcases le_total (k j) (k l) with h | h
    · rw [max_eq_right h] at hGap
      exact ⟨l, hil.symm, hl, hGap⟩
    · rw [max_eq_left h] at hGap
      exact ⟨j, hij.symm, hj, hGap⟩
  have hRow (x : PeriodicConvectionGridPacket (k j)) (_ : x ∈ P)
      (y : PeriodicConvectionGridPacket (k l)) (_ : y ∈ Q) :
      d i ^ 2 * (∑ s ∈ U, periodicDiscreteConvectionRadial k (Z x y s)) ≤ A := by
    have hZ (s : PeriodicConvectionGridPacket (k i)) :
        Z x y s = Function.update (Function.update (Function.update z j (π j x)) l (π l y)) i (π i s) :=
      convectionEnvelope_update_swap z hij hil hjl (π j x) (π l y) (π i s)
    simp_rw [hZ]
    exact hSingle k hk hpi hpi₁ hpi₂ (Function.update (Function.update z j (π j x)) l (π l y)) U
  have hColumn (s : PeriodicConvectionGridPacket (k i)) (_ : s ∈ U) :
      d j ^ 2 * d l ^ 2 * (∑ x ∈ P, ∑ y ∈ Q, periodicDiscreteConvectionRadial k (Z x y s)) ≤ B :=
    hPair k hk hij hil hjl hj hl (Function.update z i (π i s)) P Q
  have hNorm (p : Fin 3 → PhasePoint) : 0 ≤ periodicDiscreteConvectionRadial k p :=
    div_nonneg zero_le_one (pow_nonneg (add_nonneg zero_le_one
      (periodicDyadicConvectionPhaseDistance_nonneg k p)) _)
  have h := sum_mul_le_finite_trilinear_schur_grid_normalized
    P Q U (fun x y s => periodicDiscreteConvectionRadial k (Z x y s)) f g h
    (periodicConvectionGridAmplitude_pos (k j)) (periodicConvectionGridAmplitude_pos (k l))
    (periodicConvectionGridAmplitude_pos (k i)) hA hB
    (fun x _ y _ s _ => hNorm (Z x y s)) hf hg hRow hColumn
  have hProd : d 0 * d 1 * d 2 = d j * d l * d i := by
    have h₀ : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
    have h₁ : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
    have h₂ : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
    fin_cases i <;> fin_cases j <;> fin_cases l <;>
      first
      | exact (hij rfl).elim
      | exact (hil rfl).elim
      | exact (hjl rfl).elim
      | simp only [h₀, h₁, h₂] <;> ring
  simpa only [hProd] using h

/-- Any signed sampled kernel with the radial envelope has the same
    finite-label far debit. The amplitude can include all Fourier
    multiplier and polarization factors. -/
theorem norm_sum_periodicDiscreteConvectionEnvelope_far_le (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (k : Fin 3 → ℤ), (∀ r, 0 ≤ k r) →
      ∀ {i j l : Fin 3}, i ≠ j → i ≠ l → j ≠ l → k j ≤ k i → k l ≤ k i →
      ∀ (z : Fin 3 → PhasePoint) (P : Finset (PeriodicConvectionGridPacket (k j)))
        (Q : Finset (PeriodicConvectionGridPacket (k l))) (U : Finset (PeriodicConvectionGridPacket (k i)))
        (f : PeriodicConvectionGridPacket (k j) → ℂ) (g : PeriodicConvectionGridPacket (k l) → ℂ)
        (h : PeriodicConvectionGridPacket (k i) → ℂ) {L A : ℝ}, 0 ≤ L → 0 ≤ A →
      ∀ (K w : PeriodicConvectionGridPacket (k j) → PeriodicConvectionGridPacket (k l) →
        PeriodicConvectionGridPacket (k i) → ℂ),
      (∀ x y s, ‖w x y s‖ ≤ 1) →
      (max (k j) (k l) + 3 ≤ k i → ∀ x y s, K x y s = 0) →
      let d (r : Fin 3) := periodicConvectionGridAmplitude (k r)
      let Z x y s := Function.update
        (Function.update (Function.update z i (periodicConvectionGridPacketPoint (k i) s))
          j (periodicConvectionGridPacketPoint (k j) x)) l (periodicConvectionGridPacketPoint (k l) y)
      let D x y s := periodicDyadicConvectionPhaseDistance (k 0) (k 1) (k 2)
        (Z x y s 0) (Z x y s 1) (Z x y s 2)
      (∀ x y s, ‖K x y s‖ ≤ d 0 * d 1 * d 2 * A / (1 + D x y s) ^ (m + 16)) →
      (∀ x y s, D x y s < L → w x y s = 0) →
      ‖∑ x ∈ P, ∑ y ∈ Q, ∑ s ∈ U, w x y s * K x y s * (f x * g y * h s)‖ ≤
        C * A / (1 + L) ^ m * (Real.sqrt (∑ x ∈ P, ‖f x‖ ^ 2) *
          Real.sqrt (∑ y ∈ Q, ‖g y‖ ^ 2) * Real.sqrt (∑ s ∈ U, ‖h s‖ ^ 2)) := by
  obtain ⟨C, hC, hSchur⟩ := sum_periodicDiscreteConvectionRadial_schur
  refine ⟨C, hC, ?_⟩
  intro k hk i j l hij hil hjl hj hl z P Q U f g h L A hL hA K w hw hGap d Z D hK hFar
  let G := A / (1 + L) ^ m
  have hG : 0 ≤ G := div_nonneg hA (pow_nonneg (by linarith) _)
  by_cases hLive : k i ≤ max (k j) (k l) + 2
  · have hSchurAt := hSchur k hk hij hil hjl hj hl hLive z P Q U
      (fun x => ‖f x‖) (fun y => ‖g y‖) (fun s => ‖h s‖)
      (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
    have hTerm (x : PeriodicConvectionGridPacket (k j)) (y : PeriodicConvectionGridPacket (k l))
        (s : PeriodicConvectionGridPacket (k i)) :
        ‖w x y s * K x y s * (f x * g y * h s)‖ ≤
          G * ((d 0 * d 1 * d 2 * periodicDiscreteConvectionRadial k (Z x y s)) *
            (‖f x‖ * ‖g y‖ * ‖h s‖)) := by
      have hD : 0 ≤ D x y s := periodicDyadicConvectionPhaseDistance_nonneg k (Z x y s)
      have h₀ : 0 ≤ d 0 := periodicConvectionGridAmplitude_nonneg _
      have h₁ : 0 ≤ d 1 := periodicConvectionGridAmplitude_nonneg _
      have h₂ : 0 ≤ d 2 := periodicConvectionGridAmplitude_nonneg _
      have hDen : 0 < (1 + D x y s) ^ (16 : ℕ) := by positivity
      by_cases hn : D x y s < L
      · rw [hFar x y s hn, zero_mul, zero_mul, norm_zero]
        exact mul_nonneg hG (mul_nonneg
          (mul_nonneg (mul_nonneg (mul_nonneg h₀ h₁) h₂) (div_nonneg zero_le_one hDen.le)) (by positivity))
      have hScale : (1 + L) ^ m ≤ (1 + D x y s) ^ m :=
        pow_le_pow_left₀ (by positivity) (by linarith only [le_of_not_gt hn]) _
      simp only [norm_mul]
      calc
        _ ≤ ‖K x y s‖ * (‖f x‖ * ‖g y‖ * ‖h s‖) :=
          mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (hw x y s)) (by positivity)
        _ ≤ (d 0 * d 1 * d 2 * A / ((1 + L) ^ m * (1 + D x y s) ^ (16 : ℕ))) *
            (‖f x‖ * ‖g y‖ * ‖h s‖) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          refine (hK x y s).trans ?_
          rw [pow_add]
          exact div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (mul_nonneg h₀ h₁) h₂) hA)
            (mul_pos (by positivity) hDen) (mul_le_mul_of_nonneg_right hScale hDen.le)
        _ = _ := by
          unfold periodicDiscreteConvectionRadial
          change _ = (A / (1 + L) ^ m) *
            ((d 0 * d 1 * d 2 * (1 / (1 + D x y s) ^ (16 : ℕ))) * (‖f x‖ * ‖g y‖ * ‖h s‖))
          simp only [div_eq_mul_inv, mul_inv_rev]
          ring
    calc
      _ ≤ ∑ x ∈ P, ∑ y ∈ Q, ∑ s ∈ U, ‖w x y s * K x y s * (f x * g y * h s)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => norm_sum_le _ _))
      _ ≤ G * (∑ x ∈ P, ∑ y ∈ Q, ∑ s ∈ U,
          (d 0 * d 1 * d 2 * periodicDiscreteConvectionRadial k (Z x y s)) *
            (‖f x‖ * ‖g y‖ * ‖h s‖)) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun s _ => hTerm x y s
      _ ≤ _ := (mul_le_mul_of_nonneg_left hSchurAt hG).trans_eq (by dsimp only [G]; ring)
  · have hOff : max (k j) (k l) + 3 ≤ k i := by omega
    simp only [hGap hOff, mul_zero, zero_mul, Finset.sum_const_zero, norm_zero]
    positivity

/-- Apply the envelope bound in the canonical signed order of the two
    inputs and the output, regardless of which shell is largest. -/
theorem norm_sum_periodicDiscreteConvectionEnvelope_canonical_far_le (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (k : Fin 3 → ℤ), (∀ r, 0 ≤ k r) →
      ∀ (P : Finset (PeriodicConvectionGridPacket (k 0)))
        (Q : Finset (PeriodicConvectionGridPacket (k 1))) (U : Finset (PeriodicConvectionGridPacket (k 2)))
        (f : PeriodicConvectionGridPacket (k 0) → ℂ) (g : PeriodicConvectionGridPacket (k 1) → ℂ)
        (h : PeriodicConvectionGridPacket (k 2) → ℂ) {L A : ℝ}, 0 ≤ L → 0 ≤ A →
      ∀ (K w : PeriodicConvectionGridPacket (k 0) → PeriodicConvectionGridPacket (k 1) →
        PeriodicConvectionGridPacket (k 2) → ℂ),
      (∀ x y z, ‖w x y z‖ ≤ 1) →
      ((max (k 1) (k 2) + 3 ≤ k 0 ∨ max (k 0) (k 2) + 3 ≤ k 1 ∨ max (k 0) (k 1) + 3 ≤ k 2) →
        ∀ x y z, K x y z = 0) →
      let d (r : Fin 3) := periodicConvectionGridAmplitude (k r)
      let D (x : PeriodicConvectionGridPacket (k 0)) (y : PeriodicConvectionGridPacket (k 1))
          (z : PeriodicConvectionGridPacket (k 2)) :=
        periodicDiscreteConvectionPhaseDistance ⟨k 0, x⟩ ⟨k 1, y⟩ ⟨k 2, z⟩
      (∀ x y z, ‖K x y z‖ ≤ d 0 * d 1 * d 2 * A / (1 + D x y z) ^ (m + 16)) →
      (∀ x y z, D x y z < L → w x y z = 0) →
      ‖∑ x ∈ P, ∑ y ∈ Q, ∑ z ∈ U, w x y z * K x y z * (f x * g y * h z)‖ ≤
        C * A / (1 + L) ^ m * (Real.sqrt (∑ x ∈ P, ‖f x‖ ^ 2) *
          Real.sqrt (∑ y ∈ Q, ‖g y‖ ^ 2) * Real.sqrt (∑ z ∈ U, ‖h z‖ ^ 2)) := by
  obtain ⟨C, hC, hBound⟩ := norm_sum_periodicDiscreteConvectionEnvelope_far_le m
  refine ⟨C, hC, ?_⟩
  intro k hk P Q U f g h L A hL hA K w hw hGap d D hK hFar
  let z₀ (_ : Fin 3) : PhasePoint := (0, 0)
  let T (x : PeriodicConvectionGridPacket (k 0)) (y : PeriodicConvectionGridPacket (k 1))
      (z : PeriodicConvectionGridPacket (k 2)) := w x y z * K x y z * (f x * g y * h z)
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h10 := h01.symm
  have h20 := h02.symm
  have h21 := h12.symm
  by_cases hFirst : k 1 ≤ k 0 ∧ k 2 ≤ k 0
  · have hTail := hBound k hk (i := 0) (j := 1) (l := 2) h01 h02 h12 hFirst.1 hFirst.2
      z₀ Q U P g h f hL hA (fun y z x => K x y z) (fun y z x => w x y z) (fun y z x => hw x y z)
      (fun hGap₀ y z x => hGap (Or.inl hGap₀) x y z)
      (fun y z x => by
        simpa only [D, periodicDiscreteConvectionPhaseDistance, periodicConvectionGridPacketPoint,
          Function.update_self, Function.update_of_ne h10, Function.update_of_ne h20,
          Function.update_of_ne h12, Function.update_of_ne h02, Function.update_of_ne h01,
          Function.update_of_ne h21] using hK x y z)
      (fun y z x => by
        simpa only [D, periodicDiscreteConvectionPhaseDistance, periodicConvectionGridPacketPoint,
          Function.update_self, Function.update_of_ne h10, Function.update_of_ne h20,
          Function.update_of_ne h12, Function.update_of_ne h02, Function.update_of_ne h01,
          Function.update_of_ne h21] using hFar x y z)
    have hSum : (∑ y ∈ Q, ∑ z ∈ U, ∑ x ∈ P, T x y z) = ∑ x ∈ P, ∑ y ∈ Q, ∑ z ∈ U, T x y z := by
      calc
        _ = ∑ y ∈ Q, ∑ x ∈ P, ∑ z ∈ U, T x y z := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    change ‖∑ x ∈ P, ∑ y ∈ Q, ∑ z ∈ U, T x y z‖ ≤ _
    rw [← hSum]
    simpa only [T, mul_assoc, mul_left_comm, mul_comm] using hTail
  by_cases hSecond : k 0 ≤ k 1 ∧ k 2 ≤ k 1
  · have hTail := hBound k hk (i := 1) (j := 0) (l := 2) h10 h12 h02 hSecond.1 hSecond.2
      z₀ P U Q f h g hL hA (fun x z y => K x y z) (fun x z y => w x y z) (fun x z y => hw x y z)
      (fun hGap₁ x z y => hGap (Or.inr (Or.inl hGap₁)) x y z)
      (fun x z y => by
        simpa only [D, periodicDiscreteConvectionPhaseDistance, periodicConvectionGridPacketPoint,
          Function.update_self, Function.update_of_ne h10, Function.update_of_ne h20,
          Function.update_of_ne h12, Function.update_of_ne h02, Function.update_of_ne h01,
          Function.update_of_ne h21] using hK x y z)
      (fun x z y => by
        simpa only [D, periodicDiscreteConvectionPhaseDistance, periodicConvectionGridPacketPoint,
          Function.update_self, Function.update_of_ne h10, Function.update_of_ne h20,
          Function.update_of_ne h12, Function.update_of_ne h02, Function.update_of_ne h01,
          Function.update_of_ne h21] using hFar x y z)
    have hSum : (∑ x ∈ P, ∑ z ∈ U, ∑ y ∈ Q, T x y z) = ∑ x ∈ P, ∑ y ∈ Q, ∑ z ∈ U, T x y z :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    change ‖∑ x ∈ P, ∑ y ∈ Q, ∑ z ∈ U, T x y z‖ ≤ _
    rw [← hSum]
    simpa only [T, mul_assoc, mul_left_comm, mul_comm] using hTail
  have hThird₀ : k 0 ≤ k 2 := by omega
  have hThird₁ : k 1 ≤ k 2 := by omega
  exact hBound k hk (i := 2) (j := 0) (l := 1) h20 h21 h01 hThird₀ hThird₁
    z₀ P Q U f g h hL hA K w hw (fun hGap₂ => hGap (Or.inr (Or.inr hGap₂)))
    (fun x y z => by
      simpa only [D, periodicDiscreteConvectionPhaseDistance, periodicConvectionGridPacketPoint,
        Function.update_self, Function.update_of_ne h10, Function.update_of_ne h20,
        Function.update_of_ne h12, Function.update_of_ne h02, Function.update_of_ne h01,
        Function.update_of_ne h21] using hK x y z)
    (fun x y z => by
      simpa only [D, periodicDiscreteConvectionPhaseDistance, periodicConvectionGridPacketPoint,
        Function.update_self, Function.update_of_ne h10, Function.update_of_ne h20,
        Function.update_of_ne h12, Function.update_of_ne h02, Function.update_of_ne h01,
        Function.update_of_ne h21] using hFar x y z)

end NavierStokes
