import PeriodicDiscreteConvectionTail

namespace NavierStokes

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize

/-- The phase distance evaluated at the actual sampled labels. -/
noncomputable def periodicDiscreteConvectionPhaseDistance (a b c : GridPhase) : ℝ :=
  periodicDyadicConvectionPhaseDistance a.1 b.1 c.1 (periodicConvectionGridPhase a)
    (periodicConvectionGridPhase b) (periodicConvectionGridPhase c)

/-- The selected sampled kernel stays in the canonical first-input,
    second-input, and output order. -/
noncomputable def periodicDiscreteConvectionShellSum (k : Fin 3 → ℤ) (e : Fin 3 → ComplexVelocity)
    (P : Finset (PeriodicConvectionGridPacket (k 0))) (Q : Finset (PeriodicConvectionGridPacket (k 1)))
    (U : Finset (PeriodicConvectionGridPacket (k 2)))
    (f : PeriodicConvectionGridPacket (k 0) → ℂ) (g : PeriodicConvectionGridPacket (k 1) → ℂ)
    (h : PeriodicConvectionGridPacket (k 2) → ℂ)
    (w : PeriodicConvectionGridPacket (k 0) → PeriodicConvectionGridPacket (k 1) →
      PeriodicConvectionGridPacket (k 2) → ℂ) : ℂ :=
  ∑ x ∈ P, ∑ y ∈ Q, ∑ z ∈ U, w x y z *
    periodicDiscreteConvectionKernel ⟨k 0, x⟩ ⟨k 1, y⟩ ⟨k 2, z⟩ (e 0) (e 1) (e 2) * (f x * g y * h z)

set_option maxHeartbeats 2200000 in
/-- Orient the discrete Schur bound at the largest shell. Only the order
    of finite counting changes in the first- and second-input cases. -/
theorem norm_periodicDiscreteConvectionShellSum_far_le (m : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ (k : Fin 3 → ℤ), (∀ i, 0 ≤ k i) → ∀ (e : Fin 3 → ComplexVelocity)
      (P : Finset (PeriodicConvectionGridPacket (k 0))) (Q : Finset (PeriodicConvectionGridPacket (k 1)))
      (U : Finset (PeriodicConvectionGridPacket (k 2)))
      (f : PeriodicConvectionGridPacket (k 0) → ℂ) (g : PeriodicConvectionGridPacket (k 1) → ℂ)
      (h : PeriodicConvectionGridPacket (k 2) → ℂ) {L : ℝ}, 0 ≤ L →
      ∀ (w : PeriodicConvectionGridPacket (k 0) → PeriodicConvectionGridPacket (k 1) →
        PeriodicConvectionGridPacket (k 2) → ℂ),
      (∀ x y z, ‖w x y z‖ ≤ 1) →
      (∀ x y z, periodicDiscreteConvectionPhaseDistance ⟨k 0, x⟩ ⟨k 1, y⟩ ⟨k 2, z⟩ < L → w x y z = 0) →
      ‖periodicDiscreteConvectionShellSum k e P Q U f g h w‖ ≤
        (B * periodicDyadicConvectionSliceWeight k e *
          (Real.sqrt (∑ x ∈ P, ‖f x‖ ^ 2) * Real.sqrt (∑ y ∈ Q, ‖g y‖ ^ 2) *
            Real.sqrt (∑ z ∈ U, ‖h z‖ ^ 2))) / (1 + L) ^ m := by
  obtain ⟨B, hB, hBound⟩ := norm_sum_periodicDiscreteConvectionKernel_far_le m
  refine ⟨B, hB, ?_⟩
  intro k hk e P Q U f g h L hL w hw hFar
  let z₀ (i : Fin 3) : PeriodicConvectionGridPacket (k i) := (0, 0)
  let T (x : PeriodicConvectionGridPacket (k 0)) (y : PeriodicConvectionGridPacket (k 1))
      (z : PeriodicConvectionGridPacket (k 2)) :=
    w x y z * periodicDiscreteConvectionKernel ⟨k 0, x⟩ ⟨k 1, y⟩ ⟨k 2, z⟩ (e 0) (e 1) (e 2) *
      (f x * g y * h z)
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h10 := Ne.symm h01
  have h20 := Ne.symm h02
  have h21 := Ne.symm h12
  by_cases hFirst : k 1 ≤ k 0 ∧ k 2 ≤ k 0
  · have h := hBound k hk e (i := 0) (j := 1) (l := 2) h01 h02 h12 hFirst.1 hFirst.2
      z₀ Q U P g h f hL (fun y z x => w x y z) (fun y z x => hw x y z) (fun y z x hNear =>
        hFar x y z (by simpa only [periodicDiscreteConvectionPhaseDistance, periodicConvectionGridPacketPoint,
          Function.update_self, Function.update_of_ne h01, Function.update_of_ne h02, Function.update_of_ne h10,
          Function.update_of_ne h12, Function.update_of_ne h20, Function.update_of_ne h21] using hNear))
    have hSum : (∑ y ∈ Q, ∑ z ∈ U, ∑ x ∈ P, T x y z) = ∑ x ∈ P, ∑ y ∈ Q, ∑ z ∈ U, T x y z := by
      calc
        _ = ∑ y ∈ Q, ∑ x ∈ P, ∑ z ∈ U, T x y z := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    change ‖∑ x ∈ P, ∑ y ∈ Q, ∑ z ∈ U, T x y z‖ ≤ _
    rw [← hSum]
    simpa only [T, Function.update_self, Function.update_of_ne h01, Function.update_of_ne h02,
      Function.update_of_ne h10, Function.update_of_ne h12, Function.update_of_ne h20, Function.update_of_ne h21,
      mul_assoc, mul_left_comm, mul_comm] using h
  by_cases hSecond : k 0 ≤ k 1 ∧ k 2 ≤ k 1
  · have h := hBound k hk e (i := 1) (j := 0) (l := 2) h10 h12 h02 hSecond.1 hSecond.2
      z₀ P U Q f h g hL (fun x z y => w x y z) (fun x z y => hw x y z) (fun x z y hNear =>
        hFar x y z (by simpa only [periodicDiscreteConvectionPhaseDistance, periodicConvectionGridPacketPoint,
          Function.update_self, Function.update_of_ne h01, Function.update_of_ne h02, Function.update_of_ne h10,
          Function.update_of_ne h12, Function.update_of_ne h20, Function.update_of_ne h21] using hNear))
    have hSum : (∑ x ∈ P, ∑ z ∈ U, ∑ y ∈ Q, T x y z) = ∑ x ∈ P, ∑ y ∈ Q, ∑ z ∈ U, T x y z :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    change ‖∑ x ∈ P, ∑ y ∈ Q, ∑ z ∈ U, T x y z‖ ≤ _
    rw [← hSum]
    simpa only [T, Function.update_self, Function.update_of_ne h01, Function.update_of_ne h02,
      Function.update_of_ne h10, Function.update_of_ne h12, Function.update_of_ne h20, Function.update_of_ne h21,
      mul_assoc, mul_left_comm, mul_comm] using h
  have hThird₀ : k 0 ≤ k 2 := by omega
  have hThird₁ : k 1 ≤ k 2 := by omega
  have h := hBound k hk e (i := 2) (j := 0) (l := 1) h20 h21 h01 hThird₀ hThird₁
    z₀ P Q U f g h hL w hw (fun x y z hNear =>
      hFar x y z (by simpa only [periodicDiscreteConvectionPhaseDistance, periodicConvectionGridPacketPoint,
        Function.update_self, Function.update_of_ne h01, Function.update_of_ne h02, Function.update_of_ne h10,
        Function.update_of_ne h12, Function.update_of_ne h20, Function.update_of_ne h21] using hNear))
  simpa only [periodicDiscreteConvectionShellSum, Function.update_self, Function.update_of_ne h01,
    Function.update_of_ne h02, Function.update_of_ne h10, Function.update_of_ne h12,
    Function.update_of_ne h20, Function.update_of_ne h21] using h

end NavierStokes
