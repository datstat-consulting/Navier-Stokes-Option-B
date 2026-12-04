import OwnershipVelocityParent

open Set

namespace NavierStokes

set_option maxHeartbeats 3200000 in
/-- Dividing the synthesized detector by its certified upper norm bound
    preserves the first crossing and gives a fixed square-sum bound on
    its original packet coefficients. -/
theorem SolvesOn.capped_velocity_test_at_input_cluster_first_crossing
    {T ν r q L R : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p)
    (hr : 0 ≤ r) (hrq : r ≤ q) (hq : q < T) (hL : 0 < L) (hR : 0 < R)
    (H : Finset OwnershipInputPacketIndex)
    (hBand : ∀ n ∈ ownershipInputClusterModes H, frequencyMagnitude n ≤ R)
    (hHit : hu.ownershipInputClusterPower H q = L)
    (hFirst : ∀ t ∈ Ico r q, hu.ownershipInputClusterPower H t < L) :
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    let D := ownershipInputClusterModes H
    let a := hu.physicalInputPacketCoefficient q
    let C := R * Real.sqrt L
    let v (n : WaveVector) := (↑C⁻¹ : ℂ) • ownershipClusterVelocityTest H a n
    (∀ n ∉ D, v n = 0) ∧ (∀ n, waveDot n (v n) = 0) ∧
      (∑ n ∈ D, ∑ i : Fin 3, ‖v n i‖ ^ 2) ≤ 1 ∧
      (∑ z ∈ H, ‖(↑C⁻¹ : ℂ) * a z‖ ^ 2) = R⁻¹ ^ 2 ∧
      (periodicBandPairing D v (c q)).re = Real.sqrt L / R ∧
      ∀ t ∈ Ico r q, ‖periodicBandPairing D v (c t)‖ < Real.sqrt L / R := by
  intro c D a C v
  have hC : 0 < C := mul_pos hR (Real.sqrt_pos.mpr hL)
  have hinv : 0 ≤ C⁻¹ := inv_nonneg.mpr hC.le
  have hLsq : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL.le
  have hCsq : C ^ 2 = R ^ 2 * L := by rw [show C = R * Real.sqrt L from rfl, mul_pow, hLsq]
  have ha : (∑ z ∈ H, ‖a z‖ ^ 2) = L := hHit
  let w := ownershipClusterVelocityTest H a
  have hPair (t : ℝ) (ht : t ∈ Ico 0 T) :
      periodicBandPairing D w (c t) =
        ∑ z ∈ H, (starRingEnd ℂ) (a z) * hu.physicalInputPacketCoefficient t z :=
    hu.ownershipClusterVelocityTest_pairing ht H a D (fun _ hz => hz)
  have hScalePair (t : ℝ) : periodicBandPairing D v (c t) = (↑C⁻¹ : ℂ) * periodicBandPairing D w (c t) := by
    simp only [periodicBandPairing, v, w, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal,
      Finset.mul_sum, mul_assoc]
  have hTerminal : periodicBandPairing D w (c q) = (L : ℂ) := by
    rw [hPair q ⟨hr.trans hrq, hq⟩]
    change (∑ z ∈ H, (starRingEnd ℂ) (a z) * a z) = _
    simp only [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum, ha]
  have hTerminalValue : C⁻¹ * L = Real.sqrt L / R := by
    change (R * Real.sqrt L)⁻¹ * L = Real.sqrt L / R
    field_simp [hR.ne', (Real.sqrt_pos.mpr hL).ne']
    nlinarith only [hLsq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    simp only [v, ownershipClusterVelocityTest_eq_zero_of_notMem H a hn, smul_zero]
  · intro n
    simp only [v, waveDot_smul, waveDot_ownershipClusterVelocityTest, mul_zero]
  · change (∑ n ∈ D, ∑ i : Fin 3, ‖((↑C⁻¹ : ℂ) • w n) i‖ ^ 2) ≤ 1
    simp only [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hinv,
      mul_pow, ← Finset.mul_sum]
    have htest := sum_sq_ownershipClusterVelocityTest_le H a D hBand
    rw [ha, ← hCsq] at htest
    exact (mul_le_mul_of_nonneg_left htest (sq_nonneg _)).trans_eq
      (by rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hC.ne')])
  · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hinv,
      mul_pow, ← Finset.mul_sum, ha]
    rw [inv_pow, hCsq]
    field_simp [hR.ne', hL.ne']
  · rw [hScalePair, hTerminal, ← Complex.ofReal_mul, Complex.ofReal_re, hTerminalValue]
  · intro t ht
    have hPower : 0 ≤ hu.ownershipInputClusterPower H t := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsmaller := Real.sqrt_lt_sqrt hPower (hFirst t ht)
    have hsum : ‖∑ z ∈ H, (starRingEnd ℂ) (a z) * hu.physicalInputPacketCoefficient t z‖ ≤
        Real.sqrt L * Real.sqrt (hu.ownershipInputClusterPower H t) := by
      calc
        _ ≤ ∑ z ∈ H, ‖(starRingEnd ℂ) (a z) * hu.physicalInputPacketCoefficient t z‖ := norm_sum_le _ _
        _ = ∑ z ∈ H, ‖a z‖ * ‖hu.physicalInputPacketCoefficient t z‖ := by
          simp only [norm_mul, Complex.norm_conj]
        _ ≤ _ := by
          rw [← ha]
          exact Real.sum_mul_le_sqrt_mul_sqrt H (fun z => ‖a z‖)
            (fun z => ‖hu.physicalInputPacketCoefficient t z‖)
    rw [hScalePair, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hinv,
      hPair t ⟨hr.trans ht.1, ht.2.trans hq⟩]
    calc
      _ ≤ C⁻¹ * (Real.sqrt L * Real.sqrt (hu.ownershipInputClusterPower H t)) :=
        mul_le_mul_of_nonneg_left hsum hinv
      _ < C⁻¹ * (Real.sqrt L * Real.sqrt L) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hsmaller (Real.sqrt_pos.mpr hL)) (inv_pos.mpr hC)
      _ = _ := by rw [← pow_two, hLsq, hTerminalValue]

#print axioms SolvesOn.capped_velocity_test_at_input_cluster_first_crossing

end NavierStokes
