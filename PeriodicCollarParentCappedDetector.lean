import PeriodicCollarParentClusterDecay
import FourierPacket

open Set
open scoped ComplexConjugate

namespace NavierStokes

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize

/-- The real physical detector is the real part of its Fourier velocity
    polynomial on the torus. -/
theorem realFourierPacket_conjugate_eq_re_periodicComplexVelocityModeSum
    (D : Finset WaveVector) (v : WaveVector → ComplexVelocity) (x : Space) (i : Fin 3) :
    realFourierPacket D (fun n => conjugateVelocity (v n)) x i =
      (periodicComplexVelocityModeSum D v (torusPoint x) i).re := by
  rw [← Complex.conj_re (periodicComplexVelocityModeSum D v (torusPoint x) i)]
  simp only [realFourierPacket, conjugateVelocity, periodicComplexVelocityModeSum, map_sum, map_mul,
    modeCharacter_eq_mFourier, ← UnitAddTorus.mFourier_neg]
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5500000 in
/-- The canonical detector on the original sampled collar has the exact
    earlier velocity first hit and a physical spatial profile bounded by
    scale to the power three halves times a fixed normalized tail. -/
theorem SolvesOn.exists_capped_collared_terminal_detector
    {T ν reset : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (m : ℕ) {lo hi : ℝ} (hlo : 0 < lo) (hhi : 0 < hi) :
    ∃ C ≥ (0 : ℝ), ∀ {scale q level : ℝ}, 0 < scale → 0 ≤ reset → reset ≤ q → q < T → 0 < level →
      ∀ (H : Finset GridPhase),
      (∀ z ∈ H, 0 ≤ z.1 ∧ lo * scale ≤ periodicDyadicScale z.1 ∧ periodicDyadicScale z.1 ≤ hi * scale) →
      let J := periodicConvectionGridOwnershipInputs H
      hu.ownershipInputClusterPower J q = level →
      (∀ t ∈ Ico reset q, hu.ownershipInputClusterPower J t < level) →
      let D := ownershipInputClusterModes J
      let a := hu.physicalInputPacketCoefficient q
      let R := 4 * (hi * scale)
      let v (n : WaveVector) := (↑(R * Real.sqrt level)⁻¹ : ℂ) • ownershipClusterVelocityTest J a n
      (∀ n ∉ D, v n = 0) ∧ (∀ n, waveDot n (v n) = 0) ∧
        (∑ n ∈ D, ∑ i : Fin 3, ‖v n i‖ ^ 2) ≤ 1 ∧
        (periodicBandPairing D v (velocityFourierCoeff (fun x => u (x, q)))).re = Real.sqrt level / R ∧
        (∀ t ∈ Ico reset q, ‖periodicBandPairing D v (velocityFourierCoeff (fun x => u (x, t)))‖ <
          Real.sqrt level / R) ∧
        ∀ (center : PacketTorus) {L : ℝ}, 0 ≤ L →
          (∀ z ∈ H, scale * ‖periodicPacketGridPoint z.2.1 - center‖ ≤ L) → ∀ x : Space,
            ‖realFourierPacket D (fun n => conjugateVelocity (v n)) x‖ ≤
              C * (scale * Real.sqrt scale) /
                (1 + lo * max 0 (scale * ‖center - torusPoint x‖ - L)) ^ m := by
  classical
  obtain ⟨B, hB, hDecay⟩ := norm_periodicComplexVelocityModeSum_collaredOwnershipCluster_le m hlo hhi
  refine ⟨B * (hi * Real.sqrt hi) / 4, by positivity, ?_⟩
  intro scale q level hscale hr hrq hq hlevel H hH J hh hf D a R v
  have hR : 0 < R := by dsimp only [R]; positivity
  have hBand (n : WaveVector) (hn : n ∈ D) : frequencyMagnitude n ≤ R := by
    obtain ⟨z, hz, hzn⟩ := periodicConvectionGridOwnershipInputs_modes hn
    exact (mem_periodicDyadicBandModes.mp hzn).2.le.trans
      (mul_le_mul_of_nonneg_left (hH _ hz).2.2 (by norm_num))
  obtain ⟨hSupport, hSol, hNorm, _, hTerminal, hEarlier⟩ :=
    hu.capped_velocity_test_at_input_cluster_first_crossing hr hrq hq hlevel hR J hBand hh hf
  refine ⟨hSupport, hSol, hNorm, hTerminal, hEarlier, ?_⟩
  intro center L hL hCenter x
  have hP : (∑ z ∈ H, ∑ j : Fin 3, ‖a (Sum.inr z, j)‖ ^ 2) = level := by
    change hu.ownershipInputClusterPower (periodicConvectionGridOwnershipInputs H) q = level at hh
    unfold SolvesOn.ownershipInputClusterPower periodicConvectionGridOwnershipInputs at hh
    rw [Finset.sum_map, Finset.sum_product] at hh
    exact hh
  have hWeight : 0 ≤ 1 + lo * max 0 (scale * ‖center - torusPoint x‖ - L) :=
    add_nonneg zero_le_one (mul_nonneg hlo.le (le_max_left _ _))
  apply (pi_norm_le_iff_of_nonneg (div_nonneg (by positivity) (pow_nonneg hWeight _))).mpr
  intro i
  rw [realFourierPacket_conjugate_eq_re_periodicComplexVelocityModeSum]
  have hMode : periodicComplexVelocityModeSum D v (torusPoint x) i =
      (↑(R * Real.sqrt level)⁻¹ : ℂ) *
        periodicComplexVelocityModeSum D (ownershipClusterVelocityTest J a) (torusPoint x) i := by
    simp only [periodicComplexVelocityModeSum, v, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
  have hC : 0 < R * Real.sqrt level := by positivity
  have h := hDecay hscale H hH a center (torusPoint x) L hL hCenter i
  rw [hP] at h
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [hMode, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hC.le)]
  refine (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hC.le)).trans_eq ?_
  rw [← mul_div_assoc]
  congr 1
  rw [Real.sqrt_mul hhi.le]
  dsimp only [R]
  field_simp [hhi.ne', hscale.ne', (Real.sqrt_pos.mpr hlevel).ne']
  <;> ring

#print axioms realFourierPacket_conjugate_eq_re_periodicComplexVelocityModeSum
#print axioms SolvesOn.exists_capped_collared_terminal_detector

end NavierStokes
