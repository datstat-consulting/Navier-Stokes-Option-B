import PeriodicCollarParentCappedDetector
import PeriodicAffineStrictHighParents

open Set

namespace NavierStokes

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4100000 in
/-- At the earlier registered first hit, the canonical capped detector
    has the exact normalized coefficient cap used by the uniform
    centered lift, and its normalized velocity reading is fixed from the
    chart-scaled frontier. -/
theorem SolvesOn.collared_registry_terminal_coefficient_cap_and_frontier
    {T ν reset hit q scale hi frontier : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hr : 0 ≤ reset) (hHit : hit < T)
    (hscale : 0 < scale) (hhi : 0 < hi) (hFront : 0 < frontier) (H : Finset GridPhase)
    (hH : ∀ z ∈ H, periodicDyadicScale z.1 ≤ hi * scale)
    (hEvent : AffineStrictParentAtLevel hu reset hit (scale * frontier) (periodicConvectionGridOwnershipInputs H, q)) :
    let J := periodicConvectionGridOwnershipInputs H
    let D := ownershipInputClusterModes J
    let a := hu.physicalInputPacketCoefficient q
    let R := 4 * (hi * scale)
    let s : ℂ := (↑(R * Real.sqrt (scale * frontier))⁻¹ : ℂ)
    let v (n : WaveVector) := s • ownershipClusterVelocityTest J a n
    scale * Real.sqrt (∑ z ∈ H, ∑ j : Fin 3, ‖s * a (Sum.inr z, j)‖ ^ 2) = (4 * hi)⁻¹ ∧
      Real.sqrt scale * (periodicBandPairing D v (velocityFourierCoeff (fun x => u (x, q)))).re =
        Real.sqrt frontier / (4 * hi) := by
  classical
  intro J D a R s v
  rcases hEvent with ⟨_, hq, _, hLevel, hPrior, _⟩
  have hR : 0 < R := by dsimp only [R]; positivity
  have hBand (n : WaveVector) (hn : n ∈ D) : frequencyMagnitude n ≤ R := by
    obtain ⟨z, hz, hzn⟩ := periodicConvectionGridOwnershipInputs_modes hn
    exact (mem_periodicDyadicBandModes.mp hzn).2.le.trans (mul_le_mul_of_nonneg_left (hH z hz) (by norm_num))
  obtain ⟨_, _, _, hPower, hReading, _⟩ := hu.capped_velocity_test_at_input_cluster_first_crossing hr hq.1.le
    (hq.2.trans hHit) (mul_pos hscale hFront) hR J hBand hLevel hPrior
  have hSame : (∑ z ∈ H, ∑ j : Fin 3, ‖s * a (Sum.inr z, j)‖ ^ 2) = R⁻¹ ^ 2 := by
    change (∑ z ∈ periodicConvectionGridOwnershipInputs H, ‖s * a z‖ ^ 2) = R⁻¹ ^ 2 at hPower
    unfold periodicConvectionGridOwnershipInputs at hPower
    rw [Finset.sum_map, Finset.sum_product] at hPower
    exact hPower
  constructor
  · rw [hSame, Real.sqrt_sq (inv_nonneg.mpr hR.le)]
    dsimp only [R]
    field_simp [hhi.ne', hscale.ne']
  · change Real.sqrt scale * (periodicBandPairing D v (velocityFourierCoeff (fun x => u (x, q)))).re = _
    rw [hReading, Real.sqrt_mul hscale.le, ← mul_div_assoc, ← mul_assoc, ← pow_two, Real.sq_sqrt hscale.le]
    dsimp only [R]
    field_simp [hhi.ne', hscale.ne']

#print axioms SolvesOn.collared_registry_terminal_coefficient_cap_and_frontier

end NavierStokes
