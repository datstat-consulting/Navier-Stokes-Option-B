import PeriodicAffineUniformHighInputParents
import PeriodicCoreStopping

open Filter MeasureTheory Set

namespace NavierStokes

set_option maxHeartbeats 4000000 in
/-- At a fixed regular reset, all input clusters whose modes are sufficiently
    high have uniformly small gradient power. -/
theorem SolvesOn.exists_uniform_highCluster_reset_small
    {T ν r ε : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hr : r ∈ Ico 0 T) (hε : 0 < ε) :
    ∃ K ≥ (1 : ℝ), ∀ P : Finset OwnershipInputPacketIndex,
      (∀ n ∈ ownershipInputClusterModes P, K ≤ frequencyMagnitude n) →
      hu.ownershipInputClusterPower P r < ε := by
  classical
  let w (x : Space) := u (x, r)
  let g (k : WaveVector) := frequencyMagnitude k ^ 2 * velocityModeEnergy w k
  let G := cellIntegral 0 (gradientSquared w)
  have hw := hu.smoothPeriodicSolenoidal_slice hr
  have hsum : HasSum g G := frequency_sq_mul_velocityModeEnergy_hasSum hw.1 hw.2.1 0
  have hgn (k : WaveVector) : 0 ≤ g k := mul_nonneg (sq_nonneg _) (velocityModeEnergy_nonneg w k)
  have happrox : ∀ᶠ F : Finset WaveVector in atTop, G - ε < ∑ k ∈ F, g k :=
    hsum.eventually (Ioi_mem_nhds (sub_lt_self _ hε))
  obtain ⟨F, hF⟩ := eventually_atTop.mp happrox
  let K := 1 + ∑ k ∈ F, frequencyMagnitude k
  have hK : 1 ≤ K := le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => frequencyMagnitude_nonneg k)
  refine ⟨K, hK, ?_⟩
  intro P hP
  let D := ownershipInputClusterModes P
  have hdisjoint : Disjoint D F := Finset.disjoint_left.mpr fun k hk hFmem => by
    have hbound := Finset.single_le_sum (fun n _ => frequencyMagnitude_nonneg n) hFmem
    have hlt : frequencyMagnitude k < K := lt_of_le_of_lt hbound (by dsimp only [K]; linarith)
    exact (not_le_of_gt hlt) (hP k hk)
  have hall := (hsum.summable.sum_le_tsum (D ∪ F) (fun k _ => hgn k)).trans_eq hsum.tsum_eq
  rw [Finset.sum_union hdisjoint] at hall
  have htail : (∑ k ∈ D, g k) < ε := by linarith only [hall, hF F le_rfl]
  exact (hu.ownershipInputClusterPower_le_bandGradient hr P).trans_lt htail

/-- A root threshold fixed at the reset suppresses every cluster above the
    square-root heat floor, independently of the later finite registry. -/
theorem SolvesOn.exists_uniform_heatFloor_reset_small
    {T ν r ε : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hr : r ∈ Ico 0 T) (hε : 0 < ε) :
    ∃ Λ ≥ (1 : ℝ), ∀ a ≥ Λ, ∀ P : Finset OwnershipInputPacketIndex,
      (∀ n ∈ ownershipInputClusterModes P, RecurrentBlockBandExit.heatInputFloor a ≤ frequencyMagnitude n) →
      hu.ownershipInputClusterPower P r < ε := by
  obtain ⟨K, hK, htail⟩ := hu.exists_uniform_highCluster_reset_small hr hε
  let Λ := max 1 ((256 * K) ^ 2)
  refine ⟨Λ, le_max_left _ _, ?_⟩
  intro a ha P hP
  have ha1 : 1 ≤ a := (le_max_left (1 : ℝ) ((256 * K) ^ 2)).trans ha
  have hasq : (256 * K) ^ 2 ≤ a := (le_max_right (1 : ℝ) ((256 * K) ^ 2)).trans ha
  have hsqrt0 := Real.sqrt_nonneg a
  have hsqrt := Real.sq_sqrt (zero_le_one.trans ha1)
  have hfloor : K ≤ RecurrentBlockBandExit.heatInputFloor a := by
    dsimp only [RecurrentBlockBandExit.heatInputFloor]
    nlinarith
  exact htail P (fun n hn => hfloor.trans (hP n hn))

end NavierStokes
