import PeriodicAnnularPointCore
import PeriodicIntermediateDyadicDecomposition

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxHeartbeats 2400000 in
/-- A strain above the root comparator, with a small derivative below the
    lower cutoff, forces critical amplitude at a point in one of the
    actual intermediate sections. -/
theorem exists_intermediateAnnular_criticalPoint_of_strain_gap
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ c > (0 : ℝ), ∀ {w : Space → Space}, SmoothPeriodicSolenoidal w →
      ∀ {root L U : ℝ}, 1 ≤ L → L < U → U ≤ root →
      ∀ x : Space, ‖fderiv ℝ (periodicLowFrequencyVelocity L w) x‖ ≤ (κ / 4) * root ^ 2 →
      κ * root ^ 2 ≤ ‖fderiv ℝ (periodicLowFrequencyVelocity U w) x‖ →
      ∃ j : ℤ, 0 ≤ j ∧ L / 2 ≤ periodicDyadicScale j ∧ periodicDyadicScale j ≤ U ∧
        ∃ y : Space, c * periodicDyadicScale j ≤
          ‖periodicTerminalAnnularVelocity (periodicIntermediateDyadicModes L U j) w y‖ := by
  obtain ⟨D, hD, hBernstein⟩ := exists_periodicTerminalAnnularVelocity_supDerivative_bound
  let c := κ / (8 * D)
  have hc : 0 < c := div_pos hκ (by positivity)
  refine ⟨c, hc, ?_⟩
  intro w hw root L U hL hLU hUR x hLow hHigh
  obtain ⟨J, hJ, _, hPartition, hSq, _⟩ := exists_periodicIntermediateDyadic_decomposition hL hLU
  have hU : 0 < U := (zero_lt_one.trans_le hL).trans hLU
  have hRoot : 0 < root := hU.trans_le hUR
  by_contra hMissing
  let v (j : ℤ) := periodicTerminalAnnularVelocity (periodicIntermediateDyadicModes L U j) w
  have hCap (j : ℤ) (hj : j ∈ J) (y : Space) : ‖v j y‖ ≤ c * periodicDyadicScale j := by
    obtain ⟨hn, hlo, hhi⟩ := hJ j hj
    exact (lt_of_not_ge fun h => hMissing ⟨j, hn, hlo, hhi, y, h⟩).le
  have hDeriv (j : ℤ) (hj : j ∈ J) : ‖fderiv ℝ (v j) x‖ ≤ (D * c) * periodicDyadicScale j ^ 2 := by
    let a := periodicDyadicScale j
    have ha : 0 < a := periodicDyadicScale_pos j
    have hFreq (n : WaveVector) (hn : n ∈ periodicIntermediateDyadicModes L U j) :
        frequencyMagnitude n ≤ 4 * a := by
      have hF := (mem_periodicIntermediateDyadicModes.mp hn).2.2.2.le
      exact hF.trans (mul_le_mul_of_nonneg_right (by norm_num) ha.le)
    exact (hBernstein hw (periodicIntermediateDyadicModes L U j)
      (neg_mem_periodicIntermediateDyadicModes L U j) ha (mul_nonneg hc.le ha.le)
      hFreq (hCap j hj) x).trans_eq (by ring)
  have hCoeff : D * c = κ / 8 := by
    dsimp only [c]
    field_simp [hD.ne']
  have hDifference :
      ‖fderiv ℝ (periodicLowFrequencyVelocity U w) x - fderiv ℝ (periodicLowFrequencyVelocity L w) x‖
        ≤ (κ / 2) * root ^ 2 := by
    rw [fderiv_periodicLowFrequencyVelocity_sub_eq_intermediate_sum hLU.le J hPartition w x]
    calc
      _ ≤ ∑ j ∈ J, ‖fderiv ℝ (v j) x‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ J, (D * c) * periodicDyadicScale j ^ 2 := Finset.sum_le_sum fun j hj => hDeriv j hj
      _ ≤ (D * c) * (4 * U ^ 2) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hSq (mul_nonneg hD.le hc.le)
      _ = (κ / 2) * U ^ 2 := by rw [hCoeff]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hU.le hUR 2) (half_pos hκ).le
  have htotal := (norm_le_norm_sub_add (fderiv ℝ (periodicLowFrequencyVelocity U w) x)
    (fderiv ℝ (periodicLowFrequencyVelocity L w) x)).trans (add_le_add hDifference hLow)
  have hpos : 0 < κ * root ^ 2 := mul_pos hκ (sq_pos_of_pos hRoot)
  linarith only [hHigh, htotal, hpos]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3600000 in
/-- The low-strain alternative at large roots produces an actual critical
    intermediate band, its earlier first amplitude crossing, and the
    localized annular core centered at that crossing. -/
theorem SolvesOn.exists_intermediatePointCore_at_firstHit_of_rootStrain
    {T ν r κ : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hr : r ∈ Ico 0 T) (hκ : 0 < κ) :
    ∃ c > (0 : ℝ), ∃ Λ ≥ (1 : ℝ), ∃ D > (0 : ℝ), ∃ χ : V → ℝ,
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ y, |χ y| ≤ 1) ∧
      ∃ m > (0 : ℝ),
      ∀ root ≥ Λ, ∀ U : ℝ, let L := root ^ (5 / 9 : ℝ)
      L < U → U ≤ root → ∀ t ∈ Ico r T, ∀ x : Space,
      κ * root ^ 2 ≤ ‖fderiv ℝ (periodicLowFrequencyVelocity U (fun y => u (y, t))) x‖ →
      ∀ corner : Space,
      ∃ j : ℤ, 0 ≤ j ∧ L / 2 ≤ periodicDyadicScale j ∧ periodicDyadicScale j ≤ U ∧
        let a := periodicDyadicScale j
        let S := periodicIntermediateDyadicModes L U j
        let v (τ : ℝ) := periodicTerminalAnnularVelocity S (fun y => u (y, τ))
        ∃ q ∈ Ioo r t, ∃ center ∈ periodicCell corner,
          ‖v q center‖ = c * a ∧ (∀ y, ‖v q y‖ ≤ c * a) ∧
          (∀ τ ∈ Ico r q, ∀ y, ‖v τ y‖ < c * a) ∧
          c ^ 5 / (4 * (D * c) ^ 3 * a) ≤
            (∫ y in Metric.closedBall center (c / (2 * (D * c)) / a), squaredSpeed (v q y)) ∧
          ∃ W : Packet, (∀ᵐ y ∂(volume : Measure V), W y =
            complexAffineVelocity (χ y • (a⁻¹ • v q (center + a⁻¹ • chart y)))) ∧ m ≤ ‖W‖ ^ 2 := by
  obtain ⟨c₀, hc₀, hStrain⟩ := exists_intermediateAnnular_criticalPoint_of_strain_gap hκ
  let c := c₀ / 2
  have hc : 0 < c := half_pos hc₀
  obtain ⟨Λcore, hΛcore, D, hD, χ, hχ, hcχ, hχ₁, m, hm, hCore⟩ :=
    hu.exists_periodicTerminalAnnular_pointCore_at_firstHit hr hc
  obtain ⟨Λlow, hΛlow, hLow⟩ := hu.exists_recurrent_lowFrequency_affine_reset_scale_mul
    (θ := 5 / 9) (R := 0) (κ := 1) hν hr (by norm_num) (by norm_num) zero_lt_one (by positivity : 0 < κ / 4)
  have hPower := tendsto_rpow_atTop (show (0 : ℝ) < 5 / 9 by norm_num)
  obtain ⟨Λrate, hΛrate⟩ := eventually_atTop.mp (tendsto_atTop.1 hPower (2 * Λcore))
  let Λ := max Λlow Λrate
  refine ⟨c, hc, Λ, hΛlow.trans (le_max_left _ _), D, hD, χ, hχ, hcχ, hχ₁, m, hm, ?_⟩
  intro root hRoot U L hLU hUR t ht x hHit corner
  have hRoot₁ : 1 ≤ root := hΛlow.trans ((le_max_left _ _).trans hRoot)
  have ht' : t ∈ Ico 0 T := ⟨hr.1.trans ht.1, ht.2⟩
  have hL : 1 ≤ L := Real.one_le_rpow hRoot₁ (by norm_num)
  have hSmall : ‖fderiv ℝ (periodicLowFrequencyVelocity L (fun y => u (y, t))) x‖ ≤ (κ / 4) * root ^ 2 := by
    simpa only [one_mul] using ((hLow root ((le_max_left Λlow Λrate).trans hRoot)).2 t ht' x).2.1
  obtain ⟨j, hj, hjlo, hjhi, hSeen⟩ :=
    hStrain (hu.smoothPeriodicSolenoidal_slice ht') hL hLU hUR x hSmall hHit
  let a := periodicDyadicScale j
  let S := periodicIntermediateDyadicModes L U j
  let v (τ : ℝ) := periodicTerminalAnnularVelocity S (fun y => u (y, τ))
  have ha : Λcore ≤ a := ((le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    ((mul_comm Λcore 2).le.trans (hΛrate root ((le_max_right Λlow Λrate).trans hRoot)))).trans hjlo
  have hFreq (k : WaveVector) (hk : k ∈ S) : frequencyMagnitude k ≤ 4 * a :=
    ((mem_periodicIntermediateDyadicModes.mp hk).2.2.2.le).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (periodicDyadicScale_pos j).le)
  obtain ⟨y, hY⟩ := hSeen
  have hAtTerminal : c * a < ‖v t y‖ :=
    (mul_lt_mul_of_pos_right (half_lt_self hc₀) (periodicDyadicScale_pos j)).trans_le hY
  obtain ⟨q, hq, center, hcenter, hCrossing, hCap, hStrict, hMass, hPacket⟩ :=
    hCore a ha S (neg_mem_periodicIntermediateDyadicModes L U j) hFreq corner ht.1 ht.2
      ⟨y, hAtTerminal.le⟩
  have hEarlier : q < t := lt_of_le_of_ne hq.2 (fun he => hAtTerminal.not_ge (he ▸ hCap y))
  exact ⟨j, hj, hjlo, hjhi, q, ⟨hq.1, hEarlier⟩, center, hcenter, hCrossing, hCap, hStrict, hMass, hPacket⟩

#print axioms exists_intermediateAnnular_criticalPoint_of_strain_gap
#print axioms SolvesOn.exists_intermediatePointCore_at_firstHit_of_rootStrain

end NavierStokes
