import PeriodicRecurrentFourierChain

open Filter
open scoped Topology

namespace NavierStokes

/-- The finite set of frequencies admitted as initial annular seed
    modes at a recurrent root. -/
noncomputable def recurrentAnnularSeedEnvelope (R a : ℝ) : Finset WaveVector :=
  (annularCutoffModes (768 * (R * a))).filter fun k =>
    a ^ (5 / 9 : ℝ) < frequencyMagnitude k ∧ frequencyMagnitude k < 768 * (R * a)

theorem recurrentAnnularSeedEnvelope_guards (R a : ℝ) {k : WaveVector}
    (hk : k ∈ recurrentAnnularSeedEnvelope R a) :
    a ^ (5 / 9 : ℝ) < frequencyMagnitude k ∧ frequencyMagnitude k < 768 * (R * a) :=
  (Finset.mem_filter.mp hk).2

theorem mem_recurrentAnnularSeedEnvelope {R a : ℝ} (ha : 0 ≤ a) {k : WaveVector} :
    k ∈ recurrentAnnularSeedEnvelope R a ↔
      a ^ (5 / 9 : ℝ) < frequencyMagnitude k ∧ frequencyMagnitude k < 768 * (R * a) := by
  refine ⟨recurrentAnnularSeedEnvelope_guards R a, fun h => ?_⟩
  have hk : k ≠ 0 := by
    intro hzero
    have hlo := h.1
    rw [hzero, show frequencyMagnitude 0 = 0 from by simp [frequencyMagnitude, waveLengthSq]] at hlo
    exact (not_lt_of_ge (Real.rpow_nonneg ha _)) hlo
  exact Finset.mem_filter.mpr ⟨mem_annularCutoffModes.mpr ⟨hk, h.2.le⟩, h⟩

theorem neg_mem_recurrentAnnularSeedEnvelope (R a : ℝ) (k : WaveVector) :
    -k ∈ recurrentAnnularSeedEnvelope R a ↔ k ∈ recurrentAnnularSeedEnvelope R a := by
  simp only [recurrentAnnularSeedEnvelope, Finset.mem_filter, mem_annularCutoffModes,
    neg_ne_zero, frequencyMagnitude_neg]

/-- The exact lower collar and the finite upper cutoff keep the
    symmetry of a physical Fourier annulus. -/
theorem neg_mem_annularCutoffModes_filter_lower (lo hi : ℝ) (k : WaveVector) :
    -k ∈ (annularCutoffModes hi).filter (fun n => lo ≤ frequencyMagnitude n) ↔
      k ∈ (annularCutoffModes hi).filter (fun n => lo ≤ frequencyMagnitude n) := by
  simp only [Finset.mem_filter, mem_annularCutoffModes, neg_ne_zero, frequencyMagnitude_neg]

/-- One seed envelope contains every annular section with the fixed
    relative edges, and contains its exact low-interaction collar for
    every comparable affine scale. -/
theorem exists_recurrentAnnularSeedEnvelope_contains_annulus_and_collar
    {R lo hi ratio γ : ℝ} (hlo : 0 < lo) (hhi : hi < 768 * R) (hRatio : 0 < ratio)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ∃ Λ ≥ (1 : ℝ), ∀ a ≥ Λ,
      (∀ O : Finset WaveVector, (∀ k ∈ O, lo * a ≤ frequencyMagnitude k ∧ frequencyMagnitude k ≤ hi * a) →
        O ⊆ recurrentAnnularSeedEnvelope R a) ∧
      ∀ {scale ρ upper : ℝ}, 0 ≤ scale → scale ≤ ratio * a → lo * a ≤ ρ → upper ≤ hi * a →
        scale ^ γ < ρ ∧
        (annularCutoffModes (upper + scale ^ γ)).filter (fun k => ρ - scale ^ γ ≤ frequencyMagnitude k) ⊆
          recurrentAnnularSeedEnvelope R a := by
  let ε := min (lo / 2) (768 * R - hi)
  have hε : 0 < ε := lt_min (half_pos hlo) (sub_pos.mpr hhi)
  have hFloorLimit : Tendsto (fun a : ℝ => a ^ ((5 / 9 : ℝ) - 1)) atTop (𝓝 0) := by
    rw [show (5 / 9 : ℝ) - 1 = -(4 / 9 : ℝ) by norm_num]
    exact tendsto_rpow_neg_atTop (by norm_num)
  have hWidthLimit : Tendsto (fun a : ℝ => ratio ^ γ * a ^ (γ - 1)) atTop (𝓝 0) := by
    rw [show γ - 1 = -(1 - γ) by ring]
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (sub_pos.mpr hγ₁)).const_mul (ratio ^ γ)
  have hFloorSmall : ∀ᶠ a in atTop, a ^ ((5 / 9 : ℝ) - 1) < lo / 2 :=
    (tendsto_order.mp hFloorLimit).2 _ (half_pos hlo)
  have hWidthSmall : ∀ᶠ a in atTop, ratio ^ γ * a ^ (γ - 1) < ε :=
    (tendsto_order.mp hWidthLimit).2 _ hε
  obtain ⟨Λ₀, hΛ₀⟩ := eventually_atTop.mp (hFloorSmall.and hWidthSmall)
  refine ⟨max 1 Λ₀, le_max_left _ _, ?_⟩
  intro a hLarge
  obtain ⟨hFloorSmall, hWidthSmall⟩ := hΛ₀ a ((le_max_right _ _).trans hLarge)
  have ha : 0 < a := zero_lt_one.trans_le ((le_max_left _ _).trans hLarge)
  have hPow (e : ℝ) : a ^ e = a ^ (e - 1) * a := by
    calc
      _ = a ^ (e - 1 + 1) := by rw [sub_add_cancel]
      _ = a ^ (e - 1) * a ^ (1 : ℝ) := Real.rpow_add ha _ _
      _ = _ := by rw [Real.rpow_one]
  have hFloor : a ^ (5 / 9 : ℝ) < (lo / 2) * a := by
    rw [hPow (5 / 9)]
    exact mul_lt_mul_of_pos_right hFloorSmall ha
  have hLower : (lo / 2) * a ≤ lo * a := mul_le_mul_of_nonneg_right (half_le_self hlo.le) ha.le
  have hUpper : hi * a < 768 * (R * a) :=
    (mul_lt_mul_of_pos_right hhi ha).trans_eq (mul_assoc _ _ _)
  refine ⟨fun O hO k hk => (mem_recurrentAnnularSeedEnvelope ha.le).mpr
    ⟨(hFloor.trans_le hLower).trans_le (hO k hk).1, (hO k hk).2.trans_lt hUpper⟩, ?_⟩
  intro scale ρ upper hScale hCompare hρ hU
  have hWidth : scale ^ γ < ε * a := by
    calc
      _ ≤ (ratio * a) ^ γ := Real.rpow_le_rpow hScale hCompare hγ₀
      _ = ratio ^ γ * a ^ γ := Real.mul_rpow hRatio.le ha.le
      _ = (ratio ^ γ * a ^ (γ - 1)) * a := by rw [hPow γ, mul_assoc]
      _ < _ := mul_lt_mul_of_pos_right hWidthSmall ha
  have hWidthLo : scale ^ γ < (lo / 2) * a :=
    hWidth.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) ha.le)
  have hWidthHi : scale ^ γ < (768 * R - hi) * a :=
    hWidth.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) ha.le)
  have hCollarLo : (lo / 2) * a < ρ - scale ^ γ := by
    linarith only [hρ, hWidthLo]
  have hCollarHi : upper + scale ^ γ < 768 * (R * a) := by
    calc
      _ < hi * a + (768 * R - hi) * a := add_lt_add_of_le_of_lt hU hWidthHi
      _ = _ := by ring
  refine ⟨(hWidthLo.trans_le hLower).trans_le hρ, ?_⟩
  intro k hk
  obtain ⟨hk, hLo⟩ := Finset.mem_filter.mp hk
  exact (mem_recurrentAnnularSeedEnvelope ha.le).mpr
    ⟨(hFloor.trans hCollarLo).trans_le hLo, (mem_annularCutoffModes.mp hk).2.trans_lt hCollarHi⟩

/-- Run the same chronological Fourier-chain retests with the fixed
    symmetric guard envelope in each recurrent seed section. -/
theorem FiniteTerminalTime.exists_chronological_fourierFrontier_seedEnvelope_retest_alternative
    {T ν R : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hT : FiniteTerminalTime ν u₀ T) (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀) (hmean : spatialMean u₀ = 0)
    (hR : 1 < R) (basePoint : Space) :
    hu.FourierFrontierRetestAlternative (R := R) basePoint (fun a D => D ∪ recurrentAnnularSeedEnvelope R a) :=
  hT.exists_chronological_fourierFrontier_annular_retest_alternative hu hν hu₀ hmean hR basePoint
    (recurrentAnnularSeedEnvelope R) (fun a _ _ hk => recurrentAnnularSeedEnvelope_guards R a hk)

#print axioms neg_mem_recurrentAnnularSeedEnvelope
#print axioms neg_mem_annularCutoffModes_filter_lower
#print axioms exists_recurrentAnnularSeedEnvelope_contains_annulus_and_collar
#print axioms FiniteTerminalTime.exists_chronological_fourierFrontier_seedEnvelope_retest_alternative

end NavierStokes
