import PeriodicConvectionKernel

namespace NavierStokes

private theorem scaledSeparations_le_periodicConvectionPhaseDistance
    {k₀ k₁ k₂ : ℤ} (z₀ z₁ z₂ : PacketTorus × WaveVector) :
    let R₀ := periodicDyadicScale k₀
    let R₁ := periodicDyadicScale k₁
    let R₂ := periodicDyadicScale k₂
    let D := periodicDyadicConvectionPhaseDistance k₀ k₁ k₂ z₀ z₁ z₂
    min R₀ R₁ * ‖z₁.1 - z₀.1‖ ≤ D ∧
      min R₁ R₂ * ‖z₂.1 - z₁.1‖ ≤ D ∧ min R₀ R₂ * ‖z₂.1 - z₀.1‖ ≤ D := by
  intro R₀ R₁ R₂ D
  have hR₀ : 0 < R₀ := periodicDyadicScale_pos k₀
  have hR₁ : 0 < R₁ := periodicDyadicScale_pos k₁
  have hR₂ : 0 < R₂ := periodicDyadicScale_pos k₂
  let x := min R₀ R₁ * ‖z₁.1 - z₀.1‖
  let y := min R₁ R₂ * ‖z₂.1 - z₁.1‖
  let z := min R₀ R₂ * ‖z₂.1 - z₀.1‖
  let f := frequencyMagnitude (z₂.2 - z₀.2 - z₁.2) / max R₀ (max R₁ R₂) +
    frequencyMagnitude z₀.2 / R₀ + frequencyMagnitude z₁.2 / R₁ + frequencyMagnitude z₂.2 / R₂
  have hx : 0 ≤ x := mul_nonneg (le_min hR₀.le hR₁.le) (norm_nonneg _)
  have hy : 0 ≤ y := mul_nonneg (le_min hR₁.le hR₂.le) (norm_nonneg _)
  have hz : 0 ≤ z := mul_nonneg (le_min hR₀.le hR₂.le) (norm_nonneg _)
  have hf : 0 ≤ f := add_nonneg (add_nonneg (add_nonneg
    (div_nonneg (frequencyMagnitude_nonneg _) (hR₀.le.trans (le_max_left _ _)))
    (div_nonneg (frequencyMagnitude_nonneg _) hR₀.le)) (div_nonneg (frequencyMagnitude_nonneg _) hR₁.le))
    (div_nonneg (frequencyMagnitude_nonneg _) hR₂.le)
  change x ≤ x + y + z + f ∧ y ≤ x + y + z + f ∧ z ≤ x + y + z + f
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Two comparable input shells in a near triple have nearby centers,
    with no lower bound on the output shell needed. -/
theorem norm_sub_input_centers_lt_of_nearTriple
    {k₀ k₁ k₂ : ℤ} {floor L : ℝ} (hfloor : 0 < floor)
    (h₀ : floor ≤ periodicDyadicScale k₀) (h₁ : floor ≤ periodicDyadicScale k₁)
    (z₀ z₁ z₂ : PacketTorus × WaveVector)
    (hnear : periodicDyadicConvectionPhaseDistance k₀ k₁ k₂ z₀ z₁ z₂ < L) :
    ‖z₁.1 - z₀.1‖ < L / floor := by
  have h := (scaledSeparations_le_periodicConvectionPhaseDistance
    (k₀ := k₀) (k₁ := k₁) (k₂ := k₂) z₀ z₁ z₂).1
  rw [lt_div_iff₀ hfloor, mul_comm]
  exact (mul_le_mul_of_nonneg_right (le_min h₀ h₁) (norm_nonneg _)).trans_lt (h.trans_lt hnear)

/-- If the output shell is also above the common floor, the near selector
    localizes both input centers to the enlarged collar of its output center. -/
theorem norm_sub_input_centers_from_anchor_lt_of_nearTriple
    {k₀ k₁ k₂ : ℤ} {floor L radius : ℝ} (hfloor : 0 < floor)
    (h₀ : floor ≤ periodicDyadicScale k₀) (h₁ : floor ≤ periodicDyadicScale k₁)
    (h₂ : floor ≤ periodicDyadicScale k₂)
    (z₀ z₁ z₂ : PacketTorus × WaveVector) (anchor : PacketTorus)
    (hnear : periodicDyadicConvectionPhaseDistance k₀ k₁ k₂ z₀ z₁ z₂ < L)
    (hanchor : ‖z₂.1 - anchor‖ ≤ radius) :
    ‖z₀.1 - anchor‖ < radius + L / floor ∧ ‖z₁.1 - anchor‖ < radius + L / floor := by
  have h := (scaledSeparations_le_periodicConvectionPhaseDistance
    (k₀ := k₀) (k₁ := k₁) (k₂ := k₂) z₀ z₁ z₂).2
  have h₀₂ : ‖z₀.1 - z₂.1‖ < L / floor := by
    rw [norm_sub_rev z₀.1 z₂.1, lt_div_iff₀ hfloor, mul_comm]
    exact (mul_le_mul_of_nonneg_right (le_min h₀ h₂) (norm_nonneg _)).trans_lt (h.2.trans_lt hnear)
  have h₁₂ : ‖z₁.1 - z₂.1‖ < L / floor := by
    rw [norm_sub_rev z₁.1 z₂.1, lt_div_iff₀ hfloor, mul_comm]
    exact (mul_le_mul_of_nonneg_right (le_min h₁ h₂) (norm_nonneg _)).trans_lt (h.1.trans_lt hnear)
  constructor
  · exact (norm_sub_le_norm_sub_add_norm_sub z₀.1 z₂.1 anchor).trans_lt
      ((add_lt_add_of_lt_of_le h₀₂ hanchor).trans_eq (add_comm _ _))
  · exact (norm_sub_le_norm_sub_add_norm_sub z₁.1 z₂.1 anchor).trans_lt
      ((add_lt_add_of_lt_of_le h₁₂ hanchor).trans_eq (add_comm _ _))

#print axioms norm_sub_input_centers_lt_of_nearTriple
#print axioms norm_sub_input_centers_from_anchor_lt_of_nearTriple

end NavierStokes
