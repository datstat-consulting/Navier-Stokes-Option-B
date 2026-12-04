import PeriodicHighInputConvection

open MeasureTheory Set
open scoped ENNReal

namespace NavierStokes

local notation "PacketTriple" => (PacketTorus × WaveVector) × (PacketTorus × WaveVector) × (PacketTorus × WaveVector)

/-- Outside the chosen phase distance the signed triple has polynomial
    decay, with the scale factor on the output band. -/
theorem norm_periodicDyadicSelectedConvectionForm_tail_le_output_scale (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (k : Fin 3 → ℤ), (∀ i, 0 ≤ k i) → ∀ (e : Fin 3 → ComplexVelocity)
      (F : Fin 3 → PeriodicPhaseL2) {L : ℝ}, 0 ≤ L →
      ∀ (w : PacketTriple → ℂ), (∀ z, ‖w z‖ ≤ 1) →
      (∀ z, periodicDyadicConvectionPhaseDistance (k 0) (k 1) (k 2) z.1 z.2.1 z.2.2 < L → w z = 0) →
      let R := periodicDyadicScale (k 2)
      ‖periodicDyadicSelectedConvectionForm k e F w‖ ≤
        (C / (1 + L) ^ m) * (R ^ 2 * Real.sqrt R) *
          (‖e 0‖ * ‖e 1‖ * ‖e 2‖) * (‖F 0‖ * ‖F 1‖ * ‖F 2‖) := by
  obtain ⟨C, hC, h⟩ := enorm_integral_periodicDyadicConvection_selected_le m
  refine ⟨C, hC, ?_⟩
  intro k hk e F L hL w hw htail R
  have hbound := h k hk e F hL w hw htail
  have hW := periodicDyadicConvectionSliceWeight_le_output k e
  have hcoef : 0 ≤ C * periodicDyadicConvectionSliceWeight k e / (1 + L) ^ m :=
    div_nonneg (mul_nonneg hC (periodicDyadicConvectionSliceWeight_nonneg k e)) (by positivity)
  have hreal : ‖periodicDyadicSelectedConvectionForm k e F w‖ ≤
      (C * periodicDyadicConvectionSliceWeight k e / (1 + L) ^ m) *
        (‖F 0‖ * ‖F 1‖ * ‖F 2‖) := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ofReal_norm, ENNReal.ofReal_mul hcoef,
      ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _)), ENNReal.ofReal_mul (norm_nonneg _)]
    simp only [ofReal_norm]
    exact hbound
  have hW' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hW hC)
    (show 0 ≤ (1 + L) ^ m by positivity)
  have hcap := mul_le_mul_of_nonneg_right hW' (by positivity : 0 ≤ ‖F 0‖ * ‖F 1‖ * ‖F 2‖)
  refine hreal.trans (hcap.trans_eq ?_)
  change C * (R ^ 2 * Real.sqrt R * (‖e 0‖ * ‖e 1‖ * ‖e 2‖)) / (1 + L) ^ m *
    (‖F 0‖ * ‖F 1‖ * ‖F 2‖) = _
  ring

/-- Removing the off-collar part preserves the signed near work up to the
    scale-sensitive tail bound. -/
theorem norm_sub_periodicDyadicSelectedConvectionForm_near_le_output_scale (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (k : Fin 3 → ℤ), (∀ i, 0 ≤ k i) → ∀ (e : Fin 3 → ComplexVelocity)
      (F : Fin 3 → PeriodicPhaseL2) {L : ℝ}, 0 ≤ L →
      ∀ (w : PacketTriple → ℂ), Measurable w → (∀ z, ‖w z‖ ≤ 1) →
      let R := periodicDyadicScale (k 2)
      let near := {z : PacketTriple | periodicDyadicConvectionPhaseDistance
        (k 0) (k 1) (k 2) z.1 z.2.1 z.2.2 < L}
      ‖periodicDyadicSelectedConvectionForm k e F w -
        periodicDyadicSelectedConvectionForm k e F (near.indicator w)‖ ≤
        (C / (1 + L) ^ m) * (R ^ 2 * Real.sqrt R) *
          (‖e 0‖ * ‖e 1‖ * ‖e 2‖) * (‖F 0‖ * ‖F 1‖ * ‖F 2‖) := by
  classical
  obtain ⟨C, hC, hbound⟩ := norm_periodicDyadicSelectedConvectionForm_tail_le_output_scale m
  refine ⟨C, hC, ?_⟩
  intro k hk e F L hL w hw hw₁ R near
  let far := {z : PacketTriple | L ≤ periodicDyadicConvectionPhaseDistance
    (k 0) (k 1) (k 2) z.1 z.2.1 z.2.2}
  have hNear : farᶜ = near := by
    ext z
    simp [far, near, not_le]
  have hsplit := periodicDyadicSelectedConvectionForm_eq_region_add_compl k e F w hw hw₁ far
    (measurableSet_periodicDyadicConvectionPhaseTail k L)
  rw [hNear] at hsplit
  rw [hsplit, add_sub_cancel_right]
  refine hbound k hk e F hL (far.indicator w) (fun z => ?_) (fun z hz => ?_)
  · by_cases hz : z ∈ far <;> simp [hz, hw₁ z]
  · have hnot : z ∉ far := not_le_of_gt hz
    exact Set.indicator_of_notMem hnot _

end NavierStokes
