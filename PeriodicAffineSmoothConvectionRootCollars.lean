import PeriodicAffineReceiverRootAnchor
import PeriodicDiscreteWeightedConvectionCollar

namespace NavierStokes

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize

private theorem mul_inv_shell_le_inv_relative_scale {scale c R : ℝ}
    (hScale : 0 < scale) (hc : 0 < c) (hR : c * scale ≤ R) :
    scale * R⁻¹ ≤ c⁻¹ := by
  rw [← div_eq_mul_inv]
  exact (div_le_div_of_nonneg_left hScale.le (mul_pos hc hScale) hR).trans_eq (by
    field_simp [hc.ne', hScale.ne'])

/-- A pairwise phase collar fits into a single root neighborhood for
    input and output shells with proportional lower scales. -/
theorem periodicDiscreteConvectionInputCollar_subset_rootNear
    {scale c₀ c₂ ρ Lanchor Lphase : ℝ} (hScale : 0 < scale) (hc₀ : 0 < c₀) (hc₂ : 0 < c₂)
    (hL : 0 ≤ Lphase) (center : Space) (A J : Finset GridPhase) {z : GridPhase}
    (hz : z ∈ A \ periodicReceiverRootFarLabels scale ρ Lanchor center A)
    (hzScale : c₂ * scale ≤ periodicDyadicScale z.1)
    (hJ : ∀ x ∈ J, c₀ * scale ≤ periodicDyadicScale x.1) :
    periodicDiscreteConvectionInputCollar Lphase z J ⊆
      J \ periodicReceiverRootFarLabels scale ρ (Lanchor + Lphase * (c₀⁻¹ + c₂⁻¹)) center J := by
  intro x hx
  have hzA := Finset.mem_sdiff.mp hz
  have hxJ := Finset.mem_filter.mp hx
  let a := periodicPacketGridPoint x.2.1
  let b := periodicPacketGridPoint z.2.1
  let y := torusPoint center
  have hAnchor : scale * ‖b - y‖ < ρ + Lanchor := by
    exact lt_of_not_ge fun h => hzA.2 (Finset.mem_filter.mpr ⟨hzA.1, h⟩)
  have hPair : ‖a - b‖ ≤ Lphase *
      ((periodicDyadicScale x.1)⁻¹ + (periodicDyadicScale z.1)⁻¹) := hxJ.2
  have hxScale := mul_inv_shell_le_inv_relative_scale hScale hc₀ (hJ x hxJ.1)
  have hOutScale := mul_inv_shell_le_inv_relative_scale hScale hc₂ hzScale
  have hDist : scale * ‖a - b‖ ≤ Lphase * (c₀⁻¹ + c₂⁻¹) := by
    calc
      _ ≤ scale * (Lphase * ((periodicDyadicScale x.1)⁻¹ + (periodicDyadicScale z.1)⁻¹)) :=
        mul_le_mul_of_nonneg_left hPair hScale.le
      _ = Lphase * (scale * (periodicDyadicScale x.1)⁻¹ + scale * (periodicDyadicScale z.1)⁻¹) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hxScale hOutScale) hL
  have hTriangle : ‖a - y‖ ≤ ‖a - b‖ + ‖b - y‖ := by
    rw [show a - y = (a - b) + (b - y) by abel]
    exact norm_add_le _ _
  have hInside : scale * ‖a - y‖ < ρ + (Lanchor + Lphase * (c₀⁻¹ + c₂⁻¹)) := by
    have h := mul_le_mul_of_nonneg_left hTriangle hScale.le
    rw [mul_add] at h
    linarith only [h, hDist, hAnchor]
  exact Finset.mem_sdiff.mpr ⟨hxJ.1, fun h => not_le.mpr hInside (Finset.mem_filter.mp h).2⟩

end NavierStokes
