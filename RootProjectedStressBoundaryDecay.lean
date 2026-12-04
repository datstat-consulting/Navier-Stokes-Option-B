import RootForcePacketSplitBound
import RootStressForceLowModes

open Filter MeasureTheory Set
open scoped FourierTransform

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2

private theorem norm_rootParabolicForcePacket_decay_of_low
    {s q : ℝ} (hs : 0 ≤ s) (hq : 1 ≤ q)
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) (b : V)
    {M : ℝ} (hM : ‖A.symm.toContinuousLinearMap‖ ≤ M) (D : C³ →L[ℂ] C³) (u : Packet)
    (B : ℝ)
    (hlo : let r := (Real.sqrt q)⁻¹
      let hB : MeasurableSet (Metric.ball (0 : V) r) := Metric.isOpen_ball.measurableSet
      ‖cutoffL2 hB (negativeBesselSnapshot s hs u)‖ ≤ B * r ^ (5 / 2 : ℝ)) :
    ‖negativeBesselSnapshot s hs
        (rootParabolicForcePacket q (zero_lt_one.trans_le hq) A hdet b D u)‖ ≤
      (‖D‖ * (max 1 M ^ (2 : ℕ)) ^ (s / 2)) * q ^ (3 / 2 : ℝ) *
        (q ^ (-(5 / 4) : ℝ) * B +
          2 ^ (s / 2 : ℝ) * q ^ (-(s / 2)) * ‖negativeBesselSnapshot s hs u‖) := by
  let r := (Real.sqrt q)⁻¹
  let hB : MeasurableSet (Metric.ball (0 : V) r) := Metric.isOpen_ball.measurableSet
  let z := negativeBesselSnapshot s hs u
  have hq' : 0 < q := zero_lt_one.trans_le hq
  have hr : 0 < r := inv_pos.mpr (Real.sqrt_pos.2 hq')
  have hrSq : (r ^ 2)⁻¹ = q := by
    dsimp only [r]
    rw [inv_pow, Real.sq_sqrt hq'.le, inv_inv]
  have hrPow : r ^ (5 / 2 : ℝ) = q ^ (-(5 / 4) : ℝ) := by
    dsimp only [r]
    rw [Real.inv_rpow (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hq'.le, ← Real.rpow_neg hq'.le]
    norm_num
  have hcut : (1 + (r ^ 2)⁻¹) ^ (s / 2) ≤ 2 ^ (s / 2) * q ^ (s / 2) := by
    rw [hrSq]
    exact (Real.rpow_le_rpow (by positivity) (show 1 + q ≤ 2 * q by linarith)
      (by positivity)).trans_eq (Real.mul_rpow (by norm_num) hq'.le)
  have hLow : q ^ (3 / 2 : ℝ) * ‖cutoffL2 hB z‖ ≤
      q ^ (3 / 2 : ℝ) * (q ^ (-(5 / 4) : ℝ) * B) := by
    change ‖cutoffL2 hB z‖ ≤ B * r ^ (5 / 2 : ℝ) at hlo
    rw [hrPow, mul_comm B] at hlo
    exact mul_le_mul_of_nonneg_left hlo (by positivity)
  have hHigh : q ^ (3 / 2 - s : ℝ) * (1 + (r ^ 2)⁻¹) ^ (s / 2) *
        ‖cutoffL2 hB.compl z‖ ≤
      q ^ (3 / 2 : ℝ) * (2 ^ (s / 2 : ℝ) * q ^ (-(s / 2)) * ‖z‖) := by
    calc
      _ ≤ (q ^ (3 / 2 - s : ℝ) * (2 ^ (s / 2 : ℝ) * q ^ (s / 2))) * ‖z‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hcut (by positivity)) (norm_cutoffL2_le _ _)
          (norm_nonneg _) (by positivity)
      _ = (2 ^ (s / 2 : ℝ) * q ^ (3 / 2 - s + s / 2 : ℝ)) * ‖z‖ := by
        rw [Real.rpow_add hq']
        ring
      _ = _ := by
        rw [show 3 / 2 - s + s / 2 = 3 / 2 + -(s / 2) by ring, Real.rpow_add hq']
        ring
  have hsplit := norm_negativeBesselSnapshot_rootParabolicForcePacket_split hs hr hq A hdet b hM D u
  change _ ≤ (‖D‖ * (max 1 M ^ (2 : ℕ)) ^ (s / 2)) *
    (q ^ (3 / 2 : ℝ) * ‖cutoffL2 hB z‖ +
      q ^ (3 / 2 - s : ℝ) * (1 + (r ^ 2)⁻¹) ^ (s / 2) * ‖cutoffL2 hB.compl z‖) at hsplit
  refine hsplit.trans ((mul_le_mul_of_nonneg_left (add_le_add hLow hHigh) (by positivity)).trans_eq ?_)
  ring

/-- Pointwise domination by the projected stress coordinate gives the
    low-frequency bound for the supplied force. The high-frequency term
    retains the supplied force's own negative coordinate. -/
theorem norm_rootParabolicForcePacket_decay_of_dominated_projected_stress
    {s q : ℝ} (hs : 1 ≤ s) (hq : 1 ≤ q)
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) (b : V)
    {M : ℝ} (hM : ‖A.symm.toContinuousLinearMap‖ ≤ M) (D : C³ →L[ℂ] C³)
    (G : C³ ≃L[ℂ] C³) (S : Lp ComplexPressureStress 1 vol) (T : Lp ComplexPressureStress 2 vol)
    (hST : (S : V → ComplexPressureStress) =ᵐ[vol] (T : V → ComplexPressureStress))
    (u : Packet)
    (hu : ∀ᵐ ξ ∂vol, ‖negativeBesselSnapshot s (zero_le_one.trans hs) u ξ‖ ≤
      ‖affineBesselStressDivergence G s hs T ξ‖) :
    let C := (‖G.symm.toContinuousLinearMap‖ * ‖G.toContinuousLinearMap‖) *
      (3 * ((2 * Real.pi) * Real.sqrt (4 * Real.pi / 3)))
    let z := negativeBesselSnapshot s (zero_le_one.trans hs) u
    ‖negativeBesselSnapshot s (zero_le_one.trans hs)
        (rootParabolicForcePacket q (zero_lt_one.trans_le hq) A hdet b D u)‖ ≤
      (‖D‖ * (max 1 M ^ (2 : ℕ)) ^ (s / 2)) * q ^ (3 / 2 : ℝ) *
        (q ^ (-(5 / 4) : ℝ) * (C * ‖S‖) + 2 ^ (s / 2 : ℝ) * q ^ (-(s / 2)) * ‖z‖) := by
  intro C z
  let r := (Real.sqrt q)⁻¹
  let hB : MeasurableSet (Metric.ball (0 : V) r) := Metric.isOpen_ball.measurableSet
  let w := affineBesselStressDivergence G s hs T
  have hr : 0 < r := inv_pos.mpr (Real.sqrt_pos.2 (zero_lt_one.trans_le hq))
  have hrestrict : ‖cutoffL2 hB z‖ ≤ ‖cutoffL2 hB w‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [ae_cutoffL2_eq hB z, ae_cutoffL2_eq hB w, hu] with ξ hz hw hdom
    rw [hz, hw]
    by_cases hξ : ξ ∈ Metric.ball (0 : V) r
    · simpa only [indicator_of_mem hξ] using hdom
    · rw [indicator_of_notMem hξ, indicator_of_notMem hξ]
  have hlow : ‖cutoffL2 hB z‖ ≤ C * r ^ (5 / 2 : ℝ) * ‖S‖ :=
    hrestrict.trans (norm_cutoffL2_affineBesselStressDivergence_low hs hr.le G S T hST)
  refine norm_rootParabolicForcePacket_decay_of_low (zero_le_one.trans hs) hq A hdet b hM D u (C * ‖S‖) ?_
  change ‖cutoffL2 hB z‖ ≤ (C * ‖S‖) * r ^ (5 / 2 : ℝ)
  exact hlow.trans_eq (by ring)

/-- Restricting the projected stress coordinate to a compact Fourier
    set gives the pointwise domination used in the boundary estimate. -/
theorem norm_rootParabolicForcePacket_decay_of_banded_projected_stress
    {s q : ℝ} (hs : 1 ≤ s) (hq : 1 ≤ q) {K : Set V} (hK : IsCompact K)
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) (b : V)
    {M : ℝ} (hM : ‖A.symm.toContinuousLinearMap‖ ≤ M) (D : C³ →L[ℂ] C³)
    (G : C³ ≃L[ℂ] C³) (S : Lp ComplexPressureStress 1 vol) (T : Lp ComplexPressureStress 2 vol)
    (hST : (S : V → ComplexPressureStress) =ᵐ[vol] (T : V → ComplexPressureStress))
    (u : Packet)
    (hu : negativeBesselSnapshot s (zero_le_one.trans hs) u =
      cutoffL2 hK.isClosed.measurableSet (affineBesselStressDivergence G s hs T)) :
    let C := (‖G.symm.toContinuousLinearMap‖ * ‖G.toContinuousLinearMap‖) *
      (3 * ((2 * Real.pi) * Real.sqrt (4 * Real.pi / 3)))
    let z := negativeBesselSnapshot s (zero_le_one.trans hs) u
    ‖negativeBesselSnapshot s (zero_le_one.trans hs)
        (rootParabolicForcePacket q (zero_lt_one.trans_le hq) A hdet b D u)‖ ≤
      (‖D‖ * (max 1 M ^ (2 : ℕ)) ^ (s / 2)) * q ^ (3 / 2 : ℝ) *
        (q ^ (-(5 / 4) : ℝ) * (C * ‖S‖) + 2 ^ (s / 2 : ℝ) * q ^ (-(s / 2)) * ‖z‖) := by
  refine norm_rootParabolicForcePacket_decay_of_dominated_projected_stress hs hq A hdet b hM D G S T hST u ?_
  rw [hu]
  filter_upwards [ae_cutoffL2_eq hK.isClosed.measurableSet (affineBesselStressDivergence G s hs T)]
    with ξ hcut
  rw [hcut]
  by_cases hξ : ξ ∈ K
  · rw [indicator_of_mem hξ]
  · rw [indicator_of_notMem hξ, norm_zero]
    exact norm_nonneg _

end NavierStokes
