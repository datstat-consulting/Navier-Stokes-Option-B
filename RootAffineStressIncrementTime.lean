import RootAffineStressIncrement
import RootTerminalVelocityInterpolation

open Filter MeasureTheory Set
open scoped ENNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
local notation "Stress" => Lp ComplexPressureStress 2 vol

local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem holderFourTwoFourThirds : ENNReal.HolderTriple 4 2 (4 / 3) := by
  have h₂ : (2 : ℝ≥0∞)⁻¹ = 2 * (4 : ℝ≥0∞)⁻¹ := by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp),
      ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  refine ⟨?_⟩
  calc
    _ = 1 * (4 : ℝ≥0∞)⁻¹ + 2 * (4 : ℝ≥0∞)⁻¹ := by rw [one_mul, h₂]
    _ = 3 * (4 : ℝ≥0∞)⁻¹ := by rw [← add_mul]; norm_num
    _ = _ := by rw [ENNReal.inv_div (by simp) (by simp), div_eq_mul_inv]

private theorem norm_rootAffineStressIncrement_rep_le
    (gInv : C³ →L[ℂ] C³) (W Z : Packet) (W₆ Z₆ : Lp C³ 6 vol) (Z₃ : Lp C³ 3 vol) (S : Stress)
    (hW : (W : V → C³) =ᵐ[vol] (W₆ : V → C³))
    (hZ₃ : (Z : V → C³) =ᵐ[vol] (Z₃ : V → C³))
    (hZ₆ : (Z₃ : V → C³) =ᵐ[vol] (Z₆ : V → C³))
    (hS : (rootAffineStressIncrement gInv W Z : V → ComplexPressureStress) =ᵐ[vol]
      (S : V → ComplexPressureStress)) :
    ‖S‖ ≤ ‖gInv‖ * (2 * ‖W₆‖ + ‖Z₆‖) * ‖Z₃‖ := by
  have hZ := hZ₃.trans hZ₆
  obtain ⟨S', hS', hnorm⟩ := exists_rootAffineStressIncrement_L2 gInv W Z
    ((Lp.memLp W₆).ae_eq hW.symm) ((Lp.memLp Z₃).ae_eq hZ₃.symm) ((Lp.memLp Z₆).ae_eq hZ.symm)
  have heq : S = S' := Lp.ext (hS.symm.trans hS')
  rw [heq, Lp.norm_def W₆, Lp.norm_def Z₆, Lp.norm_def Z₃,
    ← eLpNorm_congr_ae hW, ← eLpNorm_congr_ae hZ, ← eLpNorm_congr_ae hZ₃]
  exact hnorm

private theorem exists_memLp_fourThirds_norm_le_of_norm_mul
    {T E : Type*} [MeasurableSpace T] [NormedAddCommGroup E] {μ : Measure T}
    {S : T → E} (hm : AEStronglyMeasurable S μ) {P Q : T → ℝ}
    (hP : MemLp P 2 μ) (hQ : MemLp Q 4 μ) {K : ℝ} (hK : 0 ≤ K)
    (hPoint : ∀ᵐ t ∂μ, ‖S t‖ ≤ K * ‖Q t‖ * ‖P t‖) :
    ∃ h : MemLp S (4 / 3) μ, ‖h.toLp S‖ ≤ K * ((eLpNorm Q 4 μ).toReal * (eLpNorm P 2 μ).toReal) := by
  letI : ENNReal.HolderTriple 4 2 (4 / 3) := holderFourTwoFourThirds
  let R : T → ℝ := fun t => Q t * P t
  let M := K • R
  have hR : MemLp R (4 / 3) μ := hP.mul' hQ
  have hM : MemLp M (4 / 3) μ := hR.const_smul K
  have hle : ∀ᵐ t ∂μ, ‖S t‖ ≤ ‖M t‖ := by
    filter_upwards [hPoint] with t ht
    change ‖S t‖ ≤ ‖K * (Q t * P t)‖
    simpa only [norm_mul, Real.norm_of_nonneg hK, mul_assoc] using ht
  have hHolder : eLpNorm R (4 / 3) μ ≤ eLpNorm Q 4 μ * eLpNorm P 2 μ := by
    have h := eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 2) (r := 4 / 3)
      hP.aestronglyMeasurable hQ.aestronglyMeasurable
    exact h
  have hHolderReal := ENNReal.toReal_mono (ENNReal.mul_ne_top hQ.eLpNorm_lt_top.ne hP.eLpNorm_lt_top.ne) hHolder
  rw [ENNReal.toReal_mul] at hHolderReal
  have h := hM.of_le hm hle
  refine ⟨h, ?_⟩
  calc
    ‖h.toLp S‖ ≤ (eLpNorm M (4 / 3) μ).toReal := by
      rw [Lp.norm_toLp]
      exact ENNReal.toReal_mono hM.eLpNorm_lt_top.ne (eLpNorm_mono_ae hle)
    _ = K * (eLpNorm R (4 / 3) μ).toReal := by
      dsimp only [M]
      rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hK, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hK]
    _ ≤ _ := mul_le_mul_of_nonneg_left hHolderReal hK

private theorem eLpNorm_two_norm_sum_le
    {T E F : Type*} [MeasurableSpace T] [NormedAddCommGroup E] [NormedAddCommGroup F]
    {μ : Measure T} {W : T → E} {Z : T → F} (hW : MemLp W 2 μ) (hZ : MemLp Z 2 μ) :
    let a : T → ℝ := (2 : ℝ) • fun t => ‖W t‖
    let b : T → ℝ := fun t => ‖Z t‖
    MemLp (a + b) 2 μ ∧ (eLpNorm (a + b) 2 μ).toReal ≤ 2 * ‖hW.toLp W‖ + ‖hZ.toLp Z‖ := by
  intro a b
  have ha : MemLp a 2 μ := hW.norm.const_smul 2
  have hb : MemLp b 2 μ := hZ.norm
  have hsum : eLpNorm (a + b) 2 μ ≤ eLpNorm a 2 μ + eLpNorm b 2 μ :=
    eLpNorm_add_le ha.aestronglyMeasurable hb.aestronglyMeasurable (by norm_num)
  have hsumReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ha.eLpNorm_lt_top.ne, hb.eLpNorm_lt_top.ne⟩) hsum
  rw [ENNReal.toReal_add ha.eLpNorm_lt_top.ne hb.eLpNorm_lt_top.ne] at hsumReal
  refine ⟨ha.add hb, ?_⟩
  dsimp only [a, b] at hsumReal
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2), eLpNorm_norm,
    eLpNorm_norm] at hsumReal
  simpa only [Lp.norm_toLp] using hsumReal

set_option maxHeartbeats 800000 in
/-- Time Hölder bounds the square-integrable representative of the exact
    stress change. The increment's spatial `L³` time norm comes from its
    two endpoint representatives. -/
theorem exists_memLp_rootAffineStressIncrement_L2_fourThirds
    {T : Type*} [MeasurableSpace T] {μ : Measure T}
    (gInv : T → C³ →L[ℂ] C³) {K : ℝ} (hK : 0 ≤ K) (hframe : ∀ᵐ t ∂μ, ‖gInv t‖ ≤ K)
    (W Z : T → Packet) (W₆ Z₆ : T → Lp C³ 6 vol) (Z₃ : T → Lp C³ 3 vol)
    (hW₆ : MemLp W₆ 2 μ) (hZ₂ : MemLp Z ∞ μ) (hZ₆ : MemLp Z₆ 2 μ)
    (hZ₃ : AEStronglyMeasurable Z₃ μ)
    (hWrep : ∀ᵐ t ∂μ, (W t : V → C³) =ᵐ[vol] (W₆ t : V → C³))
    (hZ₂₃ : ∀ᵐ t ∂μ, (Z t : V → C³) =ᵐ[vol] (Z₃ t : V → C³))
    (hZ₃₆ : ∀ᵐ t ∂μ, (Z₃ t : V → C³) =ᵐ[vol] (Z₆ t : V → C³))
    (S : T → Stress) (hS : AEStronglyMeasurable S μ)
    (hSrep : ∀ᵐ t ∂μ, (rootAffineStressIncrement (gInv t) (W t) (Z t) : V → ComplexPressureStress) =ᵐ[vol]
      (S t : V → ComplexPressureStress)) :
    ∃ h : MemLp S (4 / 3) μ, ‖h.toLp S‖ ≤ K *
      (Real.sqrt (‖hZ₂.toLp Z‖ * ‖hZ₆.toLp Z₆‖) * (2 * ‖hW₆.toLp W₆‖ + ‖hZ₆.toLp Z₆‖)) := by
  obtain ⟨hZ₄, hZ₄sq⟩ := exists_memLp_four_of_same_slice_endpoints (E := C³) (μ := μ) (ν := vol)
    Z Z₃ Z₆ hZ₂ hZ₃ hZ₆ hZ₂₃ hZ₃₆
  let P : T → ℝ := ((2 : ℝ) • (fun t => ‖W₆ t‖)) + (fun t => ‖Z₆ t‖)
  let Q : T → ℝ := fun t => ‖Z₃ t‖
  have hP : MemLp P 2 μ ∧ (eLpNorm P 2 μ).toReal ≤ 2 * ‖hW₆.toLp W₆‖ + ‖hZ₆.toLp Z₆‖ :=
    eLpNorm_two_norm_sum_le hW₆ hZ₆
  have hQ : MemLp Q 4 μ := hZ₄.norm
  have hPoint : ∀ᵐ t ∂μ, ‖S t‖ ≤ K * ‖Q t‖ * ‖P t‖ := by
    filter_upwards [hWrep, hZ₂₃, hZ₃₆, hSrep, hframe] with t htW ht₂₃ ht₃₆ htS htK
    have hP₀ : 0 ≤ P t := by
      change 0 ≤ 2 * ‖W₆ t‖ + ‖Z₆ t‖
      positivity
    calc
      _ ≤ ‖gInv t‖ * (2 * ‖W₆ t‖ + ‖Z₆ t‖) * ‖Z₃ t‖ :=
        norm_rootAffineStressIncrement_rep_le (gInv t) (W t) (Z t) (W₆ t) (Z₆ t) (Z₃ t) (S t)
          htW ht₂₃ ht₃₆ htS
      _ ≤ K * P t * Q t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htK hP₀) (norm_nonneg _)
      _ = K * ‖Q t‖ * ‖P t‖ := by
        change K * P t * ‖Z₃ t‖ = K * ‖‖Z₃ t‖‖ * ‖P t‖
        rw [Real.norm_of_nonneg (norm_nonneg (Z₃ t)), Real.norm_of_nonneg hP₀,
          mul_right_comm K]
  have hQbound : (eLpNorm Q 4 μ).toReal ≤ Real.sqrt (‖hZ₂.toLp Z‖ * ‖hZ₆.toLp Z₆‖) := by
    dsimp only [Q]
    rw [eLpNorm_norm, ← Lp.norm_toLp Z₃ hZ₄]
    exact Real.le_sqrt_of_sq_le hZ₄sq
  obtain ⟨h, hbound⟩ := exists_memLp_fourThirds_norm_le_of_norm_mul (S := S) (P := P) (Q := Q)
    hS hP.1 hQ hK hPoint
  exact ⟨h, hbound.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hQbound hP.2 ENNReal.toReal_nonneg (Real.sqrt_nonneg _)) hK)⟩

end NavierStokes
