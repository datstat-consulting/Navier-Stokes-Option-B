import AffineCoreQuadraticResidual
import RootLowStressBessel

open Filter MeasureTheory Set
open scoped ENNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
local notation "Stress" => Lp ComplexPressureStress 1 vol

/-- The change in the root-chart stress after adding a velocity increment. -/
noncomputable def rootAffineStressIncrement (gInv : C³ →L[ℂ] C³) (W Z : Packet) : Stress :=
  velocityPressureStressL1 (W + Z) (gInv.compLpL 2 vol (W + Z)) -
    velocityPressureStressL1 W (gInv.compLpL 2 vol W)

theorem rootAffineStressIncrement_eq_sum (gInv : C³ →L[ℂ] C³) (W Z : Packet) :
    rootAffineStressIncrement gInv W Z =
      velocityPressureStressL1 W (gInv.compLpL 2 vol Z) +
      velocityPressureStressL1 Z (gInv.compLpL 2 vol W) +
      velocityPressureStressL1 Z (gInv.compLpL 2 vol Z) := by
  simp only [rootAffineStressIncrement, map_add, velocityPressureStressL1_add_left,
    velocityPressureStressL1_add_right]
  abel

theorem norm_rootAffineStressIncrement_le (gInv : C³ →L[ℂ] C³) (W Z : Packet) :
    ‖rootAffineStressIncrement gInv W Z‖ ≤ ‖gInv‖ * (2 * ‖W‖ + ‖Z‖) * ‖Z‖ := by
  let T := gInv.compLpL 2 vol
  have hT (v : Packet) : ‖T v‖ ≤ ‖gInv‖ * ‖v‖ :=
    T.le_of_opNorm_le gInv.norm_compLpL_le v
  have hstress (u v : Packet) : ‖velocityPressureStressL1 u (T v)‖ ≤ ‖u‖ * (‖gInv‖ * ‖v‖) :=
    (norm_velocityPressureStressL1_le u (T v)).trans (mul_le_mul_of_nonneg_left (hT v) (norm_nonneg u))
  rw [rootAffineStressIncrement_eq_sum]
  let U := velocityPressureStressL1 W (T Z)
  let X := velocityPressureStressL1 Z (T W)
  let Y := velocityPressureStressL1 Z (T Z)
  change ‖U + X + Y‖ ≤ _
  calc
    _ ≤ (‖U‖ + ‖X‖) + ‖Y‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (‖W‖ * (‖gInv‖ * ‖Z‖) + ‖Z‖ * (‖gInv‖ * ‖W‖)) + ‖Z‖ * (‖gInv‖ * ‖Z‖) :=
      add_le_add (add_le_add (hstress W Z) (hstress Z W)) (hstress Z Z)
    _ = _ := by ring

theorem affineBesselStressDivergenceL1_rootAffineStressIncrement
    (G : C³ ≃L[ℂ] C³) (gInv : C³ →L[ℂ] C³) (W Z : Packet) :
    affineBesselStressDivergenceL1 G (rootAffineStressIncrement gInv W Z) =
      affineBesselConvectionL1 G gInv (W + Z) (W + Z) - affineBesselConvectionL1 G gInv W W := by
  simp only [rootAffineStressIncrement, affineBesselConvectionL1, map_sub]

theorem continuous_affineBesselStressDivergenceL1_rootAffineStressIncrement
    {X : Type*} [TopologicalSpace X] {G : X → C³ ≃L[ℂ] C³}
    (hG : Continuous fun t => (G t).toContinuousLinearMap)
    (hGi : Continuous fun t => (G t).symm.toContinuousLinearMap)
    {gInv : X → C³ →L[ℂ] C³} (hgInv : Continuous gInv)
    {W Z : X → Packet} (hW : Continuous W) (hZ : Continuous Z) :
    Continuous fun t => affineBesselStressDivergenceL1 (G t) (rootAffineStressIncrement (gInv t) (W t) (Z t)) := by
  simp only [affineBesselStressDivergenceL1_rootAffineStressIncrement]
  exact (continuous_affineBesselConvectionL1 hG hGi hgInv (hW.add hZ) (hW.add hZ)).sub
    (continuous_affineBesselConvectionL1 hG hGi hgInv hW hW)

/-- The low root-frequency part of the projected convection increment in
    order `-s` is controlled by the velocity increment and the two frame norms. -/
theorem exists_root_lowBesselConvection_increment
    {s : ℝ} (hs : 0 ≤ s) {r : ℝ} (hr : 0 ≤ r)
    (G : C³ ≃L[ℂ] C³) (gInv : C³ →L[ℂ] C³) (W Z : Packet) :
    let Δ := affineBesselConvectionL1 G gInv (W + Z) (W + Z) - affineBesselConvectionL1 G gInv W W
    ∃ z : Packet,
      (z : V → C³) =ᵐ[vol] (Metric.ball (0 : V) r).indicator
        (fun ξ => (annularSobolevWeight (3 - s) ξ : ℂ) • Δ ξ) ∧
      ‖z‖ ≤ (‖G.symm.toContinuousLinearMap‖ * ‖G.toContinuousLinearMap‖) *
        (3 * ((2 * Real.pi) * Real.sqrt (4 * Real.pi / 3))) * (r ^ (5 / 2 : ℝ)) *
        (‖gInv‖ * (2 * ‖W‖ + ‖Z‖) * ‖Z‖) := by
  intro Δ
  obtain ⟨z, hz, hnorm⟩ :=
    exists_root_lowBesselStressDivergence_of_integrable hs hr G (rootAffineStressIncrement gInv W Z)
  refine ⟨z, ?_, hnorm.trans (mul_le_mul_of_nonneg_left (norm_rootAffineStressIncrement_le gInv W Z)
    (by positivity))⟩
  simpa only [affineBesselStressDivergenceL1_rootAffineStressIncrement, Δ] using hz

private theorem exists_raisedStressL2_of_holder
    {p q : ℝ≥0∞} [ENNReal.HolderTriple p q 2] (gInv : C³ →L[ℂ] C³) (u v : Packet)
    (hu : MemLp (u : V → C³) p vol) (hv : MemLp (v : V → C³) q vol) :
    ∃ S : Lp ComplexPressureStress 2 vol,
      (velocityPressureStressL1 u (gInv.compLpL 2 vol v) : V → ComplexPressureStress) =ᵐ[vol]
        (S : V → ComplexPressureStress) ∧
      ‖S‖ ≤ ‖gInv‖ * (eLpNorm (u : V → C³) p vol).toReal * (eLpNorm (v : V → C³) q vol).toReal := by
  let f := velocityPressureStressL1 u (gInv.compLpL 2 vol v)
  let P (x : V) := ‖u x‖ * ‖v x‖
  let M : V → ℝ := ‖gInv‖ • P
  have hP : MemLp P 2 vol := hv.norm.mul' hu.norm
  have hHolder : eLpNorm P 2 vol ≤ eLpNorm (u : V → C³) p vol * eLpNorm (v : V → C³) q vol := by
    simpa only [P, Pi.smul_apply, smul_eq_mul, eLpNorm_norm] using
      eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := 2)
        hv.norm.aestronglyMeasurable hu.norm.aestronglyMeasurable
  have hM : MemLp M 2 vol := hP.const_smul _
  have hle : ∀ᵐ x ∂vol, ‖f x‖ ≤ ‖M x‖ := by
    filter_upwards [coeFn_velocityPressureStressL1 u (gInv.compLpL 2 vol v),
      gInv.coeFn_compLpL (p := 2) (μ := vol) v] with x hf hx
    change f x = _ at hf
    rw [hf, hx, norm_velocityPressureStress,
      show M x = ‖gInv‖ * (‖u x‖ * ‖v x‖) from rfl, Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ ‖u x‖ * (‖gInv‖ * ‖v x‖) :=
        mul_le_mul_of_nonneg_left (gInv.le_opNorm (v x)) (norm_nonneg _)
      _ = _ := by ring
  have hf : MemLp (f : V → ComplexPressureStress) 2 vol :=
    hM.of_le (Lp.aestronglyMeasurable f) hle
  refine ⟨hf.toLp f, hf.coeFn_toLp.symm, ?_⟩
  calc
    _ ≤ (eLpNorm M 2 vol).toReal := by
      rw [Lp.norm_toLp]
      exact ENNReal.toReal_mono hM.eLpNorm_lt_top.ne (eLpNorm_mono_ae hle)
    _ = ‖gInv‖ * (eLpNorm P 2 vol).toReal := by
      dsimp only [M]
      rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (norm_nonneg _),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _)]
    _ ≤ ‖gInv‖ * ((eLpNorm (u : V → C³) p vol).toReal * (eLpNorm (v : V → C³) q vol).toReal) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top hu.eLpNorm_lt_top.ne hv.eLpNorm_lt_top.ne) hHolder
    _ = _ := by ring

set_option maxHeartbeats 1800000 in
/-- An increment in `L³ ∩ L⁶` and a retained field in `L⁶` give a square-integrable
    representative of the same root stress increment. The (L³) factor
    in each product comes from the increment. -/
theorem exists_rootAffineStressIncrement_L2
    (gInv : C³ →L[ℂ] C³) (W Z : Packet)
    (hW₆ : MemLp (W : V → C³) 6 vol) (hZ₃ : MemLp (Z : V → C³) 3 vol)
    (hZ₆ : MemLp (Z : V → C³) 6 vol) :
    ∃ S₂ : Lp ComplexPressureStress 2 vol,
      (rootAffineStressIncrement gInv W Z : V → ComplexPressureStress) =ᵐ[vol]
        (S₂ : V → ComplexPressureStress) ∧
      ‖S₂‖ ≤ ‖gInv‖ * (2 * (eLpNorm (W : V → C³) 6 vol).toReal +
        (eLpNorm (Z : V → C³) 6 vol).toReal) * (eLpNorm (Z : V → C³) 3 vol).toReal := by
  have h₃ : (3 : ℝ≥0∞)⁻¹ = 2 * (6 : ℝ≥0∞)⁻¹ := by
    rw [show (6 : ℝ≥0∞) = 2 * 3 by norm_num, ENNReal.mul_inv (by simp) (by simp),
      ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have h₂ : (2 : ℝ≥0∞)⁻¹ = 3 * (6 : ℝ≥0∞)⁻¹ := by
    rw [show (6 : ℝ≥0∞) = 3 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp),
      ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have hsum : (3 : ℝ≥0∞)⁻¹ + (6 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    calc
      _ = 2 * (6 : ℝ≥0∞)⁻¹ + 1 * (6 : ℝ≥0∞)⁻¹ := by rw [h₃, one_mul]
      _ = 3 * (6 : ℝ≥0∞)⁻¹ := by rw [← add_mul]; norm_num
      _ = _ := h₂.symm
  letI : ENNReal.HolderTriple 3 6 2 := ⟨hsum⟩
  letI : ENNReal.HolderTriple 6 3 2 := ⟨(add_comm _ _).trans hsum⟩
  obtain ⟨U, hU, hUnorm⟩ := exists_raisedStressL2_of_holder gInv W Z hW₆ hZ₃
  obtain ⟨X, hX, hXnorm⟩ := exists_raisedStressL2_of_holder gInv Z W hZ₃ hW₆
  obtain ⟨Y, hY, hYnorm⟩ := exists_raisedStressL2_of_holder gInv Z Z hZ₃ hZ₆
  refine ⟨U + X + Y, ?_, ?_⟩
  · rw [rootAffineStressIncrement_eq_sum]
    let A := velocityPressureStressL1 W (gInv.compLpL 2 vol Z)
    let B := velocityPressureStressL1 Z (gInv.compLpL 2 vol W)
    let C := velocityPressureStressL1 Z (gInv.compLpL 2 vol Z)
    change ((A + B + C : Stress) : V → ComplexPressureStress) =ᵐ[vol]
      ((U + X + Y : Lp ComplexPressureStress 2 vol) : V → ComplexPressureStress)
    filter_upwards [hU, hX, hY, Lp.coeFn_add (A + B) C, Lp.coeFn_add A B,
      Lp.coeFn_add (U + X) Y, Lp.coeFn_add U X] with x hux hxx hyx hABC hAB hUXY hUX
    change A x = _ at hux
    change B x = _ at hxx
    change C x = _ at hyx
    simp only [hABC, hAB, hUXY, hUX, Pi.add_apply, hux, hxx, hyx]
  · calc
      _ ≤ (‖U‖ + ‖X‖) + ‖Y‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (‖gInv‖ * (eLpNorm (W : V → C³) 6 vol).toReal * (eLpNorm (Z : V → C³) 3 vol).toReal +
          ‖gInv‖ * (eLpNorm (Z : V → C³) 3 vol).toReal * (eLpNorm (W : V → C³) 6 vol).toReal) +
          ‖gInv‖ * (eLpNorm (Z : V → C³) 3 vol).toReal * (eLpNorm (Z : V → C³) 6 vol).toReal :=
        add_le_add (add_le_add hUnorm hXnorm) hYnorm
      _ = _ := by ring

end NavierStokes
