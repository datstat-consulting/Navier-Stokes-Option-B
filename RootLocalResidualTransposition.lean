import RootSmoothResidualRegistry
import RootBandlimitedOrderOneTime
import HilbertForcedAdjointExistence
import AnnularForcedAdjointUniform
import AnnularInhomogeneousAdjoint
import HilbertChargedNormingPacket

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace ContDiff Topology

namespace NavierStokes

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- A unit four-power registry test supplies a square budget on the
    detecting interval. The budget uses the interval length. -/
theorem integral_sq_rootSmoothResidualTimeTest_le {a b : ℝ} (hab : a ≤ b)
    (test : Lp H 4 ((volume : Measure ℝ).restrict (Ioc a b))) {φ : ℝ → H}
    (hRep : test =ᵐ[(volume : Measure ℝ).restrict (Ioc a b)] φ) (hUnit : ‖test‖ = 1) :
    (∫ t in a..b, ‖φ t‖ ^ 2) ≤ Real.sqrt (b - a) := by
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  have hMem : MemLp φ 4 μ := (Lp.memLp test).ae_eq hRep
  have hFour : eLpNorm φ 4 μ = 1 := by
    rw [← eLpNorm_congr_ae hRep, ← ENNReal.ofReal_toReal (Lp.memLp test).eLpNorm_lt_top.ne,
      ← Lp.norm_def, hUnit, ENNReal.ofReal_one]
  let hTwo := hMem.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
  have hNorm := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (2 : ℝ≥0∞) ≤ 4)
    hMem.aestronglyMeasurable
  have hp : 1 / (2 : ℝ≥0∞).toReal - 1 / (4 : ℝ≥0∞).toReal = (1 / 4 : ℝ) := by norm_num
  rw [hp, hFour, one_mul] at hNorm
  have hTop : (μ univ) ^ (1 / 4 : ℝ) ≠ (⊤ : ℝ≥0∞) :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ univ)
  have hReal := ENNReal.toReal_mono hTop hNorm
  have hMeasure : (μ univ).toReal = b - a := by
    rw [show μ univ = volume (Ioc a b) from Measure.restrict_apply_univ _, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  rw [← ENNReal.toReal_rpow, hMeasure] at hReal
  have hSq : ‖hTwo.toLp φ‖ ^ 2 = ∫ t, ‖φ t‖ ^ 2 ∂μ := by
    rw [← integral_sq_norm_lp_eq (hTwo.toLp φ)]
    exact integral_congr_ae (hTwo.coeFn_toLp.mono fun _ ht => congrArg (fun z : H => ‖z‖ ^ 2) ht)
  rw [intervalIntegral.integral_of_le hab]
  change (∫ t, ‖φ t‖ ^ 2 ∂μ) ≤ _
  rw [← hSq, Lp.norm_toLp, Real.sqrt_eq_rpow]
  calc
    _ ≤ ((b - a) ^ (1 / 4 : ℝ)) ^ (2 : ℕ) := pow_le_pow_left₀ ENNReal.toReal_nonneg hReal 2
    _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul (sub_nonneg.mpr hab)]; norm_num

set_option maxHeartbeats 2600000 in
/-- The actual signed detector consists of its linear operator on the
    forward state and a retained quadratic readout. A smooth unit test
    transposes that entire detector to a reset and the signed sum of the
    forward source and the retained quadratic work on the same interval. -/
theorem exists_rootLocalResidual_adjoint_transposition
    {a b κ M δ : ℝ} (hab : a ≤ b) (hκ : 0 < κ) (hδ : 0 < δ)
    (A B : ℝ → H →L[ℝ] H) (hA : ContinuousOn A (Icc a b)) (hB : ContinuousOn B (Icc a b))
    (hCoercive : ∀ t ∈ Icc a b, ∀ z, κ * ‖z‖ ^ 2 ≤ ⟪z, A t z⟫_ℝ)
    (hBound : ∀ t ∈ Icc a b, ‖B t‖ ≤ M)
    (y f quadratic : ℝ → H)
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y (-(A t) (y t) + f t) (Icc a b) t)
    (hf : ContinuousOn f (Icc a b)) (hQuadratic : ContinuousOn quadratic (Icc a b)) :
    let μ := (volume : Measure ℝ).restrict (Ioc a b)
    ∀ test : Lp H 4 μ, test ∈ rootSmoothResidualTimeTests μ →
    δ ≤ |∫ t, ⟪B t (y t) + quadratic t, test t⟫_ℝ ∂μ| →
    let energy := κ⁻¹ * (M ^ 2 * Real.sqrt (b - a))
    let cap := 1 + Real.sqrt energy
    ∃ φ z : ℝ → H,
      (test : ℝ → H) =ᵐ[μ] φ ∧ ContDiff ℝ ∞ φ ∧ z b = 0 ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t) - (B t).adjoint (φ t)) (Icc a b) t) ∧
      (∀ t ∈ Icc a b, ‖z t‖ ^ 2 ≤ energy) ∧ κ * (∫ t in a..b, ‖z t‖ ^ 2) ≤ energy ∧
      (∫ t, ⟪B t (y t) + quadratic t, test t⟫_ℝ ∂μ) =
        ⟪y a, z a⟫_ℝ + ((∫ t in a..b, ⟪f t, z t⟫_ℝ) + ∫ t in a..b, ⟪quadratic t, φ t⟫_ℝ) ∧
      ((∃ w : H, ‖w‖ = 1 ∧ δ / (2 * cap) ≤ |⟪y a, w⟫_ℝ|) ∨
        δ / 2 ≤ |(∫ t in a..b, ⟪f t, z t⟫_ℝ) + ∫ t in a..b, ⟪quadratic t, φ t⟫_ℝ|) := by
  intro μ test hTest hCharge energy cap
  obtain ⟨hUnit, φ, hRep, _, hSmooth⟩ := hTest
  let g (t : ℝ) := (B t).adjoint (φ t)
  have hφ : ContinuousOn φ (Icc a b) := hSmooth.continuous.continuousOn
  have hg : ContinuousOn g (Icc a b) :=
    (ContinuousLinearMap.adjoint.continuous.comp_continuousOn hB).clm_apply hφ
  obtain ⟨z, hTerm, hz⟩ := exists_backward_forced_hilbert_adjoint hab A g hA hg
  have hzc : ContinuousOn z (Icc a b) := fun t ht => (hz t ht).continuousWithinAt
  have hyc : ContinuousOn y (Icc a b) := fun t ht => (hy t ht).continuousWithinAt
  have hAdj := annular_forced_adjoint_uniform_energy hab hκ A g z hA hg hCoercive hz hTerm
  have hUpper (t : ℝ) (ht : t ∈ Icc a b) : ‖g t‖ ≤ M * ‖φ t‖ := by
    calc
      _ ≤ ‖(B t).adjoint‖ * ‖φ t‖ := (B t).adjoint.le_opNorm (φ t)
      _ ≤ _ := by
        rw [ContinuousLinearMap.adjoint.norm_map]
        exact mul_le_mul_of_nonneg_right (hBound t ht) (norm_nonneg _)
  have hforcing : (∫ t in a..b, ‖g t‖ ^ 2) ≤ M ^ 2 * Real.sqrt (b - a) := by
    calc
      _ ≤ ∫ t in a..b, M ^ 2 * ‖φ t‖ ^ 2 := by
        apply intervalIntegral.integral_mono_on hab ((hg.norm.pow 2).intervalIntegrable_of_Icc hab)
          (((hφ.norm.pow 2).const_mul _).intervalIntegrable_of_Icc hab)
        intro t ht
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hUpper t ht) 2
      _ = M ^ 2 * (∫ t in a..b, ‖φ t‖ ^ 2) := intervalIntegral.integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (integral_sq_rootSmoothResidualTimeTest_le hab test hRep hUnit) (sq_nonneg _)
  have hen : κ⁻¹ * (∫ t in a..b, ‖g t‖ ^ 2) ≤ energy :=
    mul_le_mul_of_nonneg_left hforcing (inv_nonneg.mpr hκ.le)
  have hzBound (t : ℝ) (ht : t ∈ Icc a b) : ‖z t‖ ^ 2 ≤ energy := (hAdj.1 t ht).trans hen
  have hBal := annular_inhomogeneous_adjoint_balance hab A hy hz
    ((hf.inner hzc).intervalIntegrable_of_Icc hab) ((hyc.inner hg).intervalIntegrable_of_Icc hab)
  rw [hTerm, inner_zero_right, sub_zero] at hBal
  have hIdentity : (∫ t, ⟪B t (y t) + quadratic t, test t⟫_ℝ ∂μ) =
      ⟪y a, z a⟫_ℝ + ((∫ t in a..b, ⟪f t, z t⟫_ℝ) + ∫ t in a..b, ⟪quadratic t, φ t⟫_ℝ) := by
    rw [integral_congr_ae (hRep.mono fun t ht => congrArg (fun v => ⟪B t (y t) + quadratic t, v⟫_ℝ) ht)]
    rw [← intervalIntegral.integral_of_le hab]
    simp_rw [inner_add_left, ← ContinuousLinearMap.adjoint_inner_right]
    change (∫ t in a..b, ⟪y t, g t⟫_ℝ + ⟪quadratic t, φ t⟫_ℝ) = _
    rw [intervalIntegral.integral_add ((hyc.inner hg).intervalIntegrable_of_Icc hab)
      ((hQuadratic.inner hφ).intervalIntegrable_of_Icc hab), hBal]
    abel
  refine ⟨φ, z, hRep, hSmooth, hTerm, hz, hzBound, hAdj.2.trans hen, hIdentity, ?_⟩
  let work := (∫ t in a..b, ⟪f t, z t⟫_ℝ) + ∫ t in a..b, ⟪quadratic t, φ t⟫_ℝ
  have hTotal : δ ≤ |⟪y a, z a⟫_ℝ + work| := hIdentity ▸ hCharge
  by_cases hEnd : δ / 2 ≤ |⟪y a, z a⟫_ℝ|
  · left
    have hCap : 0 < cap := by dsimp only [cap]; positivity
    have hza : ‖z a‖ ≤ cap := (Real.le_sqrt_of_sq_le (hzBound a ⟨le_rfl, hab⟩)).trans
      (le_add_of_nonneg_left zero_le_one)
    obtain ⟨w, hw, hPair⟩ := exists_unit_packet_of_charged_pairing (by positivity : 0 < δ / 2)
      hCap (y a) (z a) hza hEnd
    exact ⟨w, hw, by simpa only [div_div] using hPair⟩
  · right
    have hTriangle := abs_add_le ⟪y a, z a⟫_ℝ work
    change δ / 2 ≤ |work|
    linarith only [hTotal, hTriangle, lt_of_not_ge hEnd]

end NavierStokes
