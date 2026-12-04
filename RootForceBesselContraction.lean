import RootForceAnnularScaling

open Filter MeasureTheory
open scoped ENNReal FourierTransform

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "vol" => (volume : Measure V)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
private theorem rootForceBesselDensity_nonneg (s : ℝ) (f : V → F) (ξ : V) :
    0 ≤ rootForceBesselDensity s f ξ := by
  unfold rootForceBesselDensity
  positivity

private theorem rootForceBesselDensity_scale_le
    {q s : ℝ} (hq : 1 ≤ q) (hs : s ≤ 0) (f : V → F) (ξ : V) :
    rootForceBesselDensity s (rootForceSpatialScale q f) ξ ≤
      rootForceBesselDensity s f (q⁻¹ • ξ) := by
  have hq₀ := zero_lt_one.trans_le hq
  have hn : ‖q⁻¹ • ξ‖ ≤ ‖ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hq₀.le)]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hq)
  have hweight : 1 + ‖q⁻¹ • ξ‖ ^ 2 ≤ 1 + ‖ξ‖ ^ 2 :=
    add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) hn 2)
  have hpow := Real.rpow_le_rpow (by positivity) hweight (neg_nonneg.mpr hs)
  have h := (inv_le_inv₀ (Real.rpow_pos_of_pos (by positivity : 0 < 1 + ‖ξ‖ ^ 2) (-s))
    (Real.rpow_pos_of_pos (by positivity : 0 < 1 + ‖q⁻¹ • ξ‖ ^ 2) (-s))).2 hpow
  rw [← Real.rpow_neg (by positivity : 0 ≤ 1 + ‖ξ‖ ^ 2),
    ← Real.rpow_neg (by positivity : 0 ≤ 1 + ‖q⁻¹ • ξ‖ ^ 2), neg_neg] at h
  unfold rootForceBesselDensity
  rw [fourier_rootForceSpatialScale hq₀]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

private theorem rootForceBesselDensity_scale_integral_le
    {q s : ℝ} (hq : 1 ≤ q) (hs : s ≤ 0) (f : V → F)
    (hi : Integrable (rootForceBesselDensity s f) vol)
    (hm : AEStronglyMeasurable (rootForceBesselDensity s (rootForceSpatialScale q f)) vol) :
    Integrable (rootForceBesselDensity s (rootForceSpatialScale q f)) vol ∧
      (∫ ξ : V, rootForceBesselDensity s (rootForceSpatialScale q f) ξ) ≤
        q ^ 3 * ∫ ξ : V, rootForceBesselDensity s f ξ := by
  have hq₀ := zero_lt_one.trans_le hq
  have hcomp := hi.comp_smul (inv_ne_zero hq₀.ne')
  have hI : Integrable (rootForceBesselDensity s (rootForceSpatialScale q f)) vol := by
    apply hcomp.mono' hm
    exact Eventually.of_forall fun ξ => (Real.norm_of_nonneg
      (rootForceBesselDensity_nonneg s (rootForceSpatialScale q f) ξ)).trans_le
        (rootForceBesselDensity_scale_le hq hs f ξ)
  refine ⟨hI, (integral_mono hI hcomp (rootForceBesselDensity_scale_le hq hs f)).trans_eq ?_⟩
  rw [(volume : Measure V).integral_comp_smul_of_nonneg (rootForceBesselDensity s f) q⁻¹
      (hR := inv_nonneg.mpr hq₀.le), show Module.finrank ℝ V = 3 by simp [finrank_euclideanSpace],
    inv_pow, inv_inv, smul_eq_mul]

/-- Parabolic dilation is contractive in the inhomogeneous mixed norm at a
    future-minimum root, including for forces with low Fourier output. -/
theorem rootForceBesselMixedSize_scale_le_of_one_le
    {q s : ℝ} (hq : 1 ≤ q) (hs : s ≤ 0) (f : ℝ → V → F)
    (hsi : ∀ t, Integrable (rootForceBesselDensity s (f t)) vol)
    (hsm : ∀ t, AEStronglyMeasurable
      (rootForceBesselDensity s (rootForceParabolicScale q f t)) vol)
    (ht : Integrable (rootForceBesselTimeDensity s f) volume)
    (htm : AEStronglyMeasurable
      (rootForceBesselTimeDensity s (rootForceParabolicScale q f)) volume) :
    (∀ t, Integrable (rootForceBesselDensity s (rootForceParabolicScale q f t)) vol) ∧
    Integrable (rootForceBesselTimeDensity s (rootForceParabolicScale q f)) volume ∧
      rootForceBesselMixedSize s (rootForceParabolicScale q f) ≤ rootForceBesselMixedSize s f := by
  let R := rootForceParabolicScale q f
  let J := rootForceBesselTimeDensity s f
  have hq₀ := zero_lt_one.trans_le hq
  have hspace (t : ℝ) :=
    rootForceBesselDensity_scale_integral_le hq hs (f (q ^ 2 * t)) (hsi _) (hsm t)
  have hpoint (t : ℝ) : rootForceBesselTimeDensity s R t ≤ q ^ 2 * J (q ^ 2 • t) := by
    let a := ∫ ξ : V, rootForceBesselDensity s (R t) ξ
    let b := ∫ ξ : V, rootForceBesselDensity s (f (q ^ 2 * t)) ξ
    have ha : 0 ≤ a := integral_nonneg (rootForceBesselDensity_nonneg _ _)
    have hb : 0 ≤ b := integral_nonneg (rootForceBesselDensity_nonneg _ _)
    have h := Real.rpow_le_rpow ha (hspace t).2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    change (a ^ (1 / 2 : ℝ)) ^ (4 / 3 : ℝ) ≤ q ^ 2 * (b ^ (1 / 2 : ℝ)) ^ (4 / 3 : ℝ)
    refine (Real.rpow_le_rpow (Real.rpow_nonneg ha _) h (by norm_num)).trans_eq ?_
    rw [Real.mul_rpow (pow_nonneg hq₀.le 3) hb, Real.mul_rpow
      (Real.rpow_nonneg (pow_nonneg hq₀.le 3) _) (Real.rpow_nonneg hb _)]
    have hp : ((q ^ (3 : ℕ)) ^ (1 / 2 : ℝ)) ^ (4 / 3 : ℝ) = q ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq₀.le, ← Real.rpow_mul hq₀.le,
        show ((3 : ℕ) : ℝ) * (1 / 2) * (4 / 3) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    rw [hp]
  have hnonneg (t : ℝ) : 0 ≤ rootForceBesselTimeDensity s R t :=
    Real.rpow_nonneg (Real.rpow_nonneg (integral_nonneg (rootForceBesselDensity_nonneg _ _)) _) _
  have hmajor : Integrable (fun t : ℝ => q ^ 2 * J (q ^ 2 • t)) volume :=
    (ht.comp_smul (pow_ne_zero 2 hq₀.ne')).const_mul _
  have hR : Integrable (rootForceBesselTimeDensity s R) volume := by
    apply hmajor.mono' htm
    exact Eventually.of_forall fun t => (Real.norm_of_nonneg (hnonneg t)).trans_le (hpoint t)
  refine ⟨fun t => (hspace t).1, hR, ?_⟩
  have hbound := integral_mono hR hmajor hpoint
  rw [integral_const_mul, (volume : Measure ℝ).integral_comp_smul_of_nonneg J (q ^ 2)
    (hR := sq_nonneg q), Module.finrank_self, pow_one, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero 2 hq₀.ne'), one_mul] at hbound
  exact Real.rpow_le_rpow (integral_nonneg hnonneg) hbound (by norm_num)

end NavierStokes
