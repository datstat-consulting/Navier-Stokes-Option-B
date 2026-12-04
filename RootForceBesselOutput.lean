import RootForceAnnularScaling

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "vol" => (volume : Measure V)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

private theorem rootForceBesselDensity_le_homogeneous
    {s : ℝ} (hs : s ≤ 0) (f : V → F) :
    ∀ᵐ ξ ∂vol, rootForceBesselDensity s f ξ ≤ rootForceSobolevDensity s f ξ := by
  have hne : ∀ᵐ ξ : V ∂vol, ξ ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hne] with ξ hξ
  have ha := sq_pos_of_pos (norm_pos_iff.mpr hξ)
  have hb : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
  have hweight := Real.rpow_le_rpow ha.le (by linarith : ‖ξ‖ ^ 2 ≤ 1 + ‖ξ‖ ^ 2)
    (neg_nonneg.mpr hs)
  have hinv := (inv_le_inv₀ (Real.rpow_pos_of_pos hb (-s)) (Real.rpow_pos_of_pos ha (-s))).2 hweight
  rw [← Real.rpow_neg hb.le, ← Real.rpow_neg ha.le, neg_neg] at hinv
  have hsq : (‖ξ‖ ^ (2 : ℕ)) ^ s = ‖ξ‖ ^ (2 * s) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg ξ)]
    rfl
  rw [hsq] at hinv
  exact mul_le_mul_of_nonneg_right hinv (sq_nonneg _)

/-- The root-chart inhomogeneous residual norm is bounded by its
    homogeneous negative Sobolev norm after the scalar dilation. -/
theorem rootForceBesselMixedSize_le_homogeneous
    {s : ℝ} (hs : s ≤ 0) (f : ℝ → V → F)
    (hsm : ∀ t, AEStronglyMeasurable (rootForceBesselDensity s (f t)) vol)
    (hsi : ∀ t, Integrable (rootForceSobolevDensity s (f t)) vol)
    (htm : AEStronglyMeasurable (rootForceBesselTimeDensity s f) volume)
    (hti : Integrable (rootForceTimeDensity s f) volume) :
    (∀ t, Integrable (rootForceBesselDensity s (f t)) vol) ∧
    Integrable (rootForceBesselTimeDensity s f) volume ∧
      rootForceBesselMixedSize s f ≤ rootForceMixedSize s f := by
  have hB (t : ℝ) (ξ : V) : 0 ≤ rootForceBesselDensity s (f t) ξ := by
    unfold rootForceBesselDensity
    positivity
  have hI (t : ℝ) : Integrable (rootForceBesselDensity s (f t)) vol := by
    apply (hsi t).mono' (hsm t)
    filter_upwards [rootForceBesselDensity_le_homogeneous hs (f t)] with ξ hξ
    simpa only [Real.norm_of_nonneg (hB t ξ)] using hξ
  have hpoint (t : ℝ) : rootForceBesselTimeDensity s f t ≤ rootForceTimeDensity s f t := by
    unfold rootForceBesselTimeDensity rootForceTimeDensity rootForceHomogeneousSize
    apply Real.rpow_le_rpow (Real.rpow_nonneg (integral_nonneg (hB t)) _) _ (by norm_num)
    exact Real.rpow_le_rpow (integral_nonneg (hB t))
      (integral_mono_ae (hI t) (hsi t) (rootForceBesselDensity_le_homogeneous hs (f t))) (by norm_num)
  have hBt (t : ℝ) : 0 ≤ rootForceBesselTimeDensity s f t :=
    Real.rpow_nonneg (Real.rpow_nonneg (integral_nonneg (hB t)) _) _
  have hT : Integrable (rootForceBesselTimeDensity s f) volume := by
    apply hti.mono' htm
    exact Eventually.of_forall fun t => (Real.norm_of_nonneg (hBt t)).trans_le (hpoint t)
  refine ⟨hI, hT, ?_⟩
  unfold rootForceBesselMixedSize rootForceMixedSize
  exact Real.rpow_le_rpow (integral_nonneg hBt) (integral_mono hT hti hpoint) (by norm_num)

end NavierStokes
