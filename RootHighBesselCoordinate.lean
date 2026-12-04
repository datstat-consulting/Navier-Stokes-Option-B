import AffineSobolevEnergyTest

open Filter MeasureTheory Set

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "L²" F:max => Lp F 2 vol

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- After lowering the Sobolev order by η, the frequencies outside the
    ball of radius R carry the extra weight `(1 + R²)^(-η/2)`. -/
theorem exists_root_highBesselCoordinateOperator
    {η R : ℝ} (hη : 0 ≤ η) (hR : 0 ≤ R) :
    ∃ A : L² F →L[ℝ] L² F,
      ‖A‖ ≤ (1 + R ^ 2) ^ (-η / 2) ∧
      ∀ z : L² F, (A z : V → F) =ᵐ[vol] (Metric.ball (0 : V) R)ᶜ.indicator
        (fun ξ => annularSobolevWeight (-η) ξ • z ξ) := by
  let S := (Metric.ball (0 : V) R)ᶜ
  let c := (1 + R ^ 2) ^ (-η / 2)
  let K (ξ : V) := annularSobolevWeight (-η) ξ • ContinuousLinearMap.id ℝ F
  let K' := S.indicator K
  have hS : MeasurableSet S := Metric.isOpen_ball.measurableSet.compl
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hm : AEStronglyMeasurable K' vol :=
    ((continuous_annularSobolevWeight (-η)).smul continuous_const).aestronglyMeasurable.indicator hS
  have hb : ∀ᵐ ξ ∂vol, ‖K' ξ‖ ≤ c := by
    refine Eventually.of_forall fun ξ => ?_
    by_cases hξ : ξ ∈ S
    · have hd : R ≤ ‖ξ‖ := by
        simpa only [S, Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hξ
      have hbase : 1 + R ^ 2 ≤ 1 + ‖ξ‖ ^ 2 :=
        add_le_add le_rfl (pow_le_pow_left₀ hR hd 2)
      have hw : annularSobolevWeight (-η) ξ ≤ c := by
        have hposR : 0 < 1 + R ^ 2 := by positivity
        have hposξ : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
        have hp := Real.rpow_le_rpow hposR.le hbase (div_nonneg hη (by norm_num : (0 : ℝ) ≤ 2))
        have hi := (inv_le_inv₀ (Real.rpow_pos_of_pos hposξ (η / 2))
          (Real.rpow_pos_of_pos hposR (η / 2))).2 hp
        rw [← Real.rpow_neg hposξ.le, ← Real.rpow_neg hposR.le, ← neg_div] at hi
        exact hi
      rw [show K' ξ = K ξ from Set.indicator_of_mem hξ _, show K ξ = _ from rfl, norm_smul,
        Real.norm_of_nonneg (annularSobolevWeight_pos _ _).le]
      exact (mul_le_of_le_one_right (annularSobolevWeight_pos _ _).le
        ContinuousLinearMap.norm_id_le).trans hw
    · rw [show K' ξ = 0 from Set.indicator_of_notMem hξ _, norm_zero]
      exact hc
  refine ⟨pointwiseL2Operator K' hm hc hb, norm_pointwiseL2Operator_le hm hc hb, fun z => ?_⟩
  filter_upwards [coeFn_pointwiseL2Operator hm hc hb z] with ξ hξ
  change _ = S.indicator (fun ξ => annularSobolevWeight (-η) ξ • z ξ) ξ
  rw [hξ]
  by_cases h : ξ ∈ S
  · simp only [K', K, Set.indicator_of_mem h, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply]
  · simp only [K', Set.indicator_of_notMem h, ContinuousLinearMap.zero_apply]

end NavierStokes
