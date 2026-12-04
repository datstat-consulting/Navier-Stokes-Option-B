import RootPeriodicAffineExpandingCutoff

open Filter MeasureTheory Set
open scoped ContDiff SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- At a fixed normalized guard gap, the cubic exterior estimate for the
    cutoff of radius `√a` is small after a single root-scale threshold. -/
theorem exists_expandingRootCutoff_cubicLeakage_threshold {M d ε : ℝ}
    (hM : 0 ≤ M) (hd : 0 < d) (hε : 0 < ε) :
    ∃ Λ ≥ (1 : ℝ), ∀ a ≥ Λ,
      Real.sqrt (M * (a * (Real.sqrt a) ^ 3) /
        (((2 * Real.pi) * (Real.sqrt a * d / 3)) ^ (3 : ℕ)) ^ 2) ≤ ε := by
  let c := (2 * Real.pi) * (d / 3)
  have hc : 0 < c := mul_pos (by positivity) (div_pos hd (by norm_num))
  let T := M / c ^ 6
  have hT : 0 ≤ T := div_nonneg hM (by positivity)
  let Λ := max 1 ((T / ε ^ 2) ^ 2)
  have hΛ : 1 ≤ Λ := le_max_left (1 : ℝ) ((T / ε ^ 2) ^ 2)
  refine ⟨Λ, hΛ, ?_⟩
  intro a ha
  have ha₁ : 1 ≤ a := hΛ.trans ha
  have ha₀ : 0 < a := zero_lt_one.trans_le ha₁
  let r := Real.sqrt a
  have hr : 0 < r := Real.sqrt_pos.mpr ha₀
  have hLarge : T / ε ^ 2 ≤ r := (Real.le_sqrt (div_nonneg hT (sq_nonneg _)) ha₀.le).mpr
    ((le_max_right (1 : ℝ) ((T / ε ^ 2) ^ 2)).trans ha)
  have hForm : M * (a * r ^ 3) / (((2 * Real.pi) * (r * d / 3)) ^ (3 : ℕ)) ^ 2 = T / r := by
    have hFactor : (2 * Real.pi) * (r * d / 3) = r * c := by dsimp only [c]; ring
    rw [hFactor, show a = r ^ 2 from (Real.sq_sqrt ha₀.le).symm]
    dsimp only [T]
    field_simp [hr.ne', hc.ne']
    <;> ring
  change Real.sqrt (M * (a * r ^ 3) / (((2 * Real.pi) * (r * d / 3)) ^ (3 : ℕ)) ^ 2) ≤ ε
  rw [hForm]
  apply (Real.sqrt_le_iff).mpr
  refine ⟨hε.le, (div_le_iff₀ hr).mpr ?_⟩
  exact ((div_le_iff₀ (sq_pos_of_pos hε)).mp hLarge).trans_eq (mul_comm _ _)

/-- Dilating a fixed plateau eventually covers the full support of the
    cutoff used to read the physical point hit. -/
theorem exists_dilatedSpatialCutoff_plateau_on_compact {K : Set V} (hK : IsCompact K)
    (ψ : 𝓢(V, ℂ)) (hψ : ∀ ξ ∈ Metric.closedBall (0 : V) 1, ψ ξ = 1) :
    ∃ Λ ≥ (1 : ℝ), ∀ a ≥ Λ, ∀ (hRadius : Real.sqrt a ≠ 0), ∀ y ∈ K,
      (dilatedSpatialCutoff ψ (Real.sqrt a) hRadius y).re = 1 := by
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  let B := max 1 R
  have hB : 1 ≤ B := le_max_left _ _
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  refine ⟨B ^ 2, by nlinarith only [hB, sq_nonneg (B - 1)], ?_⟩
  intro a ha hRadius y hy
  have ha₀ : 0 ≤ a := (sq_nonneg B).trans ha
  have hScale := (Real.le_sqrt hB₀ ha₀).mpr ha
  have hRadiusPos : 0 < Real.sqrt a := zero_lt_one.trans_le (hB.trans hScale)
  have hBall : (Real.sqrt a)⁻¹ • y ∈ Metric.closedBall (0 : V) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hRadiusPos.le),
      ← div_eq_inv_mul]
    exact (div_le_one hRadiusPos).mpr
      (((hR y hy).trans (le_max_right _ _)).trans hScale)
  rw [dilatedSpatialCutoff_apply, hψ _ hBall, Complex.one_re]

#print axioms exists_expandingRootCutoff_cubicLeakage_threshold
#print axioms exists_dilatedSpatialCutoff_plateau_on_compact

end NavierStokes
