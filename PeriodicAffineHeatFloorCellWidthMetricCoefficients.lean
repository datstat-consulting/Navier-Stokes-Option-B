import PeriodicAffineHeatFloorMetricCoefficients

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "axis" => EuclideanSpace.basisFun (Fin 3) ℝ
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- On the actual cutoff of normalized radius `scale / W`, the quadratic
    Taylor remainder and cutoff derivative give the cell-width drift bounds.
    All coefficients are chosen before the root scale and ownership window. -/
theorem SolvesOn.exists_periodicAffine_heatFloor_cellWidth_metric_coefficients
    {T ν E D W : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hE : 0 ≤ E) (hD : 0 ≤ D) (hW : 0 < W)
    (χ : Space → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hχ₁ : ∀ x, |χ x| ≤ 1)
    {K : Set V} (hK : IsCompact K) (C : Packet →L[ℝ] Packet) :
    ∃ G₀ ≥ (0 : ℝ), ∃ S₀ ≥ (0 : ℝ), ∃ T₀ ≥ (0 : ℝ), ∃ M₀ ≥ (0 : ℝ), ∃ B₀ ≥ (0 : ℝ),
      ∀ t ∈ Ico 0 T, ∀ scale : ℝˣ, 1 ≤ (scale : ℝ) → ∀ M ≥ 1,
      M ≤ D * (scale : ℝ) ^ (5 / 9 : ℝ) →
      ∀ F : Space ≃L[ℝ] Space, ‖F.toContinuousLinearMap‖ ≤ E →
      ‖F.symm.toContinuousLinearMap‖ ≤ E → ∀ x : Space,
      let v := fun y => u (y, t)
      let A := (scale : ℝ)⁻¹ ^ 2 • fderiv ℝ (periodicLowFrequencyVelocity M v) x
      let cut : V → ℝ := scaledCutoff ((scale : ℝ) / W) χ ∘ chart
      ∀ (hcutSmooth : ContDiff ℝ ∞ cut) (hcutCompact : HasCompactSupport cut),
      let ρ := periodicLowCutoffTaylorCoefficients cut hcutSmooth hcutCompact scale M F x v
      ‖affinePhysicalLeray (affineFrameInverseTranspose F)‖ ≤ G₀ ∧
      ‖affineFramePacketStretch F (A.comp F.toContinuousLinearMap)‖ ≤ S₀ * (scale : ℝ) ^ (-(11 / 18 : ℝ)) ∧
      ‖affineCompactBandDrift hK C ρ‖ ≤ T₀ * (scale : ℝ) ^ (17 / 18 : ℝ) ∧
      (∀ i y, |ρ i y| ≤ M₀ * (scale : ℝ) ^ (17 / 18 : ℝ)) ∧
      (∀ y, |schwartzDriftDivergence ρ y| ≤ B₀ * (scale : ℝ) ^ (-(1 / 18 : ℝ))) := by
  let b : V → ℝ := χ ∘ chart
  have hbs : ContDiff ℝ ∞ b := hχ.comp chart.contDiff
  have hbc : HasCompactSupport b := hc.comp_homeomorph chart.toHomeomorph
  obtain ⟨R, hR⟩ := hbc.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨J, hJ⟩ := hbc.exists_bound_of_continuousOn (hbs.continuous_fderiv (by simp)).continuousOn
  let R₀ := max 0 R
  let K₀ := max 0 J
  have hR₀ : 0 ≤ R₀ := le_max_left _ _
  have hK₀ : 0 ≤ K₀ := le_max_left _ _
  have hRbound (y : V) (hy : y ∈ tsupport b) : ‖y‖ ≤ R₀ := (hR y hy).trans (le_max_right _ _)
  have hbSupp : tsupport b ⊆ Metric.closedBall 0 R₀ := fun y hy => by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hRbound y hy
  have hbBound (y : V) : ‖fderiv ℝ b y‖ ≤ K₀ := by
    by_cases hy : y ∈ tsupport b
    · exact (hJ y hy).trans (le_max_right _ _)
    · rw [fderiv_of_notMem_tsupport ℝ hy, norm_zero]
      exact hK₀
  have hbAxis (i : Fin 3) (y : V) : |fderiv ℝ b y (axis i)| ≤ K₀ := by
    have h := (fderiv ℝ b y).le_opNorm (axis i)
    rw [Real.norm_eq_abs, OrthonormalBasis.norm_eq_one, mul_one] at h
    exact h.trans (hbBound y)
  obtain ⟨G₀, hG₀, S₀, hS₀, _, _, _, _, _, _, hGS⟩ :=
    hu.exists_periodicAffine_heatFloor_metric_coefficients hν hE hD hR₀ hK₀ b hbs hbc
      (fun y => hχ₁ (chart y)) hbAxis hbSupp hK C
  obtain ⟨H, hH, hHess⟩ := hu.exists_euclideanParabolicLowVelocity_hessian_bound (L := E) hν hE
  let H₀ := H * D ^ (7 / 2 : ℝ)
  let M₀ := H₀ * (R₀ / W) ^ 2
  let B₀ := 3 * (M₀ * (K₀ * W))
  let T₀ := (9 * (2 * Real.pi) * M₀) * ‖C‖
  have hH₀ : 0 ≤ H₀ := by dsimp only [H₀]; positivity
  have hM₀ : 0 ≤ M₀ := by dsimp only [M₀]; positivity
  refine ⟨G₀, hG₀, S₀, hS₀, T₀, by dsimp only [T₀]; positivity,
    M₀, hM₀, B₀, by dsimp only [B₀]; positivity, ?_⟩
  intro t ht scale hscale M hM hMScale F hF hFi x v A cut hcutSmooth hcutCompact ρ
  obtain ⟨hG, hS, _⟩ := hGS t ht scale hscale M hM hMScale F hF hFi x
  let q : ℝ := scale
  have hq : 0 < q := zero_lt_one.trans_le hscale
  let r := q / W
  have hr : 0 < r := div_pos hq hW
  let L : V →L[ℝ] V := r⁻¹ • ContinuousLinearMap.id ℝ V
  have hL (y : V) : L y = r⁻¹ • y := rfl
  have hcut : cut = b ∘ L := by
    funext y
    change χ (r⁻¹ • chart y) = χ (chart (L y))
    rw [hL, map_smul]
  have hSuppL : tsupport cut ⊆ L ⁻¹' tsupport b := by
    rw [hcut]
    apply closure_minimal _ ((isClosed_tsupport b).preimage L.continuous)
    exact fun y hy => subset_tsupport b (show b (L y) ≠ 0 from hy)
  have hSupp : tsupport cut ⊆ Metric.closedBall 0 (r * R₀) := by
    intro y hy
    have hb := hRbound (L y) (hSuppL hy)
    have hNorm : ‖L y‖ = r⁻¹ * ‖y‖ := by rw [hL, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    rw [hNorm, ← div_eq_inv_mul, div_le_iff₀ hr] at hb
    simpa only [Metric.mem_closedBall, dist_zero_right, mul_comm] using hb
  have hDcut (i : Fin 3) (y : V) : |fderiv ℝ cut y (axis i)| ≤ r⁻¹ * K₀ := by
    rw [hcut, (((hbs.differentiable (by simp) (L y)).hasFDerivAt).comp y L.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, hL (axis i), map_smul, smul_eq_mul, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hr.le)]
    exact mul_le_mul_of_nonneg_left (hbAxis i (L y)) (inv_nonneg.mpr hr.le)
  have hPow : q⁻¹ ^ (3 : ℕ) * (q ^ (5 / 9 : ℝ)) ^ (7 / 2 : ℝ) = q ^ (-(19 / 18 : ℝ)) := by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hq.le, ← Real.rpow_mul hq.le, ← Real.rpow_add hq]
    norm_num
  have hMpow : M ^ (7 / 2 : ℝ) ≤ D ^ (7 / 2 : ℝ) * (q ^ (5 / 9 : ℝ)) ^ (7 / 2 : ℝ) := by
    rw [← Real.mul_rpow hD (by positivity)]
    exact Real.rpow_le_rpow (zero_le_one.trans hM) hMScale (by norm_num)
  have hhess (y : V) (_ : y ∈ Metric.closedBall (0 : V) (r * R₀)) :
      ‖fderiv ℝ (fderiv ℝ (euclideanParabolicLowVelocity q F (periodicLowFrequencyVelocity M v) x)) y‖ ≤
        H₀ * q ^ (-(19 / 18 : ℝ)) := by
    calc
      _ ≤ H * (q⁻¹ ^ 3 * M ^ (7 / 2 : ℝ)) := hHess t ht q hq M hM F hF hFi x y
      _ ≤ H * (q⁻¹ ^ 3 * (D ^ (7 / 2 : ℝ) * (q ^ (5 / 9 : ℝ)) ^ (7 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMpow (by positivity)) hH
      _ = _ := by rw [← hPow]; dsimp only [H₀]; ring
  obtain ⟨hρ, hDiv⟩ := hu.periodicLowCutoffTaylorCoefficients_bounds_of_hessian (M := M) ht scale F x
    cut hcutSmooth hcutCompact (mul_nonneg hH₀ (Real.rpow_nonneg hq.le _))
    (mul_nonneg hr.le hR₀) (mul_nonneg (inv_nonneg.mpr hr.le) hK₀)
    (fun y => hχ₁ (r⁻¹ • chart y)) hDcut hSupp hhess
  have hAmplitude : (H₀ * q ^ (-(19 / 18 : ℝ))) * (r * R₀) ^ 2 = M₀ * q ^ (17 / 18 : ℝ) := by
    have h := Real.rpow_add hq (-(19 / 18 : ℝ)) 2
    norm_num at h
    calc
      _ = M₀ * ((q ^ (-(19 / 18 : ℝ))) * q ^ 2) := by
        rw [show r * R₀ = q * (R₀ / W) by dsimp only [r]; ring, mul_pow]
        dsimp only [M₀]
        ring
      _ = _ := by rw [← h]
  have hDivergence : (q ^ (17 / 18 : ℝ)) * r⁻¹ = W * q ^ (-(1 / 18 : ℝ)) := by
    have h := Real.rpow_add hq (17 / 18 : ℝ) (-1)
    norm_num at h
    rw [Real.rpow_neg_one] at h
    rw [show r⁻¹ = W * q⁻¹ by dsimp only [r]; rw [inv_div, div_eq_mul_inv]]
    have hReorder : (q ^ (17 / 18 : ℝ)) * (W * q⁻¹) = W * ((q ^ (17 / 18 : ℝ)) * q⁻¹) := by ring
    rw [hReorder, ← h]
  have hρ' (i : Fin 3) (y : V) : |ρ i y| ≤ M₀ * q ^ (17 / 18 : ℝ) := (hρ i y).trans_eq hAmplitude
  have hDiv' (y : V) : |schwartzDriftDivergence ρ y| ≤ B₀ * q ^ (-(1 / 18 : ℝ)) := by
    refine (hDiv y).trans_eq ?_
    rw [hAmplitude]
    calc
      _ = 3 * (M₀ * K₀ * ((q ^ (17 / 18 : ℝ)) * r⁻¹)) := by ring
      _ = _ := by rw [hDivergence]; dsimp only [B₀]; ring
  have hT' : ‖affineCompactBandDrift hK C ρ‖ ≤ T₀ * q ^ (17 / 18 : ℝ) := by
    refine (norm_affineCompactBandDrift_le_of_bounds hK C ρ (by positivity) hρ').trans_eq ?_
    dsimp only [T₀]
    ring
  exact ⟨hG, hS, hT', hρ', hDiv'⟩

#print axioms SolvesOn.exists_periodicAffine_heatFloor_cellWidth_metric_coefficients

end NavierStokes
