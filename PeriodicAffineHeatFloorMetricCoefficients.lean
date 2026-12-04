import PeriodicLowCutoffStoppedDrift
import AffineUniformCoefficientOperators

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "MatrixMap" => (C³ →L[ℂ] C³)
noncomputable local instance : NormedSpace ℝ MatrixMap := NormedSpace.complexToReal
local instance : IsScalarTower ℝ ℂ MatrixMap := IsScalarTower.restrictScalars ℝ ℂ MatrixMap
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal

set_option maxRecDepth 4096 in
set_option maxHeartbeats 9000000 in
/-- At cutoffs bounded by a constant times the (5/9)-power of the root
    scale, all the linear coefficients in the cutoff leakage have the
    decay needed to absorb that work. -/
theorem SolvesOn.exists_periodicAffine_heatFloor_metric_coefficients
    {T ν E D R K₀ : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hR : 0 ≤ R) (hK₀ : 0 ≤ K₀)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hχ₁ : ∀ x, |χ x| ≤ 1)
    (hχ' : ∀ i : Fin 3, ∀ x, |fderiv ℝ χ x (EuclideanSpace.basisFun (Fin 3) ℝ i)| ≤ K₀)
    (hsupp : tsupport χ ⊆ Metric.closedBall 0 R)
    {K : Set V} (hK : IsCompact K) (C : Packet →L[ℝ] Packet) :
    ∃ G₀ ≥ (0 : ℝ), ∃ S₀ ≥ (0 : ℝ), ∃ T₀ ≥ (0 : ℝ), ∃ M₀ ≥ (0 : ℝ), ∃ B₀ ≥ (0 : ℝ),
      ∀ t ∈ Ico 0 T, ∀ scale : ℝˣ, 1 ≤ (scale : ℝ) → ∀ M ≥ 1,
      M ≤ D * (scale : ℝ) ^ (5 / 9 : ℝ) →
      ∀ F : Space ≃L[ℝ] Space, ‖F.toContinuousLinearMap‖ ≤ E →
      ‖F.symm.toContinuousLinearMap‖ ≤ E → ∀ x : Space,
      let v := fun y => u (y, t)
      let A := (scale : ℝ)⁻¹ ^ 2 • fderiv ℝ (periodicLowFrequencyVelocity M v) x
      let ρ := periodicLowCutoffTaylorCoefficients χ hχ hc scale M F x v
      ‖affinePhysicalLeray (affineFrameInverseTranspose F)‖ ≤ G₀ ∧
      ‖affineFramePacketStretch F (A.comp F.toContinuousLinearMap)‖ ≤ S₀ * (scale : ℝ) ^ (-(11 / 18 : ℝ)) ∧
      ‖affineCompactBandDrift hK C ρ‖ ≤ T₀ * (scale : ℝ) ^ (-(19 / 18 : ℝ)) ∧
      (∀ i y, |ρ i y| ≤ M₀ * (scale : ℝ) ^ (-(19 / 18 : ℝ))) ∧
      (∀ y, |schwartzDriftDivergence ρ y| ≤ B₀ * (scale : ℝ) ^ (-(19 / 18 : ℝ))) := by
  obtain ⟨c, hc₀, hstrain⟩ := hu.exists_periodicLowFrequencyVelocity_affine_bounds hν
  obtain ⟨h, hh₀, hhessian⟩ :=
    hu.exists_euclideanParabolicLowVelocity_hessian_bound (L := E) hν hE
  let c₀ := c * D ^ (5 / 2 : ℝ)
  let h₀ := h * D ^ (7 / 2 : ℝ)
  let G₀ := ((‖complexAffineOperator‖ * ‖spatialTranspose‖) * E) ^ 2
  let S₀ := ‖complexAffineOperator‖ * ((‖spatialTranspose‖ * (c₀ * E)) * (‖spatialTranspose‖ * E))
  let M₀ := h₀ * R ^ 2
  let B₀ := 3 * M₀ * K₀
  let T₀ := (9 * (2 * Real.pi) * M₀) * ‖C‖
  have hc₀' : 0 ≤ c₀ := by dsimp only [c₀]; positivity
  have hh₀' : 0 ≤ h₀ := by dsimp only [h₀]; positivity
  have hM₀ : 0 ≤ M₀ := by dsimp only [M₀]; positivity
  refine ⟨G₀, sq_nonneg _, S₀, by dsimp only [S₀]; positivity,
    T₀, by dsimp only [T₀]; positivity, M₀, hM₀, B₀, by dsimp only [B₀]; positivity, ?_⟩
  intro t ht scale hscale M hM hcut F hF hFi x v A ρ
  let q : ℝ := scale
  have hq : 0 < q := zero_lt_one.trans_le hscale
  have hp₁ : q⁻¹ ^ (2 : ℕ) * (q ^ (5 / 9 : ℝ)) ^ (5 / 2 : ℝ) = q ^ (-(11 / 18 : ℝ)) := by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hq.le, ← Real.rpow_mul hq.le,
      ← Real.rpow_add hq]
    norm_num
  have hp₂ : q⁻¹ ^ (3 : ℕ) * (q ^ (5 / 9 : ℝ)) ^ (7 / 2 : ℝ) = q ^ (-(19 / 18 : ℝ)) := by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hq.le, ← Real.rpow_mul hq.le,
      ← Real.rpow_add hq]
    norm_num
  have hM₁ :
      M ^ (5 / 2 : ℝ) ≤ D ^ (5 / 2 : ℝ) * (q ^ (5 / 9 : ℝ)) ^ (5 / 2 : ℝ) := by
    rw [← Real.mul_rpow hD (by positivity)]
    exact Real.rpow_le_rpow (zero_le_one.trans hM) hcut (by norm_num)
  have hM₂ :
      M ^ (7 / 2 : ℝ) ≤ D ^ (7 / 2 : ℝ) * (q ^ (5 / 9 : ℝ)) ^ (7 / 2 : ℝ) := by
    rw [← Real.mul_rpow hD (by positivity)]
    exact Real.rpow_le_rpow (zero_le_one.trans hM) hcut (by norm_num)
  have hA : ‖A‖ ≤ c₀ * q ^ (-(11 / 18 : ℝ)) := by
    calc
      _ = q⁻¹ ^ 2 * ‖fderiv ℝ (periodicLowFrequencyVelocity M v) x‖ := by
        dsimp only [A]
        rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
      _ ≤ q⁻¹ ^ 2 * (c * (D ^ (5 / 2 : ℝ) * (q ^ (5 / 9 : ℝ)) ^ (5 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left ((hstrain t ht M hM x).1.trans (mul_le_mul_of_nonneg_left hM₁ hc₀)) (sq_nonneg _)
      _ = _ := by rw [← hp₁]; dsimp only [c₀]; ring
  have hhess (y : V) (hy : y ∈ Metric.closedBall (0 : V) R) :
      ‖fderiv ℝ (fderiv ℝ (euclideanParabolicLowVelocity q F (periodicLowFrequencyVelocity M v) x)) y‖ ≤
        h₀ * q ^ (-(19 / 18 : ℝ)) := by
    calc
      _ ≤ h * (q⁻¹ ^ 3 * M ^ (7 / 2 : ℝ)) := hhessian t ht q hq M hM F hF hFi x y
      _ ≤ h * (q⁻¹ ^ 3 * (D ^ (7 / 2 : ℝ) * (q ^ (5 / 9 : ℝ)) ^ (7 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM₂ (by positivity)) hh₀
      _ = _ := by rw [← hp₂]; dsimp only [h₀]; ring
  have hG : ‖affinePhysicalLeray (affineFrameInverseTranspose F)‖ ≤ G₀ := by
    simpa only [G₀, sq] using norm_affineFramePhysicalLeray_le_of_bounds F hE hE hF hFi
  have hS : ‖affineFramePacketStretch F (A.comp F.toContinuousLinearMap)‖ ≤
      S₀ * q ^ (-(11 / 18 : ℝ)) := by
    have hbound := norm_affineFramePacketStretch_le_of_jet F (A.comp F.toContinuousLinearMap) A
      (by positivity) hE hE hA hF hFi rfl
    refine hbound.trans_eq ?_
    dsimp only [S₀]
    ring
  obtain ⟨hρ, hdiv⟩ := hu.periodicLowCutoffTaylorCoefficients_bounds_of_hessian ht scale F x
    χ hχ hc (show 0 ≤ h₀ * q ^ (-(19 / 18 : ℝ)) from by positivity) hR hK₀ hχ₁ hχ' hsupp hhess
  have hρ' : ∀ i y, |ρ i y| ≤ M₀ * q ^ (-(19 / 18 : ℝ)) := by
    intro i y
    refine (hρ i y).trans_eq ?_
    dsimp only [M₀]
    ring
  have hB : ∀ y, |schwartzDriftDivergence ρ y| ≤ B₀ * q ^ (-(19 / 18 : ℝ)) := by
    intro y
    refine (hdiv y).trans_eq ?_
    dsimp only [B₀, M₀]
    ring
  have hT : ‖affineCompactBandDrift hK C ρ‖ ≤ T₀ * q ^ (-(19 / 18 : ℝ)) := by
    refine (norm_affineCompactBandDrift_le_of_bounds hK C ρ (by positivity) hρ').trans_eq ?_
    dsimp only [T₀]
    ring
  exact ⟨hG, hS, hT, hρ', hB⟩

end NavierStokes
