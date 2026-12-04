import PeriodicAffineHighIntegratedEnergy

open MeasureTheory Set

namespace NavierStokes

/-- A common moving-test budget bounds the high-second-input test by the
    explicit root-to-cutoff ratio. -/
theorem norm_sq_affineMovingHighSecondPhysicalTest_le_budget_ratio
    {duration origin M E R L cutoff budget : ℝ} (scale : ℝˣ) (ha : 1 ≤ (scale : ℝ))
    (hM : 1 ≤ M) (hMscale : M ≤ (scale : ℝ)) (hE : 1 ≤ E) (hR : 0 ≤ R)
    (hlarge : 2 * R < (scale : ℝ)) (hscaleCutoff : (scale : ℝ) ≤ cutoff)
    (hseparate : 2 * M ≤ cutoff) (hduration : 0 ≤ duration) (S : Finset WaveVector)
    (hS : ∀ k ∈ S, cutoff ≤ frequencyMagnitude k)
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : ℝ → Space → Space)
    (hframe : ∀ t ∈ Icc 0 duration, ‖(e t).toContinuousLinearMap‖ ≤ E ∧
      ‖(e t).symm.toContinuousLinearMap‖ ≤ E)
    (hdet : ∀ t ∈ Icc 0 duration, LinearMap.det (e t).toLinearEquiv.toLinearMap = 1)
    (geom : MovingAffineTestGeometry duration R L e Ψ)
    (energy : MovingAffineIntegratedEnergy duration E R budget Ψ) {t : ℝ} (ht : t ∈ Icc 0 duration)
    (hg : MemLp (fun q => (((scale : ℝ) : ℂ) ^ 2) •
      affineMovingResidualPhysicalTest scale origin M S center e Ψ q)
      2 (ownershipTimeMeasure origin (physicalTime scale origin t))) :
    ‖hg.toLp (fun q => (((scale : ℝ) : ℂ) ^ 2) •
      affineMovingResidualPhysicalTest scale origin M S center e Ψ q)‖ ^ 2 ≤
      (2 * (scale : ℝ) / cutoff) * budget := by
  obtain ⟨K, hK, hsmooth, hsupp, _, _⟩ := geom.support
  have hsupp' : ∃ K : Set Space, IsCompact K ∧ ∀ q ∈ Icc 0 duration,
      ContDiff ℝ 1 (Ψ q) ∧ tsupport (Ψ q) ⊆ K :=
    ⟨K, hK, fun q hq => ⟨hsmooth q hq, hsupp q hq⟩⟩
  have hsource := norm_sq_affineMovingHighSecondPhysicalTest_le_energy_ratio scale ha hM hMscale hE hR hlarge
    hscaleCutoff hseparate S hS center e Ψ hframe hdet hsupp' geom.core ht
    (energy.prefix_integrable hduration ht) hg
  have hc : 0 < cutoff := (zero_lt_one.trans_le ha).trans_le hscaleCutoff
  exact hsource.trans (mul_le_mul_of_nonneg_left (energy.prefix_le hduration ht) (by positivity))

/-- At the paper's `C * scale^(3/2)` cutoff, the squared test norm is
    bounded by `2 * budget / (C * sqrt scale)`. -/
theorem norm_sq_affineMovingHighSecondPhysicalTest_le_powerCutoff
    {duration origin M E R L C budget : ℝ} (scale : ℝˣ) (ha : 1 ≤ (scale : ℝ))
    (hM : 1 ≤ M) (hMscale : M ≤ (scale : ℝ)) (hE : 1 ≤ E) (hR : 0 ≤ R)
    (hlarge : 2 * R < (scale : ℝ)) (hC : 2 ≤ C) (hduration : 0 ≤ duration)
    (S : Finset WaveVector)
    (hS : ∀ k ∈ S, C * (scale : ℝ) * Real.sqrt (scale : ℝ) ≤ frequencyMagnitude k)
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : ℝ → Space → Space)
    (hframe : ∀ t ∈ Icc 0 duration, ‖(e t).toContinuousLinearMap‖ ≤ E ∧
      ‖(e t).symm.toContinuousLinearMap‖ ≤ E)
    (hdet : ∀ t ∈ Icc 0 duration, LinearMap.det (e t).toLinearEquiv.toLinearMap = 1)
    (geom : MovingAffineTestGeometry duration R L e Ψ)
    (energy : MovingAffineIntegratedEnergy duration E R budget Ψ) {t : ℝ} (ht : t ∈ Icc 0 duration)
    (hg : MemLp (fun q => (((scale : ℝ) : ℂ) ^ 2) •
      affineMovingResidualPhysicalTest scale origin M S center e Ψ q)
      2 (ownershipTimeMeasure origin (physicalTime scale origin t))) :
    ‖hg.toLp (fun q => (((scale : ℝ) : ℂ) ^ 2) •
      affineMovingResidualPhysicalTest scale origin M S center e Ψ q)‖ ^ 2 ≤
      (2 / (C * Real.sqrt (scale : ℝ))) * budget := by
  let a : ℝ := scale
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hsqrt : 1 ≤ Real.sqrt a := (Real.le_sqrt zero_le_one ha0.le).mpr (by simpa using ha)
  have hC0 : 0 ≤ C := by linarith
  have hfactor : 2 ≤ C * Real.sqrt a := hC.trans (le_mul_of_one_le_right hC0 hsqrt)
  have htwice : 2 * a ≤ C * a * Real.sqrt a := by
    have h := mul_le_mul_of_nonneg_left hfactor ha0.le
    nlinarith only [h]
  have hscaleCutoff : a ≤ C * a * Real.sqrt a := (by linarith : a ≤ 2 * a).trans htwice
  have hseparate : 2 * M ≤ C * a * Real.sqrt a :=
    (mul_le_mul_of_nonneg_left hMscale (by norm_num)).trans htwice
  have h := norm_sq_affineMovingHighSecondPhysicalTest_le_budget_ratio scale ha hM hMscale hE hR hlarge
    hscaleCutoff hseparate hduration S hS center e Ψ hframe hdet geom energy ht hg
  have heq : 2 * a / (C * a * Real.sqrt a) = 2 / (C * Real.sqrt a) := by
    field_simp [ha0.ne']
    <;> ring
  change ‖hg.toLp (fun q => (((scale : ℝ) : ℂ) ^ 2) •
      affineMovingResidualPhysicalTest scale origin M S center e Ψ q)‖ ^ 2 ≤
      (2 * a / (C * a * Real.sqrt a)) * budget at h
  rw [heq] at h
  exact h

end NavierStokes
