import PeriodicAffineTwoLowBudgetBound
import PeriodicRecurrentRegeneratedHull

open MeasureTheory Set

namespace NavierStokes

/-- A common energy budget makes the two-low affine source test small
    on the entire fixed normalized interval at sufficiently large roots. -/
theorem exists_uniform_affineTwoLow_test_small
    {duration E R L budget ε : ℝ} (hduration : 0 ≤ duration) (hE : 1 ≤ E) (hR : 0 ≤ R)
    (hbudget : 0 ≤ budget) (hε : 0 < ε) :
    ∃ Λ ≥ (1 : ℝ), ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) →
      let M := 4 * RecurrentBlockBandExit.heatInputFloor (scale : ℝ)
      ∀ (S : Finset WaveVector), (0 : WaveVector) ∉ S →
        (∀ k ∈ S, frequencyMagnitude k ≤ M) →
      ∀ (origin : ℝ) (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : ℝ → Space → Space),
        (∀ t ∈ Icc 0 duration, ‖(e t).toContinuousLinearMap‖ ≤ E ∧
          ‖(e t).symm.toContinuousLinearMap‖ ≤ E) →
        (∀ t ∈ Icc 0 duration, LinearMap.det (e t).toLinearEquiv.toLinearMap = 1) →
        MovingAffineTestGeometry duration R L e Ψ →
        MovingAffineIntegratedEnergy duration E R budget Ψ →
      ∀ t ∈ Icc 0 duration, ∀ hg : MemLp (fun q => (((scale : ℝ) : ℂ) ^ 2) •
        affineMovingResidualPhysicalTest scale origin M S center e Ψ q)
        2 (ownershipTimeMeasure origin (physicalTime scale origin t)),
        ‖hg.toLp (fun q => (((scale : ℝ) : ℂ) ^ 2) •
          affineMovingResidualPhysicalTest scale origin M S center e Ψ q)‖ ≤ ε := by
  let N := 2 * budget / ε ^ 2 + 1
  let Λ := max 4096 (max (2 * R + 1) (N ^ 2))
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hΛ : 1 ≤ Λ := by dsimp [Λ]; linarith [le_max_left (4096 : ℝ) (max (2 * R + 1) (N ^ 2))]
  refine ⟨Λ, hΛ, ?_⟩
  intro scale hscale M S hS hSupper origin center e Ψ hframe hdet geom energy t ht hg
  let a : ℝ := scale
  have ha₁ : 1 ≤ a := hΛ.trans hscale
  have ha : 0 < a := zero_lt_one.trans_le ha₁
  have ha4096 : 4096 ≤ a := (le_max_left (4096 : ℝ) (max (2 * R + 1) (N ^ 2))).trans hscale
  have haN : N ^ 2 ≤ a := (le_max_right (2 * R + 1) (N ^ 2)).trans
    ((le_max_right (4096 : ℝ) (max (2 * R + 1) (N ^ 2))).trans hscale)
  have hlarge : 2 * R < a := by
    have h := (le_max_left (2 * R + 1) (N ^ 2)).trans
      ((le_max_right (4096 : ℝ) (max (2 * R + 1) (N ^ 2))).trans hscale)
    linarith
  have hsqrt0 : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
  have hsqrt : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha.le
  have hsqrt64 : 64 ≤ Real.sqrt a := by nlinarith
  have hsqrtN : N ≤ Real.sqrt a := by nlinarith
  have hsqrtPos : 0 < Real.sqrt a := by linarith
  have hMformula : M = Real.sqrt a / 64 := by
    dsimp only [M, RecurrentBlockBandExit.heatInputFloor]
    ring
  have hM : 1 ≤ M := by rw [hMformula]; linarith
  have hMscale : M ≤ a := by rw [hMformula]; nlinarith
  have hratio : M / a ≤ (Real.sqrt a)⁻¹ := by
    rw [hMformula]
    apply (div_le_iff₀ ha).mpr
    have hid : a * (Real.sqrt a)⁻¹ = Real.sqrt a := by
      field_simp [hsqrtPos.ne']
      nlinarith [hsqrt]
    rw [mul_comm (Real.sqrt a)⁻¹ a, hid]
    linarith
  have htarget : 2 * budget ≤ ε ^ 2 * Real.sqrt a := by
    have hNlower : 2 * budget / ε ^ 2 ≤ Real.sqrt a := by dsimp only [N] at hsqrtN; linarith
    simpa only [mul_comm] using (div_le_iff₀ (sq_pos_of_pos hε)).mp hNlower
  have hratioBudget : (M / a) * (2 * budget) ≤ ε ^ 2 := by
    calc
      _ ≤ (Real.sqrt a)⁻¹ * (2 * budget) := mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = (2 * budget) / Real.sqrt a := by rw [div_eq_mul_inv, mul_comm]
      _ ≤ ε ^ 2 := (div_le_iff₀ hsqrtPos).mpr (by nlinarith [htarget])
  have hs := norm_sq_affineMovingTwoLowPhysicalTest_le_budget_ratio scale ha₁ hM hMscale hE hR hlarge
    hduration S hS hSupper center e Ψ hframe hdet geom energy ht hg
  exact (sq_le_sq₀ (norm_nonneg _) hε.le).mp (hs.trans hratioBudget)

end NavierStokes
