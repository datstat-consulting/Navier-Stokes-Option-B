import RootProjectedDetectorRetention
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

open Filter MeasureTheory Set
open scoped ContDiff ENNReal SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
local notation "vol" => (volume : Measure V)

set_option maxHeartbeats 1500000 in
/-- The fixed terminal phase ball lies in a smooth collar centered at
    the root. The entire collar uses at most the squared energy cap on
    the marked projected shell, independently of the physical input. -/
theorem exists_rootDetector_rootCollar_plateau_budget
    (p : V → ℝ) (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1)
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1)
    {r M : ℝ} (hr : 0 < r) :
    let B := Metric.closedBall (0 : V × V) r
    let T := Metric.closedBall (0 : V) (r + 1) ×ˢ Metric.closedBall (0 : V) (r + 1)
    ∃ a : V × V → ℝ, ContDiff ℝ ∞ a ∧ MeasurableSet T ∧
      (∀ z, a z ∈ Icc (0 : ℝ) 1) ∧ (∀ z ∈ B, a z = 1) ∧ (∀ z ∉ T, a z = 0) ∧
      ∀ u : Packet, ‖rootFrequencyProjectedForce p hp hb u‖ ≤ M →
        (∫ z in T, ‖rootVelocityPacketAnalysis p hp hb ψ hψ u z‖ ^ 2 ∂((vol).prod vol)) ≤ M ^ 2 := by
  intro B T
  let b : ContDiffBump (0 : V) := ⟨r, r + 1, hr, lt_add_one r⟩
  let a (z : V × V) := b z.1 * b z.2
  have hT : MeasurableSet T := measurableSet_closedBall.prod measurableSet_closedBall
  refine ⟨a, (b.contDiff.comp contDiff_fst).mul (b.contDiff.comp contDiff_snd), hT, ?_, ?_, ?_, ?_⟩
  · intro z
    refine ⟨mul_nonneg b.nonneg b.nonneg, ?_⟩
    calc
      a z ≤ 1 * b z.2 := mul_le_mul_of_nonneg_right b.le_one b.nonneg
      _ ≤ 1 := by rw [one_mul]; exact b.le_one
  · intro z hz
    change dist z (0 : V × V) ≤ r at hz
    have h : max (dist z.1 0) (dist z.2 0) ≤ r := hz
    have h₁ : z.1 ∈ Metric.closedBall (0 : V) b.rIn := (le_max_left _ _).trans h
    have h₂ : z.2 ∈ Metric.closedBall (0 : V) b.rIn := (le_max_right _ _).trans h
    simp only [a, b.one_of_mem_closedBall h₁, b.one_of_mem_closedBall h₂, mul_one]
  · intro z hz
    have hZero (x : V) (hx : x ∉ Metric.closedBall (0 : V) (r + 1)) : b x = 0 := by
      have hx' : x ∉ Function.support b := by
        rw [b.support_eq]
        exact fun h => hx (Metric.ball_subset_closedBall h)
      simpa only [Function.mem_support, not_not] using hx'
    by_cases h₁ : z.1 ∈ Metric.closedBall (0 : V) (r + 1)
    · have h₂ : z.2 ∉ Metric.closedBall (0 : V) (r + 1) := fun hz₂ => hz ⟨h₁, hz₂⟩
      simp only [a, hZero z.2 h₂, mul_zero]
    · simp only [a, hZero z.1 h₁, zero_mul]
  · intro u hu
    let w := rootVelocityPacketAnalysis p hp hb ψ hψ u
    have hI : Integrable (fun z => ‖w z‖ ^ 2) ((vol).prod vol) :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w)).mp (Lp.memLp w)
    have hNorm : ‖w‖ ≤ M := by
      dsimp only [w]
      rw [rootVelocityPacketAnalysis_eq_unweighted_projected]
      exact (norm_rootDetectorAnalysis_le _ _ _ _ _ _).trans hu
    calc
      _ ≤ ∫ z, ‖w z‖ ^ 2 ∂((vol).prod vol) :=
        integral_mono_measure Measure.restrict_le_self (Eventually.of_forall fun _ => sq_nonneg _) hI
      _ = ‖w‖ ^ 2 := integral_sq_norm_lp_eq w
      _ ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hNorm 2

#print axioms exists_rootDetector_rootCollar_plateau_budget

end NavierStokes
