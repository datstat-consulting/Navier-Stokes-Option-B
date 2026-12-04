import RootLocalResidualTransposition
import RootLocalSourceFirstHit
import FiniteMeasureContinuousMemLp

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace NavierStokes

variable {H S : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [SecondCountableTopology S]

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 3100000 in
/-- Exact transpositions of the forward source and signed quadratic
    work to the same physical source give one ownership-normalized test.
    Unless the reset endpoint is charged, the test has its original
    first crossing strictly inside the local detecting interval. -/
theorem exists_rootLocalResidual_endpoint_or_owned_source
    {a b κ M δ C C₁ C₂ : ℝ} (hab : a ≤ b) (hκ : 0 < κ) (hδ : 0 < δ) (hC : 0 < C)
    (A B : ℝ → H →L[ℝ] H) (hA : ContinuousOn A (Icc a b)) (hB : ContinuousOn B (Icc a b))
    (hCoercive : ∀ t ∈ Icc a b, ∀ z, κ * ‖z‖ ^ 2 ≤ ⟪z, A t z⟫_ℝ)
    (hBound : ∀ t ∈ Icc a b, ‖B t‖ ≤ M)
    (y f quadratic : ℝ → H)
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y (-(A t) (y t) + f t) (Icc a b) t)
    (hf : ContinuousOn f (Icc a b)) (hQuadratic : ContinuousOn quadratic (Icc a b))
    (source : ℝ → S) (hSource : ContinuousOn source (Icc a b))
    (forwardAdjoint quadraticAdjoint : ℝ → H →L[ℝ] S)
    (hF : ContinuousOn forwardAdjoint (Icc a b)) (hQ : ContinuousOn quadraticAdjoint (Icc a b))
    (hFcap : ∀ t ∈ Icc a b, ‖forwardAdjoint t‖ ≤ C₁)
    (hQcap : ∀ t ∈ Icc a b, ‖quadraticAdjoint t‖ ≤ C₂)
    (hForward : ∀ t ∈ Icc a b, ∀ z, ⟪f t, z⟫_ℝ = ⟪source t, forwardAdjoint t z⟫_ℝ)
    (hQuad : ∀ t ∈ Icc a b, ∀ φ, ⟪quadratic t, φ⟫_ℝ = ⟪source t, quadraticAdjoint t φ⟫_ℝ) :
    let μ := (volume : Measure ℝ).restrict (Ioc a b)
    let energy := κ⁻¹ * (M ^ 2 * Real.sqrt (b - a))
    let endpointCap := 1 + Real.sqrt energy
    2 * (C₁ ^ 2 * (κ⁻¹ * energy) + C₂ ^ 2 * Real.sqrt (b - a)) ≤ C ^ 2 →
    ∀ test : Lp H 4 μ, test ∈ rootSmoothResidualTimeTests μ →
    δ ≤ |∫ t, ⟪B t (y t) + quadratic t, test t⟫_ℝ ∂μ| →
    (∃ w : H, ‖w‖ = 1 ∧ δ / (2 * endpointCap) ≤ |⟪y a, w⟫_ℝ|) ∨
    ∃ (φ z : ℝ → H) (q : ℝ),
      (test : ℝ → H) =ᵐ[μ] φ ∧ z b = 0 ∧ q ∈ Ioo a b ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t) - (B t).adjoint (φ t)) (Icc a b) t) ∧
      ∃ c : ℝ, 1 ≤ c ∧
        let G (t : ℝ) := c • (forwardAdjoint t (z t) + quadraticAdjoint t (φ t))
        let ν := (volume : Measure ℝ).restrict (Ioc a q)
        (∃ hG : MemLp G 2 ν, ‖hG.toLp G‖ = C) ∧
        |∫ t in a..q, ⟪source t, G t⟫_ℝ| = c * (δ / 4) ∧
        ∀ t ∈ Ico a q, |∫ τ in a..t, ⟪source τ, G τ⟫_ℝ| < c * (δ / 4) := by
  intro μ energy endpointCap hBudget test hTest hCharge
  obtain ⟨φ, z, hRep, hSmooth, hTerm, hz, _, hZtime, _, hEither⟩ :=
    exists_rootLocalResidual_adjoint_transposition hab hκ hδ A B hA hB hCoercive hBound
      y f quadratic hy hf hQuadratic test hTest hCharge
  rcases hEither with hEndpoint | hWork
  · exact Or.inl hEndpoint
  right
  let g (t : ℝ) := forwardAdjoint t (z t) + quadraticAdjoint t (φ t)
  have hzc : ContinuousOn z (Icc a b) := fun t ht => (hz t ht).continuousWithinAt
  have hφ : ContinuousOn φ (Icc a b) := hSmooth.continuous.continuousOn
  have hUnit : ‖test‖ = 1 := hTest.1
  have hg : ContinuousOn g (Icc a b) := (hF.clm_apply hzc).add (hQ.clm_apply hφ)
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hSupport : ∀ᵐ t ∂μ, t ∈ Icc a b :=
    (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc).mono fun _ ht => Ioc_subset_Icc_self ht
  have hMem : MemLp g 2 μ := memLp_of_continuousOn_compact_support isCompact_Icc hSupport hg 2
  have hzTime : (∫ t in a..b, ‖z t‖ ^ 2) ≤ κ⁻¹ * energy := by
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ hκ).2 (by simpa only [mul_comm] using hZtime)
  have hφTime := integral_sq_rootSmoothResidualTimeTest_le hab test hRep hUnit
  have hPoint (t : ℝ) (ht : t ∈ Icc a b) :
      ‖g t‖ ^ 2 ≤ 2 * (C₁ ^ 2 * ‖z t‖ ^ 2 + C₂ ^ 2 * ‖φ t‖ ^ 2) := by
    have hf₁ := (forwardAdjoint t).le_of_opNorm_le (hFcap t ht) (z t)
    have hf₂ := (quadraticAdjoint t).le_of_opNorm_le (hQcap t ht) (φ t)
    calc
      _ ≤ (C₁ * ‖z t‖ + C₂ * ‖φ t‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add hf₁ hf₂)) 2
      _ ≤ _ := by nlinarith [sq_nonneg (C₁ * ‖z t‖ - C₂ * ‖φ t‖)]
  have hInt₁ : IntervalIntegrable (fun t => C₁ ^ 2 * ‖z t‖ ^ 2) volume a b :=
    ((hzc.norm.pow 2).const_mul (C₁ ^ 2)).intervalIntegrable_of_Icc hab
  have hInt₂ : IntervalIntegrable (fun t => C₂ ^ 2 * ‖φ t‖ ^ 2) volume a b :=
    ((hφ.norm.pow 2).const_mul (C₂ ^ 2)).intervalIntegrable_of_Icc hab
  have hGTime : (∫ t in a..b, ‖g t‖ ^ 2) ≤ C ^ 2 := by
    calc
      _ ≤ ∫ t in a..b, 2 * (C₁ ^ 2 * ‖z t‖ ^ 2 + C₂ ^ 2 * ‖φ t‖ ^ 2) :=
        intervalIntegral.integral_mono_on hab ((hg.norm.pow 2).intervalIntegrable_of_Icc hab)
          ((hInt₁.add hInt₂).const_mul 2) hPoint
      _ ≤ _ := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hInt₁ hInt₂,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        exact (mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left hzTime (sq_nonneg _))
          (mul_le_mul_of_nonneg_left hφTime (sq_nonneg _))) (by norm_num)).trans hBudget
  have hGNorm : (eLpNorm g 2 μ).toReal ≤ C := by
    have hEq : ‖hMem.toLp g‖ ^ 2 = ∫ t in a..b, ‖g t‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le hab, ← integral_sq_norm_lp_eq (hMem.toLp g)]
      exact integral_congr_ae (hMem.coeFn_toLp.mono fun _ ht => congrArg (fun v : S => ‖v‖ ^ 2) ht)
    rw [← Lp.norm_toLp g hMem]
    exact (sq_le_sq₀ (norm_nonneg _) hC.le).mp (hEq.trans_le hGTime)
  have hBalance : (∫ t in a..b, ⟪source t, g t⟫_ℝ) =
      (∫ t in a..b, ⟪f t, z t⟫_ℝ) + ∫ t in a..b, ⟪quadratic t, φ t⟫_ℝ := by
    calc
      _ = ∫ t in a..b, ⟪f t, z t⟫_ℝ + ⟪quadratic t, φ t⟫_ℝ := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hab] at ht
        change ⟪source t, forwardAdjoint t (z t) + quadraticAdjoint t (φ t)⟫_ℝ =
          ⟪f t, z t⟫_ℝ + ⟪quadratic t, φ t⟫_ℝ
        rw [inner_add_right, hForward t ht, hQuad t ht]
      _ = _ := intervalIntegral.integral_add ((hf.inner hzc).intervalIntegrable_of_Icc hab)
        ((hQuadratic.inner hφ).intervalIntegrable_of_Icc hab)
  have hStrict : δ / 4 < |∫ t in a..b, ⟪source t, g t⟫_ℝ| := by
    rw [hBalance]
    exact (show δ / 4 < δ / 2 by linarith).trans_le hWork
  obtain ⟨q, hq, c, hc, hNorm, hCross, hPrior⟩ := exists_first_ownershipNormalized_source_crossing hab
    (by positivity : 0 < δ / 4) hC source g hSource hg hMem hGNorm hStrict
  exact ⟨φ, z, q, hRep, hTerm, hq, hz, c, hc, hNorm, hCross, hPrior⟩

end NavierStokes
