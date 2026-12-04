import HilbertAmplitudeCrossing
import RootLocalSourceFirstHit

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 1450000 in
/-- At the last lower crossing of an adjoint pairing, the exact mild
    balance gives a residual charge or an ownership-normalized source
    first hit. The time bound depends on the scalar decay envelope. -/
theorem exists_uniform_annular_ownedSource_of_decay
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {lower upper C : ℝ} (hLower : 0 < lower) (hGap : lower < upper) (hC : 0 < C)
    (envelope : ℝ → ℝ) (hDecay : Tendsto envelope atTop (𝓝 0)) :
    ∃ S > (0 : ℝ), ∀ {a b : ℝ} {N : ℕ}, a ≤ b → 0 < N →
      ∀ c : ℝ → ℝ, ContinuousOn c (Icc a b) → |c a| < lower → upper ≤ |c b| →
      (∀ t ∈ Icc a b, |c t| ≤ envelope (b - t)) →
      ∀ (source test : ℝ → H) (residual : Fin N → ℝ → ℝ),
        ContinuousOn source (Icc a b) → ContinuousOn test (Icc a b) →
        MemLp test 2 ((volume : Measure ℝ).restrict (Ioc a b)) →
        (eLpNorm test 2 ((volume : Measure ℝ).restrict (Ioc a b))).toReal ≤ C →
        (∀ q ∈ Ioo a b, c b - c q = (∫ t in q..b, ⟪source t, test t⟫_ℝ) + ∑ j, residual j q) →
        ∃ q ∈ Ioo a b, |c q| = lower ∧ (∀ t ∈ Ioc q b, lower < |c t|) ∧ b - q < S ∧
          ((∃ j, (upper - lower) / (2 * (N : ℝ)) ≤ |residual j q|) ∨
            ∃ t ∈ Ioo q b, ∃ k : ℝ, 1 ≤ k ∧
              let G (x : ℝ) := k • test x
              let ν := (volume : Measure ℝ).restrict (Ioc q t)
              (∃ hG : MemLp G 2 ν, ‖hG.toLp G‖ = C) ∧
              |∫ x in q..t, ⟪source x, G x⟫_ℝ| = k * ((upper - lower) / 4) ∧
              (∀ r ∈ Ico q t, |∫ x in q..r, ⟪source x, G x⟫_ℝ| < k * ((upper - lower) / 4))) := by
  obtain ⟨S, hS, hCross⟩ := exists_uniform_lastLower_source_or_residual_of_decay hLower hGap envelope hDecay
  refine ⟨S, hS, ?_⟩
  intro a b N hab hN c hc ha hb hBound source test residual hSource hTest hMem hCap hBalance
  let main (q : ℝ) := ∫ t in q..b, ⟪source t, test t⟫_ℝ
  obtain ⟨q, hq, hLowerEq, hAfter, hWindow, hCase⟩ := hCross hab hN c hc ha hb hBound main residual hBalance
  refine ⟨q, hq, hLowerEq, hAfter, hWindow, ?_⟩
  rcases hCase with hMain | hResidual
  · right
    let μ := (volume : Measure ℝ).restrict (Ioc q b)
    have hRestricted : μ ≤ (volume : Measure ℝ).restrict (Ioc a b) :=
      Measure.restrict_mono (Ioc_subset_Ioc_left hq.1.le) le_rfl
    have hMem' : MemLp test 2 μ := hMem.mono_measure hRestricted
    have hCap' : (eLpNorm test 2 μ).toReal ≤ C :=
      (ENNReal.toReal_mono hMem.eLpNorm_lt_top.ne (eLpNorm_mono_measure (f := test) (p := 2) hRestricted)).trans hCap
    have hSub : Icc q b ⊆ Icc a b := Icc_subset_Icc_left hq.1.le
    have hδ : 0 < (upper - lower) / 4 := by linarith
    have hCharge : (upper - lower) / 4 < |main q| := by linarith only [hMain, hGap]
    exact exists_first_ownershipNormalized_source_crossing hq.2.le hδ hC
      source test (hSource.mono hSub) (hTest.mono hSub) hMem' hCap' hCharge
  · exact Or.inl hResidual

end NavierStokes
