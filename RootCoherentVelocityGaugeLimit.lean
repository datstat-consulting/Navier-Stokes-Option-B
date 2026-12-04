import RootAffineGaugeExtraction
import RootPhysicalGaugeDerivativeInterval

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace NavierStokes

local notation "Tensor" => SpatialGradientTensor
local notation "MatrixMap" => (Space →L[ℝ] Space)
local notation "Frame" => (Space ≃L[ℝ] Space)
local notation "Packet" => AffinePacketVectorL2

private noncomputable abbrev framePair (F : ℝ → Frame) (t : ℝ) : MatrixMap × MatrixMap :=
  ((F t).toContinuousLinearMap, (F t).symm.toContinuousLinearMap)

set_option maxHeartbeats 2100000 in
/-- Refine the strongly convergent velocity sequence until the same indices
    give continuous affine gauges and weak limits of their physical derivatives
    on every bounded backward interval. -/
theorem exists_coherent_ancientVelocity_gaugeLimit
    {M N : ℝ} (hM : 1 ≤ M) (hN : 1 ≤ N) {length : ℕ → ℝ}
    (hLength : Tendsto length atTop atTop)
    (u : ℕ → ℝ → Packet) (w : ℝ → Packet)
    (hU : ∀ k : ℕ, TendstoUniformlyOn u w atTop (Icc (-(k : ℝ)) 0))
    (F : ℕ → ℝ → Frame) (dF : ℕ → ℝ → MatrixMap) (B : ℕ → ℝ≥0)
    (hGauge : ∀ n t, t ∈ Icc (-(length n)) 0 →
      ‖(F n t).toContinuousLinearMap‖ ≤ M ∧ ‖(F n t).symm.toContinuousLinearMap‖ ≤ N ∧
        LinearMap.det (F n t).toLinearEquiv.toLinearMap = 1)
    (hDeriv : ∀ n t, t ∈ Icc (-(length n)) 0 →
      HasDerivWithinAt (fun r => (F n r).toContinuousLinearMap) (dF n t)
        (Icc (-(length n)) 0) t)
    (hDcont : ∀ n, ContinuousOn (dF n) (Icc (-(length n)) 0))
    (hDcap : ∀ k n : ℕ, (k : ℝ) ≤ length n → ∀ t ∈ Icc (-(k : ℝ)) 0, ‖dF n t‖ ≤ B k) :
    ∃ (subseq : ℕ → ℕ) (G : ℝ → Frame) (dG : ℝ → Tensor),
      StrictMono subseq ∧ Continuous (fun t => (G t).toContinuousLinearMap) ∧
      Continuous (fun t => (G t).symm.toContinuousLinearMap) ∧ StronglyMeasurable dG ∧
      (∀ t, ‖(G t).toContinuousLinearMap‖ ≤ M ∧ ‖(G t).symm.toContinuousLinearMap‖ ≤ N ∧
        LinearMap.det (G t).toLinearEquiv.toLinearMap = 1) ∧
      (∀ k : ℕ, TendstoUniformlyOn (u ∘ subseq) w atTop (Icc (-(k : ℝ)) 0)) ∧
      (∀ k : ℕ, TendstoUniformlyOn (fun n => framePair (F (subseq n)))
        (framePair G) atTop (Icc (-(k : ℝ)) 0)) ∧
      (∀ a b, a ≤ b → b ≤ 0 → (G b).toContinuousLinearMap - (G a).toContinuousLinearMap =
        ∫ t in a..b, spatialGradientTensorEquiv.symm (dG t)) ∧
      ∀ a b : ℝ, b ≤ 0 →
        let μ := (volume : Measure ℝ).restrict (Ioc a b)
        ∃ (d : ℕ → Lp Tensor 2 μ) (d₀ : Lp Tensor 2 μ) (C : ℝ),
          (∀ᶠ n in atTop, ‖d n‖ ≤ C) ∧
          (∀ test : Lp Tensor 2 μ, Tendsto (fun n => ⟪test, d n⟫_ℝ) atTop (𝓝 ⟪test, d₀⟫_ℝ)) ∧
          (∀ᶠ n in atTop, ∀ᵐ t ∂μ, dF (subseq n) t = spatialGradientTensorEquiv.symm (d n t)) ∧
          (∀ᵐ t ∂μ, spatialGradientTensorEquiv.symm (dG t) = spatialGradientTensorEquiv.symm (d₀ t)) := by
  have hDStrip (k n : ℕ) (hn : (k : ℝ) ≤ length n) (t : ℝ) (ht : t ∈ Icc (-(k : ℝ)) 0) :
      HasDerivWithinAt (fun r => (F n r).toContinuousLinearMap) (dF n t) (Icc (-(k : ℝ)) 0) t ∧
      ‖dF n t‖ ≤ B k := by
    have hSub : Icc (-(k : ℝ)) 0 ⊆ Icc (-(length n)) 0 := Icc_subset_Icc_left (neg_le_neg hn)
    exact ⟨(hDeriv n t (hSub ht)).mono hSub, hDcap k n hn t ht⟩
  obtain ⟨g, G, hg, hGc, hGic, hGdet, hGpair⟩ :=
    exists_ancient_affineGauges_of_bounded_derivative hM hN hLength F hGauge dF B hDStrip
  have hG (k : ℕ) : TendstoUniformlyOn
      (fun n t => (F (g n) t).toContinuousLinearMap)
      (fun t => (G t).toContinuousLinearMap) atTop (Icc (-(k : ℝ)) 0) :=
    uniformContinuous_fst.comp_tendstoUniformlyOn (hGpair k)
  obtain ⟨r, dG, hr, hMeas, hD, hD₀, hWeak, hPrimitive⟩ :=
    exists_physicalAffineGaugeDerivative_of_uniformGauges (hLength.comp hg.tendsto_atTop)
      (F ∘ g) G (dF ∘ g) (fun k => (B k : ℝ)) hG
      (fun n => hDeriv (g n)) (fun n => hDcont (g n)) (fun k n => hDcap k (g n))
  let subseq := g ∘ r
  have hs : StrictMono subseq := hg.comp hr
  refine ⟨subseq, G, dG, hs, hGc, hGic, hMeas, hGdet, ?_, ?_, hPrimitive, ?_⟩
  · intro k
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    exact hs.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp (hU k) ε hε)
  · intro k
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    exact hr.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp (hGpair k) ε hε)
  · intro a b hb
    exact exists_rootPhysicalGaugeDerivative_weak_on_interval (hLength.comp hs.tendsto_atTop)
      (dF ∘ subseq) dG (fun k => (B k : ℝ)) (fun k n => hDcap k (subseq n))
      (fun n => hD (r n)) hD₀ hWeak hb

#print axioms exists_coherent_ancientVelocity_gaugeLimit

end NavierStokes
