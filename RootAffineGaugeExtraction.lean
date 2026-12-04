import AffineFrameNormClass
import RootAffineFrameExtraction

open Filter Set
open scoped NNReal Topology

namespace NavierStokes

set_option maxHeartbeats 1800000 in
/-- The determinant-one physical gauges converge on one subsequence of
    their backward strips. The limit gauges keep the original ellipticity
    constants and determinant. -/
theorem exists_ancient_affineGauges_of_bounded_derivative
    {M N : ℝ} (hM : 1 ≤ M) (hN : 1 ≤ N) {length : ℕ → ℝ}
    (hLength : Tendsto length atTop atTop)
    (F : ℕ → ℝ → Space ≃L[ℝ] Space)
    (hGauge : ∀ n t, t ∈ Icc (-(length n)) 0 →
      ‖(F n t).toContinuousLinearMap‖ ≤ M ∧ ‖(F n t).symm.toContinuousLinearMap‖ ≤ N ∧
      LinearMap.det (F n t).toLinearEquiv.toLinearMap = 1)
    (dF : ℕ → ℝ → Space →L[ℝ] Space) (B : ℕ → ℝ≥0)
    (hDeriv : ∀ k n : ℕ, (k : ℝ) ≤ length n → ∀ t ∈ Icc (-(k : ℝ)) 0,
      HasDerivWithinAt (fun r => (F n r).toContinuousLinearMap) (dF n t) (Icc (-(k : ℝ)) 0) t ∧
      ‖dF n t‖ ≤ B k) :
    ∃ (subseq : ℕ → ℕ) (G : ℝ → Space ≃L[ℝ] Space), StrictMono subseq ∧
      Continuous (fun t => (G t).toContinuousLinearMap) ∧
      Continuous (fun t => (G t).symm.toContinuousLinearMap) ∧
      (∀ t, ‖(G t).toContinuousLinearMap‖ ≤ M ∧ ‖(G t).symm.toContinuousLinearMap‖ ≤ N ∧
        LinearMap.det (G t).toLinearEquiv.toLinearMap = 1) ∧
      ∀ k : ℕ, TendstoUniformlyOn
        (fun n t => ((F (subseq n) t).toContinuousLinearMap, (F (subseq n) t).symm.toContinuousLinearMap))
        (fun t => ((G t).toContinuousLinearMap, (G t).symm.toContinuousLinearMap)) atTop (Icc (-(k : ℝ)) 0) := by
  classical
  let X := AffineFrameNormClass M N
  let identity : X := AffineFrameNormClass.ofFrame (ContinuousLinearEquiv.refl ℝ Space)
    (ContinuousLinearMap.norm_id_le.trans hM) (ContinuousLinearMap.norm_id_le.trans hN) LinearMap.det_id
  let frame (n : ℕ) (t : ℝ) : X := if ht : t ∈ Icc (-(length n)) 0 then
    AffineFrameNormClass.ofFrame (F n t) (hGauge n t ht).1 (hGauge n t ht).2.1 (hGauge n t ht).2.2 else identity
  have hFrame (n : ℕ) (t : ℝ) (ht : t ∈ Icc (-(length n)) 0) : (frame n t).frame = F n t := by
    simp only [frame, dif_pos ht, AffineFrameNormClass.frame_ofFrame]
  have hDerivative (k n : ℕ) (hn : (k : ℝ) ≤ length n) (t : ℝ) (ht : t ∈ Icc (-(k : ℝ)) 0) :
      HasDerivWithinAt (fun r => (frame n r).frame.toContinuousLinearMap) (dF n t) (Icc (-(k : ℝ)) 0) t ∧
      ‖dF n t‖ ≤ B k := by
    have hOn : Icc (-(k : ℝ)) 0 ⊆ Icc (-(length n)) 0 := Icc_subset_Icc_left (neg_le_neg hn)
    obtain ⟨hD, hB⟩ := hDeriv k n hn t ht
    exact ⟨hD.congr (fun r hr => congrArg ContinuousLinearEquiv.toContinuousLinearMap (hFrame n r (hOn hr)))
      (congrArg ContinuousLinearEquiv.toContinuousLinearMap (hFrame n t (hOn ht))), hB⟩
  obtain ⟨subseq, G, hMono, hG, hGc, hGic, hLim⟩ := exists_affineFrame_ancient_strips_of_deriv_bound
    (AffineFrameNormClass.frame (M := M) (N := N)) AffineFrameNormClass.continuous_frame
    AffineFrameNormClass.continuous_frame_symm frame hLength dF B hDerivative
  refine ⟨subseq, G, hMono, hGc, hGic, ?_, fun k => ?_⟩
  · intro t
    obtain ⟨x, hx⟩ := hG t
    rw [← hx]
    exact ⟨x.norm_frame_le, x.norm_frame_symm_le, x.det_frame⟩
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hLim k) ε hε,
      tendsto_atTop.mp (hLength.comp hMono.tendsto_atTop) (k : ℝ)] with n hn hnk t ht
    have h := hn t ht
    rw [hFrame (subseq n) t (Icc_subset_Icc_left (neg_le_neg hnk) ht)] at h
    exact h

#print axioms exists_ancient_affineGauges_of_bounded_derivative

end NavierStokes
