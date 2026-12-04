import AncientOrbitExtraction
import AffineMetricEnergy

open Filter Set
open scoped NNReal Topology

namespace NavierStokes

local notation "MatrixMap" => (Space →L[ℝ] Space)

set_option maxHeartbeats 1600000 in
/-- A compact class of root frames with stripwise bounds on their time
    derivatives gives a simultaneous locally uniform limit of the frames
    and their inverses. The limit stays in the same compact class. -/
theorem exists_affineFrame_ancient_strips_of_deriv_bound
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (F : X → Space ≃L[ℝ] Space)
    (hF : Continuous fun x => (F x).toContinuousLinearMap)
    (hFi : Continuous fun x => (F x).symm.toContinuousLinearMap)
    (frame : ℕ → ℝ → X) {length : ℕ → ℝ} (hLength : Tendsto length atTop atTop)
    (dF : ℕ → ℝ → MatrixMap) (B : ℕ → ℝ≥0)
    (hdF : ∀ k n : ℕ, (k : ℝ) ≤ length n → ∀ t ∈ Icc (-(k : ℝ)) 0,
      HasDerivWithinAt (fun r => (F (frame n r)).toContinuousLinearMap) (dF n t) (Icc (-(k : ℝ)) 0) t ∧
      ‖dF n t‖ ≤ B k) :
    ∃ (subseq : ℕ → ℕ) (G : ℝ → Space ≃L[ℝ] Space), StrictMono subseq ∧
      (∀ t, G t ∈ range F) ∧
      Continuous (fun t => (G t).toContinuousLinearMap) ∧
      Continuous (fun t => (G t).symm.toContinuousLinearMap) ∧
      ∀ k : ℕ, TendstoUniformlyOn
        (fun n t => ((F (frame (subseq n) t)).toContinuousLinearMap,
          (F (frame (subseq n) t)).symm.toContinuousLinearMap))
        (fun t => ((G t).toContinuousLinearMap, (G t).symm.toContinuousLinearMap)) atTop (Icc (-(k : ℝ)) 0) := by
  let encode (x : X) : MatrixMap × MatrixMap :=
    ((F x).toContinuousLinearMap, (F x).symm.toContinuousLinearMap)
  let K := range encode
  have hK : IsCompact K := isCompact_range (hF.prodMk hFi)
  obtain ⟨C, hC⟩ := (isCompact_range hFi).isBounded.exists_norm_le
  let u (n : ℕ) (t : ℝ) := encode (frame n t)
  have hu (n : ℕ) (t : ℝ) : u n t ∈ K := mem_range_self _
  have htime (k : ℕ) : UniformEquicontinuous
      (fun (n : {n : ℕ // (k : ℝ) ≤ length n}) (t : Icc (-(k : ℝ)) 0) => u n t) := by
    let M : ℝ≥0 := B k * (1 + (Real.toNNReal C) ^ 2)
    apply LipschitzWith.uniformEquicontinuous _ M
    intro n
    apply LipschitzWith.of_dist_le_mul
    intro s t
    let I := Icc (-(k : ℝ)) 0
    let g (r : ℝ) := F (frame n r)
    let H (r : ℝ) := (g r).symm.toContinuousLinearMap
    have hInv (r : ℝ) : ‖H r‖ ≤ Real.toNNReal C :=
      (hC _ (mem_range_self (frame n r))).trans (le_max_left _ _)
    have hBounds (r : ℝ) (hr : r ∈ I) :
        ‖(dF n r, -(H r).comp ((dF n r).comp (H r)))‖ ≤ M := by
      have hd := (hdF k n n.property r hr).2
      have hProduct : ‖(H r).comp ((dF n r).comp (H r))‖ ≤
          (Real.toNNReal C : ℝ) * ((B k : ℝ) * (Real.toNNReal C : ℝ)) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hInv r)
          ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hd (hInv r)
            (norm_nonneg _) (B k).coe_nonneg)) (norm_nonneg _) (Real.toNNReal C).coe_nonneg)
      rw [Prod.norm_def, norm_neg, max_le_iff]
      have hM : (M : ℝ) = (B k : ℝ) * (1 + (Real.toNNReal C : ℝ) ^ 2) := by
        simp only [M, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one, NNReal.coe_pow]
      rw [hM]
      exact ⟨hd.trans (by nlinarith [mul_nonneg (B k).coe_nonneg (sq_nonneg (Real.toNNReal C : ℝ))]),
        hProduct.trans (by nlinarith [show 0 ≤ (B k : ℝ) from (B k).coe_nonneg])⟩
    have hDeriv (r : ℝ) (hr : r ∈ I) : HasDerivWithinAt (u n)
        (dF n r, -(H r).comp ((dF n r).comp (H r))) I r := by
      have h := (hdF k n n.property r hr).1
      exact h.prodMk (affineFrame_symm_hasDerivWithinAt h)
    rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
    exact (convex_Icc (-(k : ℝ)) 0).norm_image_sub_le_of_norm_hasDerivWithin_le
      hDeriv hBounds t.property s.property
  obtain ⟨subseq, Z, hsubseq, _, hZ⟩ :=
    exists_compact_ancient_orbit_of_uniformEquicontinuous hK hLength u (fun n t _ => hu n t) htime
  have hIn (t : ℝ) (ht : t ≤ 0) : Z t ∈ K := by
    obtain ⟨k, hk⟩ := exists_nat_ge (-t)
    have hwin : t ∈ Icc (-(k : ℝ)) 0 := ⟨neg_le.mp hk, ht⟩
    exact hK.isClosed.mem_of_tendsto ((hZ k).tendsto_at hwin) (Eventually.of_forall fun n => hu _ t)
  choose x hx using fun t : ℝ => hIn (min t 0) (min_le_right t 0)
  let G (t : ℝ) := F (x t)
  have hPair (t : ℝ) : ((G t).toContinuousLinearMap, (G t).symm.toContinuousLinearMap) = Z (min t 0) := hx t
  have hCont : Continuous fun t => ((G t).toContinuousLinearMap, (G t).symm.toContinuousLinearMap) := by
    simpa only [hPair] using Z.continuous.comp (continuous_id.min continuous_const)
  refine ⟨subseq, G, hsubseq, fun _ => mem_range_self _, hCont.fst, hCont.snd, fun k => ?_⟩
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hZ k) ε hε] with n hn t ht
  rw [hPair, min_eq_left ht.2]
  exact hn t ht

#print axioms exists_affineFrame_ancient_strips_of_deriv_bound

end NavierStokes
