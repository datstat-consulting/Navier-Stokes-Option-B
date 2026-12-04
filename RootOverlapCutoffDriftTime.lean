import AffineDriftCommutator

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Packet" => AffinePacketVectorL2

local instance : Fact (1 ≤ (4 / 3 : ℝ≥0∞)) := ⟨by
  apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.div_ne_top (by simp) (by norm_num))).mp
  norm_num [ENNReal.toReal_div]⟩

set_option maxHeartbeats 1000000 in
/-- The signed cutoff transport of a collar overlap is linear in the
    discrepancy and has one root time bound for all registry tests. -/
theorem exists_memLp_rootOverlapCutoffDrift
    {μ : Measure ℝ} [IsFiniteMeasure μ] {s A M B : ℝ}
    (hs : 1 ≤ s) (hA : 0 ≤ A) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (ρ : ℝ → Fin 3 → 𝓢(V, ℝ)) (hρ : Continuous ρ)
    (hbound : ∀ t i x, |ρ t i x| ≤ M)
    (hdiv : ∀ t x, |schwartzDriftDivergence (ρ t) x| ≤ B)
    (U W : ℝ → Packet) (hU : AEStronglyMeasurable U μ) (hW : AEStronglyMeasurable W μ)
    (hsmall : ∀ᵐ t ∂μ, ‖U t - W t‖ ≤ A) :
    let Q (t : ℝ) := besselSchwartzDrift s hs (ρ t) hM hB (hbound t) (hdiv t)
    let R (t : ℝ) := Q t (U t - W t)
    (∀ t, R t = Q t (U t) - Q t (W t)) ∧
    ∃ hR : MemLp R (4 / 3) μ,
      ‖hR.toLp R‖ ≤ (((3 * (2 * Real.pi)) * M + B) * A) * (μ univ).toReal ^ (3 / 4 : ℝ) := by
  intro Q R
  have hZ := hU.sub hW
  let ev (x : ℝ × Packet) := Q x.1 x.2
  have he : Continuous ev :=
    continuous_besselSchwartzDrift_apply hs (hρ.comp continuous_fst) hM hB
      (fun t => hbound t.1) (fun t => hdiv t.1) continuous_snd
  have hpath : AEStronglyMeasurable (fun t : ℝ => (t, U t - W t)) μ :=
    continuous_id.aestronglyMeasurable.prodMk hZ
  have hm : AEStronglyMeasurable R μ := by
    change AEStronglyMeasurable (ev ∘ fun t : ℝ => (t, U t - W t)) μ
    exact he.comp_aestronglyMeasurable hpath
  let C := (3 * (2 * Real.pi)) * M + B
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hCcap : 0 ≤ C * A := mul_nonneg hC hA
  have hRcap : ∀ᵐ t ∂μ, ‖R t‖ ≤ C * A := by
    filter_upwards [hsmall] with t ht
    exact ((Q t).le_of_opNorm_le (norm_besselSchwartzDrift_le hs (ρ t) hM hB (hbound t) (hdiv t))
      (U t - W t)).trans (mul_le_mul_of_nonneg_left ht hC)
  have hR : MemLp R (4 / 3) μ := MemLp.of_bound hm (C * A) hRcap
  refine ⟨fun t => (Q t).map_sub _ _, hR, ?_⟩
  change ‖hR.toLp R‖ ≤ C * A * (μ univ).toReal ^ (3 / 4 : ℝ)
  by_cases hzero : μ = 0
  · simp [Lp.norm_toLp, hzero]
  have hb := eLpNorm_mono_ae (f := R) (g := fun _ : ℝ => C * A) (p := 4 / 3) (μ := μ)
    (hRcap.mono fun _ ht => ht.trans_eq (Real.norm_of_nonneg hCcap).symm)
  have hnorm : eLpNorm (fun _ : ℝ => C * A) (4 / 3) μ =
      ENNReal.ofReal (C * A) * (μ univ) ^ (3 / 4 : ℝ) := by
    rw [eLpNorm_const _ (by norm_num : (4 / 3 : ℝ≥0∞) ≠ 0) hzero,
      ← ofReal_norm, Real.norm_of_nonneg hCcap]
    norm_num [ENNReal.toReal_div]
  rw [hnorm] at hb
  have hfinite : ENNReal.ofReal (C * A) * (μ univ) ^ (3 / 4 : ℝ) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ univ))
  simpa only [Lp.norm_toLp, ENNReal.toReal_mul, ENNReal.toReal_ofReal hCcap, ← ENNReal.toReal_rpow]
    using ENNReal.toReal_mono hfinite hb

end NavierStokes
