import LacunaryCompactness
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Compactness of synthesis on a bounded phase region

On a compact phase set, finitely many atoms approximate the full atom
family. The orthogonal complement of their span sees only that error,
which bounds the synthesis of every bounded `L²` coefficient field.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

private theorem norm_restrictL2_le {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} (h : μ ≤ ν) (g : Lp ℂ 2 ν) : ‖restrictL2 h g‖ ≤ ‖g‖ := by
  change ‖((Lp.memLp g).mono_measure h).toLp g‖ ≤ ‖g‖
  rw [Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_lt_top g).ne (eLpNorm_mono_measure _ h)

private theorem inner_adjoint_of_phase_support {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {μ : Measure X}
    (A : H →L[ℂ] Lp ℂ 2 μ) {K : Set X} (hK : MeasurableSet K)
    (g : Lp ℂ 2 μ) (hg : ∀ᵐ z ∂μ, z ∉ K → g z = 0) (w : H) :
    ⟪A.adjoint g, w⟫_ℂ = ⟪restrictL2 Measure.restrict_le_self g,
      restrictL2 (μ := μ.restrict K) Measure.restrict_le_self (A w)⟫_ℂ := by
  rw [A.adjoint_inner_left, L2.inner_def, L2.inner_def, ← integral_indicator hK]
  apply integral_congr_ae
  filter_upwards [hg, ae_imp_of_ae_restrict (restrictL2_ae (μ := μ.restrict K) Measure.restrict_le_self g),
    ae_imp_of_ae_restrict (restrictL2_ae (μ := μ.restrict K) Measure.restrict_le_self (A w))] with z hz hgr hwr
  by_cases hzK : z ∈ K
  · rw [indicator_of_mem hzK, hgr hzK, hwr hzK]
  · rw [indicator_of_notMem hzK, hz hzK, inner_zero_left]

set_option maxHeartbeats 950000 in
/-- A continuous atom family on a compact phase set gives a precompact
    synthesis range for bounded coefficients supported in that set. -/
theorem isCompact_closure_restricted_packet_adjoint {X H : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {K : Set X} (hK : IsCompact K)
    (A : H →L[ℂ] Lp ℂ 2 μ) {atom : X → H} (hcont : ContinuousOn atom K)
    (hpair : ∀ w : H, ∀ᵐ z ∂μ.restrict K, A w z = ⟪atom z, w⟫_ℂ) (B : ℝ) :
    IsCompact (closure (A.adjoint '' {g : Lp ℂ 2 μ | ‖g‖ ≤ B ∧ ∀ᵐ z ∂μ, z ∉ K → g z = 0})) := by
  classical
  let μK := μ.restrict K
  letI : IsFiniteMeasure μK := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hμ : μK ≤ μ := Measure.restrict_le_self
  let D := (↑(measureUnivNNReal μK) : ℝ) ^ (2 : ℝ)⁻¹
  have hD : 0 ≤ D := Real.rpow_nonneg (NNReal.coe_nonneg _) _
  let C := max B 0 * D
  have hC : 0 ≤ C := mul_nonneg (le_max_right _ _) hD
  refine isCompact_iff_totallyBounded_isComplete.mpr ⟨TotallyBounded.closure ?_, isClosed_closure.isComplete⟩
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  let δ := (ε / 4) / (C + 1)
  have hden : 0 < C + 1 := by positivity
  have hδ : 0 < δ := div_pos (by positivity) hden
  obtain ⟨centers, _, hfin, hcover⟩ :=
    Metric.finite_approx_of_totallyBounded (hK.image_of_continuousOn hcont).totallyBounded δ hδ
  let P := Submodule.span ℂ centers
  letI : FiniteDimensional ℂ P := FiniteDimensional.span_of_finite ℂ hfin
  letI : ProperSpace P := FiniteDimensional.proper ℂ P
  have hperp (w : H) (hw : w ∈ Pᗮ) : ‖restrictL2 hμ (A w)‖ ≤ D * (δ * ‖w‖) := by
    have hrep := restrictL2_ae hμ (A w)
    refine Lp.norm_le_of_ae_bound (mul_nonneg hδ.le (norm_nonneg _)) ?_
    filter_upwards [hrep, hpair w, ae_restrict_mem hK.isClosed.measurableSet] with z hz hAz hzK
    obtain ⟨e, he, hdist⟩ := mem_iUnion₂.mp (hcover (mem_image_of_mem atom hzK))
    have hzero := Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span he) hw
    rw [hz, hAz, ← sub_zero ⟪atom z, w⟫_ℂ, ← hzero, ← inner_sub_left]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      (by simpa only [dist_eq_norm] using (Metric.mem_ball.mp hdist).le) (norm_nonneg _))
  have herror (g : Lp ℂ 2 μ) (hgB : ‖g‖ ≤ B) (hg : ∀ᵐ z ∂μ, z ∉ K → g z = 0) :
      ‖A.adjoint g - P.starProjection (A.adjoint g)‖ ≤ C * δ := by
    let v := A.adjoint g
    let w := v - P.starProjection v
    change ‖w‖ ≤ C * δ
    have hw : w ∈ Pᗮ := Submodule.sub_starProjection_mem_orthogonal v
    have hPv : P.starProjection v ∈ P := by rw [Submodule.starProjection_apply]; exact (P.orthogonalProjection v).property
    have hwv : ⟪v, w⟫_ℂ = ⟪w, w⟫_ℂ := by
      rw [show v = w + P.starProjection v from (sub_add_cancel v (P.starProjection v)).symm,
        inner_add_left, Submodule.inner_right_of_mem_orthogonal hPv hw, add_zero]
    have hsq : ‖w‖ ^ 2 ≤ (C * δ) * ‖w‖ := by
      calc
        _ = ‖⟪v, w⟫_ℂ‖ := by rw [hwv, inner_self_eq_norm_sq_to_K]; simp
        _ = ‖⟪restrictL2 hμ g, restrictL2 hμ (A w)⟫_ℂ‖ := by
          rw [show v = A.adjoint g from rfl, inner_adjoint_of_phase_support A hK.isClosed.measurableSet g hg w]
        _ ≤ ‖restrictL2 hμ g‖ * ‖restrictL2 hμ (A w)‖ := norm_inner_le_norm _ _
        _ ≤ max B 0 * (D * (δ * ‖w‖)) := mul_le_mul
          ((norm_restrictL2_le hμ g).trans (hgB.trans (le_max_left _ _)))
          (hperp w hw) (norm_nonneg _) (le_max_right _ _)
        _ = _ := by simp only [C, mul_assoc]
    by_cases h : w = 0
    · simpa only [h, norm_zero] using mul_nonneg hC hδ.le
    · exact le_of_mul_le_mul_right (by simpa only [sq] using hsq) (norm_pos_iff.mpr h)
  let ball : Set H := Subtype.val '' Metric.closedBall (0 : P) (‖A.adjoint‖ * max B 0)
  have hball : IsCompact ball := (isCompact_closedBall _ _).image continuous_subtype_val
  obtain ⟨S, hS, hcoverS⟩ := Metric.totallyBounded_iff.mp hball.totallyBounded (ε / 2) (half_pos hε)
  refine ⟨S, hS, ?_⟩
  rintro v ⟨g, hgb, rfl⟩
  have hπ : P.starProjection (A.adjoint g) ∈ ball := by
    refine ⟨P.orthogonalProjection (A.adjoint g), ?_, (Submodule.starProjection_apply P _).symm⟩
    have hn : ‖P.orthogonalProjection (A.adjoint g)‖ ≤ ‖A.adjoint‖ * max B 0 :=
      (P.norm_starProjection_apply_le _).trans ((A.adjoint.le_opNorm g).trans
      (mul_le_mul_of_nonneg_left (hgb.1.trans (le_max_left _ _)) (norm_nonneg _)))
    exact Metric.mem_closedBall.mpr ((dist_zero_right _).trans_le hn)
  obtain ⟨v, hv, hvdist⟩ := mem_iUnion₂.mp (hcoverS hπ)
  have hsmall : C * δ ≤ ε / 4 := by
    calc
      _ ≤ (C + 1) * δ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le
      _ = _ := by rw [mul_comm]; exact div_mul_cancel₀ _ hden.ne'
  refine mem_iUnion₂.mpr ⟨v, hv, Metric.mem_ball.mpr ?_⟩
  have hclose : dist (A.adjoint g) (P.starProjection (A.adjoint g)) ≤ ε / 4 := by
    rw [dist_eq_norm]
    exact (herror g hgb.1 hgb.2).trans hsmall
  have hdist := dist_triangle (A.adjoint g) (P.starProjection (A.adjoint g)) v
  linarith only [hε, hdist, hclose, Metric.mem_ball.mp hvdist]

end NavierStokes
