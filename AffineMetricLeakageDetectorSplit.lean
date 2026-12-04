import AffineMetricOrderZeroDetector
import HilbertProjectedDetectorWork
import IntervalWorkSplit

open MeasureTheory Set
open scoped ENNReal InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
/-- A charged metric leakage gives work in the projected order-zero
    detector, its complementary detector, or the order-one commutator. -/
theorem affineMetricLeakage_projectedDetector_work_split {ι : Type*}
    {a b δ : ℝ} (hab : a ≤ b) (W : Submodule ℝ Packet) [W.HasOrthogonalProjection]
    (P C : Packet →L[ℝ] Packet) (G S T : ℝ → Packet →L[ℝ] Packet)
    (U s : ℝ → Packet) (w : ι → ℝ → Packet) (ρ : ℝ → Fin 3 → 𝓢(V, ℝ))
    (hG : ContinuousOn G (Icc a b)) (hS : ContinuousOn S (Icc a b))
    (hT : ContinuousOn T (Icc a b)) (hU : ContinuousOn U (Icc a b))
    (hw : ∀ i, ContinuousOn (w i) (Icc a b)) (i : ι)
    (hleak : ContinuousOn (affineMetricLeakageFamilyTrace P C G S T U s w ρ i) (Icc a b))
    (hcharge : δ ≤ |∫ t in a..b, affineMetricLeakageFamilyTrace P C G S T U s w ρ i t|) :
    let g := affineMetricOrderZeroLeakageDetector P G S T w i
    let gp (t : ℝ) := W.starProjection (g t)
    let comm (t : ℝ) := ⟪P (physicalBesselSchwartzDrift 1 le_rfl (ρ t)
      (s t - C (P (U t)))), w i t⟫_ℝ
    ContinuousOn g (Icc a b) ∧ ContinuousOn gp (Icc a b) ∧
      (∀ t, gp t ∈ W ∧ ‖gp t‖ ≤ ‖g t‖) ∧ ContinuousOn comm (Icc a b) ∧
      (δ / 4 ≤ |∫ t in a..b, ⟪U t, gp t⟫_ℝ| ∨
       δ / 4 ≤ |∫ t in a..b, ⟪U t, g t - gp t⟫_ℝ| ∨
       δ / 2 ≤ |∫ t in a..b, comm t|) := by
  intro g gp comm
  have hgc : ContinuousOn g (Icc a b) :=
    continuousOn_affineMetricOrderZeroLeakageDetector P G S T w hG hS hT hw i
  have hfirst : ContinuousOn (fun t => ⟪U t, g t⟫_ℝ) (Icc a b) := hU.inner hgc
  have hpoint (t : ℝ) : affineMetricLeakageFamilyTrace P C G S T U s w ρ i t =
      ⟪U t, g t⟫_ℝ - comm t :=
    affineMetricLeakageFamilyTrace_eq_orderZero_sub_commutator P C G S T U s w ρ i t
  have hcomm : ContinuousOn comm (Icc a b) := by
    apply (hfirst.sub hleak).congr
    intro t ht
    have h := hpoint t
    linarith only [h]
  have heq : (∫ t in a..b, ⟪U t, g t⟫_ℝ + -comm t) =
      ∫ t in a..b, affineMetricLeakageFamilyTrace P C G S T U s w ρ i t := by
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    have h := hpoint t
    linarith only [h]
  have hwork : δ ≤ |∫ t in a..b, ⟪U t, g t⟫_ℝ + -comm t| := by
    rw [heq]
    exact hcharge
  have hsplit := interval_work_sum_split (hfirst.intervalIntegrable_of_Icc hab)
    (hcomm.neg.intervalIntegrable_of_Icc hab) hwork
  have hgpc : ContinuousOn gp (Icc a b) := W.starProjection.continuous.comp_continuousOn hgc
  have hgpmem : ∀ t, gp t ∈ W ∧ ‖gp t‖ ≤ ‖g t‖ :=
    fun t => ⟨W.starProjection_apply_mem _, W.norm_starProjection_apply_le _⟩
  refine ⟨hgc, hgpc, hgpmem, hcomm, ?_⟩
  rcases hsplit with hfirst' | hcomm'
  · obtain ⟨_, _, hproject⟩ := projected_detector_work_split hab W U g hU hgc hfirst'
    rcases hproject with hp | hc
    · exact Or.inl (by simpa only [div_div, show (2 : ℝ) * 2 = 4 by norm_num] using hp)
    · exact Or.inr (Or.inl (by simpa only [div_div, show (2 : ℝ) * 2 = 4 by norm_num] using hc))
  · exact Or.inr (Or.inr (by simpa only [intervalIntegral.integral_neg, abs_neg] using hcomm'))

end NavierStokes
