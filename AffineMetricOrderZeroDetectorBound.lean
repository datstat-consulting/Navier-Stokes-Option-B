import AffineMetricOrderZeroDetector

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

private theorem norm_detectorAdjoint_apply_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : H →L[ℝ] H) (x : H) :
    ‖A.adjoint x‖ ≤ ‖A‖ * ‖x‖ := by
  have h := A.adjoint.le_opNorm x
  rw [ContinuousLinearMap.adjoint.norm_map] at h
  exact h

set_option maxHeartbeats 5000000 in
/-- A single operator estimate controls every order-zero leakage detector
    in terms of the affine coefficients and the adjoint norm. -/
theorem norm_affineMetricOrderZeroLeakageDetector_le {ι : Type*}
    (P : Packet →L[ℝ] Packet) (G S T : ℝ → Packet →L[ℝ] Packet)
    (w : ι → ℝ → Packet) (i : ι) (t : ℝ) :
    ‖affineMetricOrderZeroLeakageDetector P G S T w i t‖ ≤
      ((‖S t‖ + ‖T t‖) * (1 + ‖G t‖ * ‖P‖)) * ‖w i t‖ := by
  let H := (S t - T t).comp (ContinuousLinearMap.id ℝ Packet - (G t).comp P)
  have hdiff : ‖S t - T t‖ ≤ ‖S t‖ + ‖T t‖ := norm_sub_le _ _
  have hcomp : ‖(G t).comp P‖ ≤ ‖G t‖ * ‖P‖ := ContinuousLinearMap.opNorm_comp_le _ _
  have hsecond : ‖ContinuousLinearMap.id ℝ Packet - (G t).comp P‖ ≤ 1 + ‖G t‖ * ‖P‖ := by
    calc
      _ ≤ ‖ContinuousLinearMap.id ℝ Packet‖ + ‖(G t).comp P‖ := norm_sub_le _ _
      _ ≤ 1 + ‖G t‖ * ‖P‖ := add_le_add ContinuousLinearMap.norm_id_le hcomp
  have hH : ‖H‖ ≤ (‖S t‖ + ‖T t‖) * (1 + ‖G t‖ * ‖P‖) := by
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hdiff hsecond (norm_nonneg _) (by positivity))
  have h := norm_detectorAdjoint_apply_le H (w i t)
  exact h.trans (mul_le_mul_of_nonneg_right hH (norm_nonneg _))

set_option maxHeartbeats 5000000 in
/-- Compact coefficient bounds and one adjoint bound give a detector
    bound uniform over the entire indexed family. -/
theorem affineMetricOrderZeroLeakageDetector_uniform_bound {ι : Type*} {J : Set ℝ}
    {G₀ S₀ T₀ Z : ℝ} (hG₀ : 0 ≤ G₀) (hS₀ : 0 ≤ S₀) (hT₀ : 0 ≤ T₀) (hZ : 0 ≤ Z)
    (P : Packet →L[ℝ] Packet) (G S T : ℝ → Packet →L[ℝ] Packet) (w : ι → ℝ → Packet)
    (hG : ∀ t ∈ J, ‖G t‖ ≤ G₀) (hS : ∀ t ∈ J, ‖S t‖ ≤ S₀)
    (hT : ∀ t ∈ J, ‖T t‖ ≤ T₀) (hw : ∀ i t, t ∈ J → ‖w i t‖ ≤ Z) :
    ∀ i t, t ∈ J → ‖affineMetricOrderZeroLeakageDetector P G S T w i t‖ ≤
      ((S₀ + T₀) * (1 + G₀ * ‖P‖)) * Z := by
  intro i t ht
  have hst : ‖S t‖ + ‖T t‖ ≤ S₀ + T₀ := add_le_add (hS t ht) (hT t ht)
  have hgp : 1 + ‖G t‖ * ‖P‖ ≤ 1 + G₀ * ‖P‖ := by
    have h := mul_le_mul_of_nonneg_right (hG t ht) (norm_nonneg P)
    linarith
  have hcoeff : (‖S t‖ + ‖T t‖) * (1 + ‖G t‖ * ‖P‖) ≤
      (S₀ + T₀) * (1 + G₀ * ‖P‖) :=
    mul_le_mul hst hgp (by positivity) (by positivity)
  exact (norm_affineMetricOrderZeroLeakageDetector_le P G S T w i t).trans
    (mul_le_mul hcoeff (hw i t ht) (norm_nonneg _) (by positivity))

end NavierStokes
