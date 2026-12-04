import AffineBandCommutatorDetector
import AffineMetricLeakageFamilyTrace

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

private theorem leakage_adjoint_apply_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : H →L[ℝ] H) (x : H) :
    ‖A.adjoint x‖ ≤ ‖A‖ * ‖x‖ := by
  have h := A.adjoint.le_opNorm x
  rw [ContinuousLinearMap.adjoint.norm_map] at h
  exact h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
/-- The projected metric leakage is controlled by the cutoff velocity
    norm after transposing the derivative of the off-band term. -/
theorem affineMetricLeakageFamilyTrace_le_cutoff_norm
    {ι : Type*} {K : Set V} (hK : IsCompact K)
    (C : Packet →L[ℝ] Packet)
    (hC : ∀ v ∈ packetFourierBand K, RepresentsFourierSobolev 1 v (C v))
    (G S T : ℝ → Packet →L[ℝ] Packet) (U s : ℝ → Packet) (w : ι → ℝ → Packet)
    (ρ : ℝ → Fin 3 → 𝓢(V, ℝ)) (i : ι) (t : ℝ) {M B : ℝ}
    (hM : 0 ≤ M) (hB : 0 ≤ B) (hρ : ∀ l y, |ρ t l y| ≤ M)
    (hdiv : ∀ y, |schwartzDriftDivergence (ρ t) y| ≤ B)
    (hs : RepresentsFourierSobolev 1 (U t) (s t)) (hw : w i t ∈ packetFourierBand K) :
    letI : CompleteSpace (packetFourierBand K) :=
      (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    |affineMetricLeakageFamilyTrace P C G S T U s w ρ i t| ≤
      (((‖S t‖ + ‖T t‖) * (1 + 3 * ‖G t‖)) + 2 * ((9 * (2 * Real.pi) * M) * ‖C‖ + B)) *
        ‖w i t‖ * ‖U t‖ := by
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P
  let κ := (9 * (2 * Real.pi) * M) * ‖C‖ + B
  let comm := ⟪P (physicalBesselSchwartzDrift 1 le_rfl (ρ t)
      (s t - C (P (U t)))), w i t⟫_ℝ
  have hPu : ‖P (U t)‖ ≤ ‖U t‖ := (packetFourierBand K).norm_starProjection_apply_le (U t)
  have hoff : ‖U t - P (U t)‖ ≤ 2 * ‖U t‖ := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl hPu)
  have hGnorm : 0 ≤ ‖G t‖ := norm_nonneg _
  have hdefect : ‖U t - G t (U t)‖ + ‖G t‖ * ‖U t - P (U t)‖ ≤
      (1 + 3 * ‖G t‖) * ‖U t‖ := by
    calc
      _ ≤ (‖U t‖ + ‖G t‖ * ‖U t‖) + ‖G t‖ * (2 * ‖U t‖) :=
        add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl ((G t).le_opNorm _)))
          (mul_le_mul_of_nonneg_left hoff hGnorm)
      _ = _ := by ring
  have hT : ‖(T t).adjoint (w i t)‖ ≤ ‖T t‖ * ‖w i t‖ := leakage_adjoint_apply_bound (T t) (w i t)
  have hcoef : ‖S t‖ * ‖w i t‖ + ‖(T t).adjoint (w i t)‖ ≤
      (‖S t‖ + ‖T t‖) * ‖w i t‖ := by
    rw [add_mul]
    exact add_le_add le_rfl hT
  have hκ : 0 ≤ κ := by
    change 0 ≤ (9 * (2 * Real.pi) * M) * ‖C‖ + B
    positivity
  have hc : |comm| ≤ κ * ‖w i t‖ * (2 * ‖U t‖) :=
    (affineBand_commutator_le_offBand hK C hC (ρ t) hM hB hρ hdiv (U t) (s t) (w i t) hs hw).trans
      (mul_le_mul_of_nonneg_left hoff (mul_nonneg hκ (norm_nonneg _)))
  let g : ℝ := ⟪S t (U t - G t (U t)), w i t⟫_ℝ + ⟪S t (G t (U t - P (U t))), w i t⟫_ℝ -
    ⟪U t - G t (U t), (T t).adjoint (w i t)⟫_ℝ - ⟪G t (U t - P (U t)), (T t).adjoint (w i t)⟫_ℝ
  have hg : |g| ≤ ((‖S t‖ + ‖T t‖) * ‖w i t‖) * ((1 + 3 * ‖G t‖) * ‖U t‖) :=
    (affineMetricProjected_leakage_bound P (G t) (S t) (T t) (U t) (w i t)).trans
      (mul_le_mul hcoef hdefect
        (add_nonneg (norm_nonneg _) (mul_nonneg hGnorm (norm_nonneg _))) (by positivity))
  change |g - comm| ≤ _
  calc
    _ ≤ |g| + |comm| := abs_sub _ _
    _ ≤ _ := add_le_add hg hc
    _ = _ := by
      change ((‖S t‖ + ‖T t‖) * ‖w i t‖) * ((1 + 3 * ‖G t‖) * ‖U t‖) +
        (((9 * (2 * Real.pi) * M) * ‖C‖ + B) * ‖w i t‖ * (2 * ‖U t‖)) = _
      ring

end NavierStokes
