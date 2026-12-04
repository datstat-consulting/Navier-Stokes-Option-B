import AffineDualFrameStretch
import AffineSolenoidalGalerkinSections
import HilbertMovingMetricEnergy

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5200000 in
/-- Comparison with a diffusion trajectory on the same suffix uses the
    actual annular gap in the moving dual metric. The error is evaluated
    on the diffusion trajectory, with its original terminal value. -/
theorem affineDualMetric_heat_reference_stability
    {K : Set V} {a b κ δ : ℝ} (hab : a ≤ b) (hκ : 0 < κ)
    (F : ℝ → Space ≃L[ℝ] Space) (F' : ℝ → Space →L[ℝ] Space)
    (hF : ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => (F s).toContinuousLinearMap) (F' t) (Icc a b) t)
    (A Diff : ℝ → Packet →L[ℝ] Packet) (z w : ℝ → Packet) (hTerminal : z b = w b)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t)) (Icc a b) t)
    (hw : ∀ t ∈ Icc a b, HasDerivWithinAt w (Diff t (w t)) (Icc a b) t)
    (hzBand : ∀ t ∈ Icc a b, z t ∈ annularEuclideanSolenoidalBand K)
    (hwBand : ∀ t ∈ Icc a b, w t ∈ annularEuclideanSolenoidalBand K) :
    let G (t : ℝ) := affineFramePacketDualMetric (F t)
    let S (t : ℝ) := affineFramePacketStretch (F t) (F' t)
    (∀ t ∈ Icc a b, ∀ v ∈ annularEuclideanSolenoidalBand K,
      κ * ‖G t v‖ ^ 2 ≤ ⟪G t v, G t ((A t).adjoint v + (S t).adjoint v)⟫_ℝ) →
    (∀ t ∈ Icc a b, ‖G t ((A t).adjoint (w t) - Diff t (w t))‖ ≤ δ) →
    ∀ t ∈ Icc a b, ‖G t (z t - w t)‖ ^ 2 ≤ κ⁻¹ * δ ^ 2 * (b - t) := by
  intro G S hGap hError
  let e (t : ℝ) := z t - w t
  let y (t : ℝ) := G t (e t)
  let g (t : ℝ) := (A t).adjoint (w t) - Diff t (w t)
  let d (t : ℝ) := (A t).adjoint (e t) + (S t).adjoint (e t)
  have hDeriv (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt y (G t (d t) + G t (g t)) (Icc a b) t := by
    have he : HasDerivWithinAt e ((A t).adjoint (e t) + g t) (Icc a b) t := by
      refine ((hz t ht).sub (hw t ht)).congr_deriv ?_
      simp only [e, g, map_sub]
      abel
    have hG := affineFramePacketDualMetric_hasDerivWithinAt (hF t ht)
    have hCancel : affineFramePacketDualMetricDerivative (F' t) (e t) =
        G t ((S t).adjoint (e t)) := by
      have h := hG.2 (e t)
      simp only [map_neg, ← sub_eq_add_neg] at h
      exact sub_eq_zero.mp h
    have hy : HasDerivWithinAt y
        (affineFramePacketDualMetricDerivative (F' t) (e t) + G t ((A t).adjoint (e t) + g t)) (Icc a b) t :=
      hG.1.clm_apply he
    refine hy.congr_deriv ?_
    rw [hCancel]
    simp only [d, map_add]
    abel
  let c := κ⁻¹ * δ ^ 2
  let E (t : ℝ) := ‖y t‖ ^ 2 + c * t
  have hE (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt E (2 * ⟪y t, G t (d t) + G t (g t)⟫_ℝ + c) (Icc a b) t := by
    simpa only [E, mul_one] using
      ((hDeriv t ht).norm_sq).add (((hasDerivAt_id t).const_mul c).hasDerivWithinAt)
  have hMono : MonotoneOn E (Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) (fun t ht => (hE t ht).continuousWithinAt)
      (f' := fun t => 2 * ⟪y t, G t (d t) + G t (g t)⟫_ℝ + c) ?_ ?_
    · intro t ht
      exact (hE t (interior_subset ht)).mono interior_subset
    · intro t ht
      have ht' : t ∈ Icc a b := interior_subset ht
      have heBand : e t ∈ annularEuclideanSolenoidalBand K :=
        (annularEuclideanSolenoidalBand K).sub_mem (hzBand t ht') (hwBand t ht')
      have hMain : κ * ‖y t‖ ^ 2 ≤ ⟪y t, G t (d t)⟫_ℝ := hGap t ht' (e t) heBand
      have hSmall : ‖G t (g t)‖ ≤ δ := hError t ht'
      have hCross : -(‖y t‖ * δ) ≤ ⟪y t, G t (g t)⟫_ℝ :=
        (neg_le_neg (mul_le_mul_of_nonneg_left hSmall (norm_nonneg _))).trans
          ((abs_le.mp (abs_real_inner_le_norm _ _)).1)
      have hYoung : 2 * ‖y t‖ * δ ≤ κ * ‖y t‖ ^ 2 + c := by
        have hmul : 2 * κ * ‖y t‖ * δ ≤ κ ^ 2 * ‖y t‖ ^ 2 + δ ^ 2 := by
          nlinarith only [sq_nonneg (κ * ‖y t‖ - δ)]
        have hdiv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hκ.le)
        have hleft : κ⁻¹ * (2 * κ * ‖y t‖ * δ) = 2 * ‖y t‖ * δ := by
          field_simp [hκ.ne'] <;> ring
        have hright : κ⁻¹ * (κ ^ 2 * ‖y t‖ ^ 2 + δ ^ 2) = κ * ‖y t‖ ^ 2 + c := by
          dsimp only [c]
          field_simp [hκ.ne'] <;> ring
        exact hleft.symm.le.trans (hdiv.trans_eq hright)
      change 0 ≤ 2 * ⟪y t, G t (d t) + G t (g t)⟫_ℝ + c
      rw [inner_add_right]
      linarith only [hMain, hCross, hYoung, mul_nonneg hκ.le (sq_nonneg ‖y t‖)]
  have hyb : y b = 0 := by dsimp only [y, e]; rw [hTerminal, sub_self, map_zero]
  intro t ht
  have h := hMono ht ⟨hab, le_rfl⟩ ht.2
  dsimp only [E] at h
  rw [hyb, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_add] at h
  change ‖y t‖ ^ 2 ≤ c * (b - t)
  rw [mul_sub]
  linarith only [h]

#print axioms affineDualMetric_heat_reference_stability

end NavierStokes
