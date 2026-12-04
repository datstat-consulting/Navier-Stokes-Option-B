import HilbertProjectedAdjointResidual
import AffineLerayAdjointRange

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 3000000 in
/-- A backward packet with solenoidal terminal data has a controlled
    projection residual on every subinterval. The constants remain explicit
    in the generator and adjoint bounds. -/
theorem affine_projectedAdjoint_residual_shortWindow
    {a b C M U : ℝ} (hab : a ≤ b) (hC : 0 ≤ C) (hM : 0 ≤ M) (hU : 0 ≤ U)
    (A : ℝ → Packet →L[ℝ] Packet) (hA : ContinuousOn A (Icc a b))
    (z : ℝ → Packet) (hz : ∀ t ∈ Icc a b,
      HasDerivWithinAt z ((A t).adjoint (z t)) (Icc a b) t)
    (hterminal : affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) (z b) = z b)
    (hA_bound : ∀ t ∈ Icc a b, ‖A t‖ ≤ C)
    (hz_bound : ∀ t ∈ Icc a b, ‖z t‖ ≤ M)
    (y : ℝ → Packet) (hy_bound : ∀ t ∈ Icc a b, ‖y t‖ ≤ U) :
    let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
    let residual (t : ℝ) := L ((A t).adjoint (z t - L (z t)))
    (∀ t ∈ Icc a b, ‖z t - L (z t)‖ ≤ 2 * C * M * (b - t)) ∧
    (∀ t ∈ Icc a b, ‖residual t‖ ≤ 2 * C ^ 2 * M * (b - t)) ∧
    ∀ q ∈ Icc a b,
      |∫ t in q..b, ⟪y t, residual t⟫_ℝ| ≤ 2 * U * C ^ 2 * M * (b - q) ^ 2 := by
  intro L residual
  let Q := ContinuousLinearMap.id ℝ Packet - L
  let B := ‖L‖ * (C * (‖Q‖ * (C * M)))
  have hL : ‖L‖ ≤ 1 := by
    have h := norm_affinePhysicalLeray_le (ContinuousLinearEquiv.refl ℂ C³)
    change ‖L‖ ≤ ‖ContinuousLinearMap.id ℂ C³‖ * ‖ContinuousLinearMap.id ℂ C³‖ at h
    have hid : ‖ContinuousLinearMap.id ℂ C³‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    exact h.trans (by nlinarith [norm_nonneg (ContinuousLinearMap.id ℂ C³)])
  have hQ : ‖Q‖ ≤ 2 := by
    have hid : ‖ContinuousLinearMap.id ℝ Packet‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    exact (norm_sub_le _ _).trans (by linarith)
  have hB : B ≤ 2 * C ^ 2 * M := by
    dsimp only [B]
    calc
      _ ≤ 1 * (C * (2 * (C * M))) := by gcongr
      _ = 2 * C ^ 2 * M := by ring
  obtain ⟨hdefect, hres, hwork⟩ :=
    projected_adjoint_residual_shortWindow hab hC hM hU L A hA z hz hterminal hA_bound hz_bound y hy_bound
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    calc
      _ ≤ ‖Q‖ * ((C * M) * (b - t)) := hdefect t ht
      _ ≤ 2 * C * M * (b - t) := by
        have hh := mul_le_mul_of_nonneg_right hQ (mul_nonneg (mul_nonneg hC hM) (sub_nonneg.mpr ht.2))
        nlinarith only [hh]
  · intro t ht
    calc
      _ ≤ B * (b - t) := hres t ht
      _ ≤ 2 * C ^ 2 * M * (b - t) :=
        mul_le_mul_of_nonneg_right hB (sub_nonneg.mpr ht.2)
  · intro q hq
    calc
      _ ≤ U * B * (b - q) ^ 2 := hwork q hq
      _ ≤ U * (2 * C ^ 2 * M) * (b - q) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB hU) (sq_nonneg _)
      _ = 2 * U * C ^ 2 * M * (b - q) ^ 2 := by ring

end NavierStokes
