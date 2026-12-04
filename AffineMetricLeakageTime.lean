import AffineMetricLeakageBound

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

private theorem continuousOn_realAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {J : Set ℝ}
    (Z : ℝ → H →L[ℝ] H) (hZ : ContinuousOn Z J) :
    ContinuousOn (fun t => (Z t).adjoint) J :=
  ContinuousLinearMap.adjoint.continuous.comp_continuousOn hZ

set_option maxRecDepth 4096
set_option maxHeartbeats 6000000 in
/-- The metric-projected stretch, transport, and off-band drift leakage
    is continuous when its coefficient and packet paths are continuous. -/
theorem continuousOn_affineMetric_leakage
    {J : Set ℝ} (P C : Packet →L[ℝ] Packet)
    (G S T R : ℝ → Packet →L[ℝ] Packet) (u s w : ℝ → Packet)
    (hG : ContinuousOn G J) (hS : ContinuousOn S J) (hT : ContinuousOn T J) (hR : ContinuousOn R J)
    (hu : ContinuousOn u J) (hs : ContinuousOn s J) (hw : ContinuousOn w J) :
    ContinuousOn (fun t =>
      ⟪S t (u t - G t (u t)), w t⟫_ℝ + ⟪S t (G t (u t - P (u t))), w t⟫_ℝ -
      ⟪u t - G t (u t), (T t).adjoint (w t)⟫_ℝ -
      ⟪G t (u t - P (u t)), (T t).adjoint (w t)⟫_ℝ -
      ⟪P (R t (s t - C (P (u t)))), w t⟫_ℝ) J := by
  have hdefect : ContinuousOn (fun t => u t - G t (u t)) J := hu.sub (hG.clm_apply hu)
  have hoffband : ContinuousOn (fun t => G t (u t - P (u t))) J :=
    hG.clm_apply (hu.sub (P.continuous.comp_continuousOn hu))
  have hTadj : ContinuousOn (fun t => (T t).adjoint) J :=
    continuousOn_realAdjoint T hT
  have hback : ContinuousOn (fun t => (T t).adjoint (w t)) J := hTadj.clm_apply hw
  have htail : ContinuousOn (fun t => P (R t (s t - C (P (u t))))) J :=
    P.continuous.comp_continuousOn
      (hR.clm_apply (hs.sub (C.continuous.comp_continuousOn (P.continuous.comp_continuousOn hu))))
  exact ((((hS.clm_apply hdefect).inner hw).add ((hS.clm_apply hoffband).inner hw)).sub
    (hdefect.inner hback)).sub (hoffband.inner hback) |>.sub (htail.inner hw)

end NavierStokes
