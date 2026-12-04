import OrderOneCoordinateContinuity

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000 in
/-- Continuous L² snapshots and jointly continuous spatial derivative
    rows make the order-one Sobolev coordinate continuous. -/
theorem continuousOn_orderOneCoordinate_of_compact_field
    {a b : ℝ} (χ : V → ℝ) (hc : HasCompactSupport χ)
    (field : ℝ × V → C³) (f : ℝ → 𝓢(V, C³)) (u s : ℝ → Packet)
    (hucont : ContinuousOn u (Icc a b))
    (hzero : ∀ t ∈ Icc a b, ∀ x ∉ tsupport χ, field (t, x) = 0)
    (hgrad : ∀ i : Fin 3, ContinuousOn
      (fun q : ℝ × V => fderiv ℝ (fun x => field (q.1, x)) q.2 (e i)) (Icc a b ×ˢ univ))
    (hf : ∀ t ∈ Icc a b, ∀ x, f t x = field (t, x))
    (hu : ∀ t ∈ Icc a b, u t = (f t).toLp 2 vol)
    (hs : ∀ t ∈ Icc a b, RepresentsFourierSobolev 1 (u t) (s t)) :
    ContinuousOn s (Icc a b) := by
  let q (t : ℝ) (i : Fin 3) := (LineDeriv.lineDerivOp (e i) (f t)).toLp 2 vol
  have hqrep (i : Fin 3) (t : ℝ) (ht : t ∈ Icc a b) :
      ∀ᵐ x ∂vol, q t i x = fderiv ℝ (fun y => field (t, y)) x (e i) := by
    have hfun : (f t : V → C³) = fun y => field (t, y) := funext (hf t ht)
    filter_upwards [(LineDeriv.lineDerivOp (e i) (f t)).coeFn_toLp 2 vol] with x hx
    rw [hx, SchwartzMap.lineDerivOp_apply_eq_fderiv, hfun]
  have hqcont : ContinuousOn q (Icc a b) := by
    apply continuousOn_pi.mpr
    intro i
    exact continuousOn_packet_of_joint_continuous_compactSupport χ hc
      (fun z : ℝ × V => fderiv ℝ (fun y => field (z.1, y)) z.2 (e i))
      (fun t => q t i) (hgrad i) (by
        intro t ht x hx
        have hnear : ∀ᶠ y in 𝓝 x, y ∉ tsupport χ := (isClosed_tsupport χ).isOpen_compl.mem_nhds hx
        have heq : (fun y => field (t, y)) =ᶠ[𝓝 x] (fun _ => (0 : C³)) :=
          hnear.mono (fun y hy => hzero t ht y hy)
        change fderiv ℝ (fun y => field (t, y)) x (e i) = 0
        rw [heq.fderiv_eq (𝕜 := ℝ), (hasFDerivAt_const (x := x) (c := (0 : C³))).fderiv]
        simp) (hqrep i)
  have hdist (t : ℝ) (ht : t ∈ Icc a b) (i : Fin 3) :
      LineDeriv.lineDerivOp (e i) (Lp.toTemperedDistribution (u t)) =
        Lp.toTemperedDistribution (q t i) := by
    rw [hu t ht]
    change LineDeriv.lineDerivOp (e i) (Lp.toTemperedDistribution ((f t).toLp 2 vol)) =
      Lp.toTemperedDistribution ((LineDeriv.lineDerivOp (e i) (f t)).toLp 2 vol)
    rw [Lp.toTemperedDistribution_toLp_eq, Lp.toTemperedDistribution_toLp_eq]
    exact TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq (f t) (e i)
  exact @continuousOn_orderOneCoordinate_of_gradient C³ _ _ _
    (IsScalarTower.restrictScalars ℝ ℂ C³) (Icc a b) u s q hucont hqcont hdist hs

end NavierStokes
