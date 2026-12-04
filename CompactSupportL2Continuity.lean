import PeriodicAffineCutoffL2Bound
import AffineSchwartzOrderOneCoordinate

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)

local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet

set_option maxHeartbeats 6000000 in
/-- Jointly continuous spatial slices with a common compact support give
    a continuous path in spatial L². -/
theorem continuousOn_packet_of_joint_continuous_compactSupport
    {a b : ℝ} (χ : V → ℝ) (hc : HasCompactSupport χ)
    (field : ℝ × V → C³) (v : ℝ → Packet)
    (hfield : ContinuousOn field (Icc a b ×ˢ univ))
    (hzero : ∀ t ∈ Icc a b, ∀ x ∉ tsupport χ, field (t, x) = 0)
    (hrep : ∀ t ∈ Icc a b, ∀ᵐ x ∂vol, v t x = field (t, x)) :
    ContinuousOn v (Icc a b) := by
  intro t ht
  let energy (s : ℝ) := ∫ x : V, ‖field (s, x) - field (t, x)‖ ^ 2
  have hfixed : ContinuousOn (fun q : ℝ × V => field (t, q.2)) (Icc a b ×ˢ univ) :=
    hfield.comp (continuous_const.prodMk continuous_snd).continuousOn
      (fun q hq => ⟨ht, mem_univ _⟩)
  have henergy : ContinuousOn energy (Icc a b) :=
    continuousOn_integral_of_compact_support hc ((hfield.sub hfixed).norm.pow 2) (by
      intro s x hs hx
      rw [hzero s hs x hx, hzero t ht x hx]
      simp)
  have het : energy t = 0 := by simp [energy]
  have hnorm (s : ℝ) (hs : s ∈ Icc a b) : ‖v s - v t‖ ^ 2 = energy s := by
    have h := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (v s - v t)
    rw [L2.inner_def] at h
    calc
      _ = (∫ x, ⟪(v s - v t) x, (v s - v t) x⟫_ℂ).re := h
      _ = ∫ x, (⟪(v s - v t) x, (v s - v t) x⟫_ℂ).re :=
        (integral_re (𝕜 := ℂ) (L2.integrable_inner (v s - v t) (v s - v t))).symm
      _ = energy s := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_sub (v s) (v t), hrep s hs, hrep t ht] with x hsub hsx htx
        rw [hsub, Pi.sub_apply, hsx, htx]
        exact inner_self_eq_norm_sq (𝕜 := ℂ) (field (s, x) - field (t, x))
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hδbound⟩ := (Metric.continuousWithinAt_iff.mp (henergy t ht)) (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨δ, hδ, ?_⟩
  intro s hs hst
  have he := hδbound hs hst
  rw [het, Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at he
  change energy s < ε ^ 2 at he
  rw [← hnorm s hs] at he
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (v s - v t)]


end NavierStokes
