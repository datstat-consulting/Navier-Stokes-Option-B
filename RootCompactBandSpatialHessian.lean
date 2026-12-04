import RootCompactBandSpatialEvaluation

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform NNReal Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2

noncomputable local instance : NormedSpace ℝ C³ := NormedSpace.complexToReal

private theorem norm_secondDerivative_bandSpatialValue_le
    {K : Set V} (hK : IsCompact K) {r : ℝ} (hr : 0 ≤ r)
    (hBall : K ⊆ Metric.closedBall (0 : V) r) {u : Packet} (hu : u ∈ packetFourierBand K)
    (x : V) :
    ‖fderiv ℝ (fderiv ℝ (bandSpatialValue K hK u)) x‖ ≤
      (2 * Real.pi) ^ 2 * r ^ 2 * Real.sqrt (vol (Metric.closedBall 0 r)).toReal * ‖u‖ := by
  let F : Packet := 𝓕 u
  have hSupp : ∀ᵐ ξ ∂vol, r < ‖ξ‖ → F ξ = 0 := by
    filter_upwards [hu] with ξ hξ hOut
    exact hξ (fun ht => (not_le_of_gt hOut)
      (by simpa only [Metric.mem_closedBall, dist_zero_right] using hBall ht))
  obtain ⟨hSmooth, hBound⟩ := smooth_and_norm_fderiv_fderiv_inverseFourier_le_of_spectral_ball_l2
    (Lp.memLp F) hr hSupp
  have hF : Integrable (F : V → C³) vol := integrable_of_compact_spectrum hK F hu
  have hRep := ae_inverseFourierLp_eq_integral_of_integrable F hF
  have hInv : (𝓕⁻ F : Packet) = u := (Lp.fourierTransformₗᵢ V C³).symm_apply_apply u
  rw [hInv] at hRep
  have hValue : bandSpatialValue K hK u = 𝓕⁻ (F : V → C³) :=
    ((contDiff_bandSpatialValue hK hu).continuous.ae_eq_iff_eq vol hSmooth.continuous).mp
      ((ae_bandReconstruction_fourier_eq hK u hu).trans hRep)
  rw [hValue]
  simpa only [← Lp.norm_def, F, Lp.norm_fourier_eq] using hBound x

set_option maxHeartbeats 1750000 in
/-- On a compact Fourier band the second spatial derivative is jointly
    continuous in the packet and the evaluation point. Together with
    the first derivative this controls the spatial jets on a time strip. -/
theorem continuousOn_bandSpatialHessian {K : Set V} (hK : IsCompact K) :
    ContinuousOn (fun q : Packet × V => fderiv ℝ (fderiv ℝ (bandSpatialValue K hK q.1)) q.2)
      ((packetFourierBand K : Set Packet) ×ˢ univ) := by
  obtain ⟨r₀, hBall₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : V)).mp hK.isBounded
  let r := max r₀ 0
  have hr : 0 ≤ r := le_max_right _ _
  have hBall : K ⊆ Metric.closedBall (0 : V) r :=
    hBall₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  let C : ℝ≥0 := ⟨(2 * Real.pi) ^ 2 * r ^ 2 * Real.sqrt (vol (Metric.closedBall 0 r)).toReal, by positivity⟩
  let H (q : Packet × V) := fderiv ℝ (fderiv ℝ (bandSpatialValue K hK q.1)) q.2
  refine continuousOn_prod_of_continuousOn_lipschitzOnWith H C ?_ ?_
  · intro u hu
    have hDiff : ContDiff ℝ ∞ (fderiv ℝ (bandSpatialValue K hK u)) :=
      (contDiff_bandSpatialValue hK hu).fderiv_right (by simp)
    exact (hDiff.continuous_fderiv (by simp)).continuousOn
  · intro x _
    refine LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_
    have hSub : bandSpatialValue K hK (u - v) =
        fun y => bandSpatialValue K hK u y - bandSpatialValue K hK v y := by
      funext y
      unfold bandSpatialValue
      rw [show (𝓕 (u - v) : Packet) = (𝓕 u : Packet) - 𝓕 v from
        map_sub (Lp.fourierTransformₗᵢ V C³) u v, map_sub]
    have huS := contDiff_bandSpatialValue hK hu
    have hvS := contDiff_bandSpatialValue hK hv
    have hFirst : fderiv ℝ (bandSpatialValue K hK (u - v)) =
        fun y => fderiv ℝ (bandSpatialValue K hK u) y - fderiv ℝ (bandSpatialValue K hK v) y := by
      rw [hSub]
      exact funext fun y => fderiv_fun_sub (huS.differentiable (by simp) y) (hvS.differentiable (by simp) y)
    have huD : ContDiff ℝ ∞ (fderiv ℝ (bandSpatialValue K hK u)) := huS.fderiv_right (by simp)
    have hvD : ContDiff ℝ ∞ (fderiv ℝ (bandSpatialValue K hK v)) := hvS.fderiv_right (by simp)
    have hSecond := fderiv_fun_sub (huD.differentiable (by simp) x) (hvD.differentiable (by simp) x)
    change dist (H (u, x)) (H (v, x)) ≤ (C : ℝ) * dist u v
    rw [dist_eq_norm (H (u, x)) (H (v, x)), dist_eq_norm u v]
    change ‖fderiv ℝ (fderiv ℝ (bandSpatialValue K hK u)) x -
      fderiv ℝ (fderiv ℝ (bandSpatialValue K hK v)) x‖ ≤ _
    rw [← hSecond, ← hFirst]
    exact norm_secondDerivative_bandSpatialValue_le hK hr hBall ((packetFourierBand K).sub_mem hu hv) x

end NavierStokes
