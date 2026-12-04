import AffineBandlimitedEnvelope
import PhaseSpaceCompactness

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol

/-- The class of packets supported in a compact Fourier set that excludes zero. -/
def compactAnnularFourierPackets : Set Packet :=
  {u | ∃ J : Set V, IsCompact J ∧ (0 : V) ∉ J ∧ u ∈ packetFourierBand J}

set_option maxRecDepth 384 in
set_option synthInstance.maxHeartbeats 25000 in
set_option maxHeartbeats 250000 in
/-- Truncation to expanding closed annuli approximates every packet in L². -/
theorem compactAnnularFourierPackets_dense : Dense compactAnnularFourierPackets := by
  let radius (n : ℕ) : ℝ := (↑(n + 1) : ℝ)
  let J (n : ℕ) : Set V := {ξ | 1 / radius n ≤ ‖ξ‖} ∩ Metric.closedBall 0 (radius n)
  have hrad (n : ℕ) : 0 < radius n := by
    dsimp only [radius]
    exact_mod_cast Nat.succ_pos n
  have hJ (n : ℕ) : IsCompact (J n) :=
    (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const continuous_norm)
  have hJzero (n : ℕ) : (0 : V) ∉ J n := by
    intro h
    have hle : 1 / radius n ≤ ‖(0 : V)‖ := h.1
    rw [norm_zero] at hle
    exact (not_le_of_gt (one_div_pos.mpr (hrad n))) hle
  have hJevent (ξ : V) (hξ : ξ ≠ 0) : ∀ᶠ n in atTop, ξ ∈ J n := by
    have hlim : Tendsto radius atTop atTop := tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    filter_upwards [(tendsto_atTop.mp hlim) (max ‖ξ‖ (1 / ‖ξ‖))] with n hn
    have hn' : 1 / ‖ξ‖ ≤ radius n := (le_max_right _ _).trans hn
    have hnorm : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    refine ⟨?_, Metric.mem_closedBall.mpr ?_⟩
    · change 1 / radius n ≤ ‖ξ‖
      exact (div_le_iff₀ (hrad n)).mpr (by
        rw [mul_comm]
        exact (div_le_iff₀ hnorm).mp hn')
    · rw [dist_zero_right]
      exact (le_max_left _ _).trans hn
  intro u
  let F := Lp.fourierTransformₗᵢ V C³
  let f := F u
  let v (n : ℕ) := cutoffL2 (hJ n).isClosed.measurableSet f
  have hdiff (n : ℕ) : ∀ᵐ ξ ∂vol, (v n - f) ξ = (J n).indicator f ξ - f ξ := by
    filter_upwards [Lp.coeFn_sub (v n) f, ae_cutoffL2_eq (hJ n).isClosed.measurableSet f] with ξ hsub hv
    change (v n - f) ξ = v n ξ - f ξ at hsub
    exact hsub.trans (congrArg (fun y : C³ => y - f ξ) hv)
  have hne : ∀ᵐ ξ ∂vol, ξ ≠ (0 : V) := by
    rw [ae_iff]
    simpa only [not_ne_iff, setOf_eq_eq_singleton] using (measure_singleton (μ := vol) (0 : V))
  have hlim : Tendsto (fun n => ∫ ξ : V, ‖(v n - f) ξ‖ ^ 2 ∂vol) atTop
      (𝓝 (∫ _ : V, (0 : ℝ) ∂vol)) := by
    apply tendsto_integral_of_dominated_convergence (fun ξ => ‖f ξ‖ ^ 2)
    · intro n
      exact (Lp.aestronglyMeasurable (v n - f)).norm.pow 2
    · exact (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
    · intro n
      filter_upwards [hdiff n] with ξ hd
      rw [hd]
      by_cases hξ : ξ ∈ J n
      · simp only [indicator_of_mem hξ, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)]
        positivity
      · rw [indicator_of_notMem hξ, zero_sub, norm_neg, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    · filter_upwards [hne, ae_all_iff.mpr hdiff] with ξ hξ hd
      apply tendsto_const_nhds.congr'
      filter_upwards [hJevent ξ hξ] with n hn
      change (0 : ℝ) = ‖(v n - f) ξ‖ ^ 2
      rw [hd n, indicator_of_mem hn, sub_self, norm_zero]
      norm_num
  have hsq : Tendsto (fun n => ‖v n - f‖ ^ 2) atTop (𝓝 0) := by
    simpa only [integral_sq_norm_lp_eq, integral_zero] using hlim
  have hv : Tendsto v atTop (𝓝 f) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hroot := (Real.continuous_sqrt.tendsto 0).comp hsq
    change Tendsto (fun n => Real.sqrt (‖v n - f‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) at hroot
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hroot
  have hu : Tendsto (fun n => F.symm (v n)) atTop (𝓝 u) := by
    have h := (F.symm.continuous.tendsto f).comp hv
    change Tendsto (fun n => F.symm (v n)) atTop (𝓝 (F.symm (F u))) at h
    rw [F.symm_apply_apply u] at h
    exact h
  refine isClosed_closure.mem_of_tendsto hu (Eventually.of_forall fun n => subset_closure ?_)
  refine ⟨J n, hJ n, hJzero n, ?_⟩
  change ∀ᵐ ξ ∂vol, ξ ∉ J n → (𝓕 (F.symm (v n)) : Packet) ξ = 0
  have hF : (𝓕 (F.symm (v n)) : Packet) = v n := F.apply_symm_apply (v n)
  rw [hF]
  filter_upwards [ae_cutoffL2_eq (hJ n).isClosed.measurableSet f] with ξ hξ hout
  rw [show v n ξ = _ from hξ, indicator_of_notMem hout]

end NavierStokes

