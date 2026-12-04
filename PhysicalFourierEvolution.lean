import FourierRecovery
import RegularPrefixFourier
import TerminalFourier

/-!
# The mode equation for any regular periodic solution

At each regular time, restart the Fourier construction with the actual
velocity slice. Velocity uniqueness identifies the restarted solution
with the original flow. Coefficient recovery then transfers the mode
equation to the original flow.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace NavierStokes

theorem SolvesOn.hasDerivWithinAt_velocityFourierCoeff {T ν r : ℝ} {u₀ : Space → Space}
    {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hr : r ∈ Ico 0 T) (k : WaveVector) :
    HasDerivWithinAt (fun t => velocityFourierCoeff (fun x => u (x, t)) k)
      (fourierRhs ν (velocityFourierCoeff (fun x => u (x, r))) k) (Ici r) r := by
  let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
  have hrSmooth := hu.smoothPeriodicSolenoidal_slice hr
  obtain ⟨L, hL, v, hv⟩ := exists_periodicFourierSolutionOn hν hrSmooth
  have heq := periodic_velocity_uniqueness hν (hu.restart hr.1) (hv.solvesOn_synthesis hL hν.le hrSmooth)
  let b := min T (r + L)
  let J := Ico r b
  have hrb : r < b := lt_min hr.2 (lt_add_of_pos_right _ hL)
  have hrJ : r ∈ J := ⟨le_rfl, hrb⟩
  have hlocal : MapsTo (fun t : ℝ => t - r) J (Ico 0 L) := by
    intro t ht
    have htL := ht.2.trans_le (min_le_right T (r + L))
    exact ⟨sub_nonneg.mpr ht.1, by linarith⟩
  have hmode (t : ℝ) (ht : t ∈ J) : c t = v (t - r) := by
    have htL := Ico_subset_Icc_self (hlocal ht)
    have htT : t - r < T - r := sub_lt_sub_right (ht.2.trans_le (min_le_left T (r + L))) r
    have hvel : (fun x => u (x, t)) = fun x i => (velocityFourierSeries (v (t - r)) x i).re := by
      funext x
      have hx : (x, t - r) ∈ before (T - r) ∩ before L :=
        ⟨(mem_before _ _).mpr ⟨(hlocal ht).1, htT⟩, (mem_before _ _).mpr (hlocal ht)⟩
      simpa only [sub_add_cancel] using heq hx
    obtain ⟨_, _, hm⟩ := hv.decay.uniform_moment 0
    have hmass : Summable (fun l => ‖v (t - r) l‖) := by
      simpa only [waveWeight, pow_zero, one_mul] using (hm _ htL).1
    change velocityFourierCoeff (fun x => u (x, t)) = v (t - r)
    rw [hvel]
    exact funext (velocityFourierCoeff_real_synthesis hmass (hv.hermitian _ htL))
  have hstart : v (r - r) = c r := by simpa only [sub_self] using funext hv.initial
  have hder : HasDerivWithinAt (fun t => v (t - r) k) (fourierRhs ν (c r) k) J r := by
    have h₀ : HasDerivWithinAt (fun t => v t k) (fourierRhs ν (c r) k) (Icc 0 L) (r - r) := by
      rw [← hstart]
      simpa only [sub_self] using hv.evolves k 0 ⟨le_rfl, hL.le⟩
    have hshift : HasDerivAt (fun t : ℝ => t - r) 1 r := (hasDerivAt_id r).sub_const r
    simpa only [Function.comp_apply, one_smul] using
      h₀.scomp r (h := fun t : ℝ => t - r) hshift.hasDerivWithinAt
        (fun _ ht => Ico_subset_Icc_self (hlocal ht))
  have hder' := hder.congr (fun t ht => congrFun (hmode t ht) k) (congrFun (hmode r hrJ) k)
  have hJ : J =ᶠ[𝓝 r] Ici r := by
    filter_upwards [Iio_mem_nhds hrb] with t ht
    change (r ≤ t ∧ t < b) = (r ≤ t)
    exact propext (and_iff_left ht)
  exact HasDerivWithinAt.congr_set hJ hder'

theorem SolvesOn.integral_fourierRhs_eq_sub {T ν r s : ℝ} {u₀ : Space → Space}
    {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (k : WaveVector) :
    (∫ t in r..s, fourierRhs ν (velocityFourierCoeff (fun x => u (x, t))) k) =
      velocityFourierCoeff (fun x => u (x, s)) k - velocityFourierCoeff (fun x => u (x, r)) k := by
  let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
  have hsub : uIcc r s ⊆ Icc 0 s := by
    rw [uIcc_of_le hrs]
    exact Icc_subset_Icc_left hr
  have hc (l : WaveVector) := hu.continuousOn_velocityFourierCoeff hs l
  have hdec := uniformFourierDecayOn_of_smooth_periodic_prefix hu.velocitySmooth hu.velocityPeriodic hs
  have hint := ((continuousOn_fourierRhs hdec hc ν k).mono hsub).intervalIntegrable (μ := volume)
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right ((hc k).mono hsub) ?_ hint
  intro t ht
  rw [min_eq_left hrs, max_eq_right hrs] at ht
  exact (hu.hasDerivWithinAt_velocityFourierCoeff hν ⟨hr.trans ht.1.le, ht.2.trans hs⟩ k).mono Ioi_subset_Ici_self

/-- The projected convection of the actual flow accounts for the difference from heat
    evolution on each regular time interval. -/
theorem SolvesOn.velocityFourierCoeff_duhamel {T ν r s : ℝ} {u₀ : Space → Space}
    {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (k : WaveVector) :
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    c s k = heatFactor ν (s - r) k • c r k -
      ∫ t in r..s, heatFactor ν (s - t) k • fullProjectedConvection (c t) (c t) k := by
  intro c
  let W (t : ℝ) := heatFactor ν (s - t) k • c t k
  let F (t : ℝ) := heatFactor ν (s - t) k • fullProjectedConvection (c t) (c t) k
  have hsub : Icc r s ⊆ Icc 0 s := Icc_subset_Icc_left hr
  have hc (l : WaveVector) := hu.continuousOn_velocityFourierCoeff hs l
  have hdec := uniformFourierDecayOn_of_smooth_periodic_prefix hu.velocitySmooth hu.velocityPeriodic hs
  have hF : ContinuousOn F (Icc r s) :=
    continuousOn_heat_weighted k ((smooth_lerayMode k).continuous.comp_continuousOn
      ((continuousOn_fullConvection hdec hdec hc hc k).mono hsub))
  have hder (t : ℝ) (ht : t ∈ Ioo r s) : HasDerivWithinAt W (-F t) (Ioi t) t := by
    have hd := (hu.hasDerivWithinAt_velocityFourierCoeff hν
      ⟨hr.trans ht.1.le, ht.2.trans hs⟩ k).mono Ioi_subset_Ici_self
    have hheat : HasDerivAt (fun y => heatFactor ν (s - y) k)
        (viscousRate ν k * heatFactor ν (s - t) k) t := by
      simpa [heatFactor, mul_comm] using
        ((((hasDerivAt_const t s).sub (hasDerivAt_id t)).const_mul (-viscousRate ν k)).exp)
    have hscalar : (viscousRate ν k : ℂ) • c t k = viscousRate ν k • c t k := by
      funext i
      exact Complex.real_smul.symm
    have h := hheat.hasDerivWithinAt.smul hd
    change HasDerivWithinAt W
      (heatFactor ν (s - t) k • fourierRhs ν (c t) k +
        (viscousRate ν k * heatFactor ν (s - t) k) • c t k) (Ioi t) t at h
    convert h using 1
    simp only [F, fourierRhs, hscalar]
    module
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right
    (uIcc_of_le hrs ▸ continuousOn_heat_weighted k ((hc k).mono hsub))
    (fun t ht => hder t (by simpa only [min_eq_left hrs, max_eq_right hrs] using ht))
    (hF.neg.intervalIntegrable_of_Icc hrs)
  rw [intervalIntegral.integral_neg] at hFTC
  have hWs : W s = c s k := by
    funext i
    simp [W, heatFactor, Complex.real_smul]
  change c s k = W r - ∫ t in r..s, F t
  rw [sub_eq_add_neg, hFTC, hWs]
  abel

/-- A finite Fourier block can gain norm only by a heat-weighted nonlinear impulse.
    The sum keeps the individual output modes of that impulse. -/
theorem SolvesOn.fourierBlock_growth_le_impulse {T ν r s : ℝ} {u₀ : Space → Space}
    {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (S : Finset WaveVector) :
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    (∑ k ∈ S, ‖c s k‖) - (∑ k ∈ S, ‖c r k‖) ≤
      ∑ k ∈ S, ‖∫ t in r..s, heatFactor ν (s - t) k • fullProjectedConvection (c t) (c t) k‖ := by
  intro c
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  let F (t : ℝ) := heatFactor ν (s - t) k • fullProjectedConvection (c t) (c t) k
  have hcontract : ‖heatFactor ν (s - r) k • c r k‖ ≤ ‖c r k‖ := by
    have hheat : heatFactor ν (s - r) k ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (viscousRate_nonneg hν.le k)) (sub_nonneg.mpr hrs))
    rw [norm_real_smul_complexVelocity, abs_of_nonneg
      (show 0 ≤ heatFactor ν (s - r) k from Real.exp_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) hheat
  have hD : c s k = heatFactor ν (s - r) k • c r k - ∫ t in r..s, F t :=
    hu.velocityFourierCoeff_duhamel hν hr hrs hs k
  have hnorm := (norm_sub_le (heatFactor ν (s - r) k • c r k) (∫ t in r..s, F t)).trans
    (add_le_add hcontract le_rfl)
  rw [← hD] at hnorm
  exact sub_le_iff_le_add.mpr (hnorm.trans_eq (add_comm _ _))

end NavierStokes
