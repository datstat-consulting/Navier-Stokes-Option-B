import FourierDetectorContinuity
import PhysicalFourierEvolution

/-!
# A finite source detector from Fourier block growth

For each output mode, use the direction of its heat-weighted convection
impulse. The resulting test records the sum of the impulses with aligned
phases, and its coefficient budget is the number of modes in the block.
-/

open MeasureTheory Set
open scoped ComplexConjugate

namespace NavierStokes

private theorem exists_normingFourierTest (S : Finset WaveVector) (a : WaveVector → ComplexVelocity) :
    ∃ z : WaveVector → ComplexVelocity, (∀ k, ‖z k‖ ≤ 1) ∧
      (∑ k ∈ S, ‖a k‖) ≤ (fourierOutputPairing S a z).re := by
  let z (k : WaveVector) := ((‖a k‖ : ℂ)⁻¹) • a k
  have hn (k : WaveVector) : ‖z k‖ ≤ 1 := by
    by_cases h : a k = 0
    · simp [z, h]
    · have hpos := norm_pos_iff.mpr h
      dsimp only [z]
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
        inv_mul_cancel₀ hpos.ne']
  refine ⟨z, hn, ?_⟩
  rw [fourierOutputPairing, Complex.re_sum]
  apply Finset.sum_le_sum
  intro k _
  by_cases h : a k = 0
  · simp [h, z]
  · have hpos := norm_pos_iff.mpr h
    let q := ∑ i : Fin 3, ‖a k i‖ ^ 2
    have hq : 0 ≤ q := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hs : ‖a k‖ ^ 2 ≤ q := (Real.le_sqrt (norm_nonneg _) hq).mp
      ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg q)).mpr fun i =>
        (Real.le_sqrt (norm_nonneg _) hq).mpr (Finset.single_le_sum (f := fun j : Fin 3 => ‖a k j‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)))
    calc
      ‖a k‖ ≤ q / ‖a k‖ := (le_div_iff₀ hpos).mpr (by simpa only [pow_two] using hs)
      _ = (∑ i : Fin 3, a k i * conj (z k i)).re := by
        rw [Complex.re_sum, show q / ‖a k‖ = ∑ i : Fin 3, ‖a k i‖ ^ 2 / ‖a k‖ from Finset.sum_div _ _ _]
        apply Finset.sum_congr rfl
        intro i _
        change ‖a k i‖ ^ 2 / ‖a k‖ = (a k i * conj ((‖a k‖ : ℂ)⁻¹ * a k i)).re
        rw [map_mul, map_inv₀, Complex.conj_ofReal, ← mul_assoc, mul_comm (a k i) ((‖a k‖ : ℂ)⁻¹),
          mul_assoc, Complex.mul_conj, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re,
          Complex.normSq_eq_norm_sq, div_eq_mul_inv, mul_comm]

theorem intervalIntegral_fourierOutputPairing {r s : ℝ} (S : Finset WaveVector)
    (a : ℝ → WaveVector → ComplexVelocity) (z : WaveVector → ComplexVelocity)
    (hrs : r ≤ s) (ha : ∀ k ∈ S, ContinuousOn (fun t => a t k) (Icc r s)) :
    (∫ t in r..s, fourierOutputPairing S (a t) z) =
      fourierOutputPairing S (fun k => ∫ t in r..s, a t k) z := by
  let L (k : WaveVector) (i : Fin 3) : ComplexVelocity →L[ℂ] ℂ :=
    conj (z k i) • ContinuousLinearMap.proj i
  have he (k : WaveVector) (i : Fin 3) (v : ComplexVelocity) : L k i v = v i * conj (z k i) := by
    change conj (z k i) * v i = v i * conj (z k i)
    exact mul_comm _ _
  have hLi (k : WaveVector) (hk : k ∈ S) (i : Fin 3) :
      ContinuousOn (fun t => L k i (a t k)) (Icc r s) :=
    (L k i).continuous.comp_continuousOn (ha k hk)
  simp only [fourierOutputPairing, ← he]
  rw [intervalIntegral.integral_finset_sum (fun k hk =>
    (continuousOn_finset_sum _ fun i _ => hLi k hk i).intervalIntegrable_of_Icc hrs)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [intervalIntegral.integral_finset_sum (fun i _ => (hLi k hk i).intervalIntegrable_of_Icc hrs)]
  exact Finset.sum_congr rfl fun i _ => (L k i).intervalIntegral_comp_comm ((ha k hk).intervalIntegrable_of_Icc hrs)

/-- Growth of a finite block supplies a continuous Fourier detector with its output phases
    fixed by the integrated impulses. -/
theorem SolvesOn.exists_fourierDetector_with_mode_bound_of_block_growth {T ν r s : ℝ} {u₀ : Space → Space}
    {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (S : Finset WaveVector) :
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    ∃ G : ℝ → WaveVector → ComplexVelocity, (∀ k, Continuous (fun t => G t k)) ∧
      (∀ t ∈ Icc r s, ∀ k, ‖G t k‖ ≤ 1) ∧
      (∑ k ∈ S, ‖c s k‖) - (∑ k ∈ S, ‖c r k‖) ≤
        (∫ t in r..s, fourierOutputPairing S (fullProjectedConvection (c t) (c t)) (G t)).re := by
  intro c
  let a (t : ℝ) (k : WaveVector) := heatFactor ν (s - t) k • fullProjectedConvection (c t) (c t) k
  let A (k : WaveVector) := ∫ t in r..s, a t k
  obtain ⟨z, hz, hcharge⟩ := exists_normingFourierTest S A
  let G (t : ℝ) (k : WaveVector) := heatFactor ν (s - t) k • z k
  have hG (k : WaveVector) : Continuous (fun t => G t k) := by
    apply continuous_pi
    intro i
    change Continuous (fun t => heatFactor ν (s - t) k • z k i)
    simp_rw [Complex.real_smul]
    exact (Complex.continuous_ofReal.comp
      ((continuous_heatFactor ν k).comp (continuous_const.sub continuous_id))).mul continuous_const
  have hbudget (t : ℝ) (ht : t ∈ Icc r s) (k : WaveVector) : ‖G t k‖ ≤ 1 := by
    have hheat : heatFactor ν (s - t) k ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (viscousRate_nonneg hν.le k)) (sub_nonneg.mpr ht.2))
    have hnonneg : 0 ≤ heatFactor ν (s - t) k := Real.exp_nonneg _
    change ‖heatFactor ν (s - t) k • z k‖ ≤ 1
    rw [norm_real_smul_complexVelocity, abs_of_nonneg hnonneg]
    exact mul_le_one₀ hheat (norm_nonneg _) (hz k)
  refine ⟨G, hG, hbudget, ?_⟩
  have hPair (t : ℝ) : fourierOutputPairing S (fullProjectedConvection (c t) (c t)) (G t) =
      fourierOutputPairing S (a t) z := by
    unfold fourierOutputPairing
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    change fullProjectedConvection (c t) (c t) k i * conj (heatFactor ν (s - t) k • z k i) =
      (heatFactor ν (s - t) k • fullProjectedConvection (c t) (c t) k i) * conj (z k i)
    simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]
    ring
  have hdec := uniformFourierDecayOn_of_smooth_periodic_prefix hu.velocitySmooth hu.velocityPeriodic hs
  have hc (k : WaveVector) := hu.continuousOn_velocityFourierCoeff hs k
  have ha (k : WaveVector) : ContinuousOn (fun t => a t k) (Icc r s) := by
    exact continuousOn_heat_weighted k ((smooth_lerayMode k).continuous.comp_continuousOn
      ((continuousOn_fullConvection hdec hdec hc hc k).mono (Icc_subset_Icc_left hr)))
  simp_rw [hPair]
  rw [intervalIntegral_fourierOutputPairing S a z hrs (fun k _ => ha k)]
  exact (hu.fourierBlock_growth_le_impulse hν hr hrs hs S).trans hcharge

theorem SolvesOn.exists_fourierDetector_of_block_growth {T ν r s : ℝ} {u₀ : Space → Space}
    {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (S : Finset WaveVector) :
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    ∃ G : ℝ → WaveVector → ComplexVelocity, (∀ k, Continuous (fun t => G t k)) ∧
      (∀ t ∈ Icc r s, (∑ k ∈ S, ‖G t k‖) ≤ (S.card : ℝ)) ∧
      (∑ k ∈ S, ‖c s k‖) - (∑ k ∈ S, ‖c r k‖) ≤
        (∫ t in r..s, fourierOutputPairing S (fullProjectedConvection (c t) (c t)) (G t)).re := by
  obtain ⟨G, hG, hmode, hcharge⟩ := hu.exists_fourierDetector_with_mode_bound_of_block_growth hν hr hrs hs S
  refine ⟨G, hG, fun t ht => ?_, hcharge⟩
  calc
    _ ≤ ∑ _k ∈ S, (1 : ℝ) := Finset.sum_le_sum fun k _ => hmode t ht k
    _ = _ := by simp

/-- Time normalization multiplies the detector's impulse by the square of the chart
    scale. The coefficient weight can be chosen independently of the normalized clock. -/
theorem SolvesOn.exists_weighted_normalized_fourierDetector_of_block_growth
    {T ν r s scale weight : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T)
    (hscale : 0 < scale) (hweight : 0 ≤ weight) (origin : ℝ) (S : Finset WaveVector) :
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    let l := normalizedTime scale origin r
    let b := normalizedTime scale origin s
    ∃ G : ℝ → WaveVector → ComplexVelocity, (∀ k, Continuous (fun τ => G τ k)) ∧
      (∀ τ ∈ Icc l b, ∀ k, ‖G τ k‖ ≤ weight) ∧
      (scale ^ 2 * weight) * ((∑ k ∈ S, ‖c s k‖) - ∑ k ∈ S, ‖c r k‖) ≤
        (∫ τ in Ioc l b, normalizedConvectionPairing S scale origin u G τ).re := by
  intro c l b
  obtain ⟨g, hg, hgbudget, hgcharge⟩ := hu.exists_fourierDetector_with_mode_bound_of_block_growth hν hr hrs hs S
  let G (τ : ℝ) (k : WaveVector) := (weight : ℂ) • g (physicalTime scale origin τ) k
  have htime : Continuous (physicalTime scale origin) := by
    unfold physicalTime
    fun_prop
  refine ⟨G, fun k => ((hg k).comp htime).const_smul (weight : ℂ), ?_, ?_⟩
  · intro τ hτ k
    have ht : physicalTime scale origin τ ∈ Icc r s :=
      ⟨(physicalTime_normalizedTime hscale.ne' origin r).symm.trans_le
          (physicalTime_monotone scale origin hτ.1),
        (physicalTime_monotone scale origin hτ.2).trans_eq (physicalTime_normalizedTime hscale.ne' origin s)⟩
    simp only [G, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hweight]
    exact mul_le_of_le_one_right hweight (hgbudget _ ht k)
  · let f (q : ℝ) := fourierOutputPairing S (fullProjectedConvection (c q) (c q)) (g q)
    have hpair (τ : ℝ) : normalizedConvectionPairing S scale origin u G τ =
        (weight : ℂ) * f (physicalTime scale origin τ) := by
      simp only [normalizedConvectionPairing, f, c, fourierOutputPairing, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
      simp only [G, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]
      ring
    have hclock : (∫ τ in l..b, f (physicalTime scale origin τ)) = scale ^ 2 • (∫ q in r..s, f q) := by
      have h := intervalIntegral.integral_comp_mul_add (a := l) (b := b) (c := scale⁻¹ ^ 2)
        f (pow_ne_zero _ (inv_ne_zero hscale.ne')) origin
      change (∫ τ in l..b, f (physicalTime scale origin τ)) =
        (scale⁻¹ ^ 2)⁻¹ • (∫ q in physicalTime scale origin l..physicalTime scale origin b, f q) at h
      rwa [physicalTime_normalizedTime hscale.ne', physicalTime_normalizedTime hscale.ne', inv_pow, inv_inv] at h
    have hpull := intervalIntegral.integral_const_mul (μ := volume) (a := l) (b := b) (weight : ℂ)
      (fun τ => f (physicalTime scale origin τ))
    simp_rw [hpair]
    rw [← intervalIntegral.integral_of_le (normalizedTime_monotone scale origin hrs)]
    change _ ≤ (∫ τ in l..b, (weight : ℂ) * f (physicalTime scale origin τ)).re
    calc
      _ ≤ (scale ^ 2 * weight) * (∫ q in r..s, f q).re :=
        mul_le_mul_of_nonneg_left hgcharge (mul_nonneg (sq_nonneg _) hweight)
      _ = ((weight : ℂ) * (scale ^ 2 • (∫ q in r..s, f q))).re := by
        simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        ring
      _ = _ := (congrArg Complex.re
        (hpull.trans (congrArg (fun z : ℂ => (weight : ℂ) * z) hclock))).symm

/-- Every regular reset of a finite terminal solution produces a normalized Fourier detector
    after an arbitrary finite set of output frequencies has been excluded. -/
theorem FiniteTerminalTime.exists_normalized_fourierDetector_after_reset
    {T ν r scale level : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hT : FiniteTerminalTime ν u₀ T) (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hr : r ∈ Ico 0 T) (hscale : 0 < scale) (hlevel : 0 < level)
    (origin : ℝ) (S : Finset WaveVector) :
    ∃ t ∈ Ioo r T, ∃ Q : Finset WaveVector, Disjoint Q S ∧
      (∑ k ∈ Q, ‖velocityFourierCoeff (fun x => u (x, t)) k‖) = level ∧
      (∀ q ∈ Ico r t, (∑ k ∈ Q, ‖velocityFourierCoeff (fun x => u (x, q)) k‖) < level) ∧
      ∃ G : ℝ → WaveVector → ComplexVelocity, (∀ k, Continuous (fun τ => G τ k)) ∧
        (∀ τ ∈ Icc (normalizedTime scale origin r) (normalizedTime scale origin t),
          (∑ k ∈ Q, ‖G τ k‖) ≤ (Q.card : ℝ)) ∧
        scale ^ 2 * (level / 2) <
          (∫ τ in Ioc (normalizedTime scale origin r) (normalizedTime scale origin t),
            normalizedConvectionPairing Q scale origin u G τ).re := by
  let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
  have hmass : Summable (fun k => ‖c r k‖) := by
    simpa only [c, waveWeight, pow_zero, one_mul] using
      summable_weighted_velocityFourierCoeff (hu.smoothPeriodicSolenoidal_slice hr) 0
  obtain ⟨S', hsmall⟩ := exists_finite_small_mass_tails hmass (show 0 < level / 4 by positivity)
  obtain ⟨t, ht, Q, hQ, hhit, hfirst⟩ := hT.exists_first_fourierBlock_crossing hu hν hr (S ∪ S') hlevel
  have hQ₁ := Finset.disjoint_of_subset_right Finset.subset_union_left hQ
  have hQ₂ := Finset.disjoint_of_subset_right Finset.subset_union_right hQ
  have hgrow : level / 2 < (∑ k ∈ Q, ‖c t k‖) - ∑ k ∈ Q, ‖c r k‖ := by
    change (∑ k ∈ Q, ‖c t k‖) = level at hhit
    rw [hhit]
    linarith [hsmall Q hQ₂]
  obtain ⟨G, hG, hmode, hcharge⟩ :=
    hu.exists_weighted_normalized_fourierDetector_of_block_growth hν hr.1 ht.1.le ht.2 hscale zero_le_one origin Q
  simp only [mul_one] at hcharge
  refine ⟨t, ht, Q, hQ₁, hhit, hfirst, G, hG, ?_,
    (mul_lt_mul_of_pos_left hgrow (sq_pos_of_pos hscale)).trans_le hcharge⟩
  intro τ hτ
  calc
    _ ≤ ∑ _k ∈ Q, (1 : ℝ) := Finset.sum_le_sum fun k _ => hmode τ hτ k
    _ = _ := by simp

end NavierStokes
