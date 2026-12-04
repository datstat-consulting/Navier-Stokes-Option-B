import PeriodicAffineUltraLowSecondDebit
import PeriodicAffineOwnedReceiverEnergyCap

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4500000 in
/-- The exact weighted cutoff-adjoint work with a differentiated input at
    frequency at most `scale^γ` is small on a bounded normalized window. -/
theorem exists_abs_integral_cutoffAdjoint_ultraLowSecond_le :
    ∃ C ≥ (0 : ℝ), ∀ {T ν r s scale origin γ B : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure},
    ∀ (hu : SolvesOn (before T) ν u₀ u p), 0 ≤ ν → 0 ≤ r → r ≤ s → s < T → 0 < scale → 0 ≤ B →
    ∀ (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (w : Fin 3 → WaveVector → ℂ),
    let M := scale ^ γ
    (∀ i, ∀ n ∈ E, ‖w i n‖ ≤ 1) →
    (∀ n ∈ E, frequencyMagnitude n ≤ M → w 0 n = 0 ∧ w 2 n = 0) →
    (∀ n ∈ E, M < frequencyMagnitude n → w 1 n = 0) →
    ∀ (e : ℝ → Space ≃L[ℝ] Space) (center corner : ℝ → Space) (χ : V → ℝ) (Φ : V × ℝ → C³),
    let a := normalizedTime scale origin r
    let b := normalizedTime scale origin s
    let J := Icc a b
    let clock := physicalTime scale origin
    let ψ (τ : ℝ) (y : Space) := χ (chart.symm y) • complexPacketRealVelocity (Φ (chart.symm y, τ))
    ContinuousOn (fun τ => (e τ).toContinuousLinearMap) J → ContinuousOn center J →
    Continuous χ → HasCompactSupport χ → ContinuousOn Φ (univ ×ˢ J) →
    (∀ τ ∈ J, LinearMap.det (e τ).toLinearEquiv.toLinearMap = 1) →
    (∀ τ ∈ J, tsupport (ψ τ) ⊆ affinePosition scale (center τ) (e τ) ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner τ i) (corner τ i + 1)}) →
    (∀ τ ∈ J, Real.sqrt (∑ i : Fin 3, ∫ y, |e τ (ψ τ y) i| ^ 2) ≤ B) →
    let c (τ : ℝ) (i : Fin 3) (n : WaveVector) :=
      if n ∈ E then w i n • velocityFourierCoeff (fun x => u (x, clock τ)) n else 0
    let v (τ : ℝ) := affineRetainedWeightedOutputReceiver E (w 2)
      (affineHighOutputReceiver scale (e τ) (center τ) (ψ τ))
    let work (τ : ℝ) := (periodicConvectionWork E (c τ 0) (c τ 1) (v τ)).re
    IntegrableOn work (Ioc a b) ∧
    |∫ τ in Ioc a b, work τ| ≤
      C * scale ^ (5 * γ / 2 - 3 / 2) * cellEnergy 0 u₀ * B * (scale ^ 2 * (s - r)) := by
  obtain ⟨C, hC, hpoint⟩ := exists_norm_affineReceiver_lowSecondWork_le
  refine ⟨C, hC, ?_⟩
  intro T ν r s scale origin γ B u₀ u p hu hν hr hrs hs hscale hB E hE₀ w M hw hhigh hlow
    e center corner χ Φ a b J clock ψ he hcenter hχ hχc hΦ hdet hcell hcap c v work
  have hab : a ≤ b := normalizedTime_monotone scale origin hrs
  have hψ (τ : ℝ) (hτ : τ ∈ J) : Continuous (ψ τ) := by
    have hΦτ : Continuous (fun y : Space => Φ (chart.symm y, τ)) := continuousOn_univ.mp
      (hΦ.comp (chart.symm.continuous.prodMk continuous_const).continuousOn (fun _ _ => ⟨mem_univ _, hτ⟩))
    exact (hχ.comp chart.symm.continuous).smul (complexPacketRealVelocity.continuous.comp hΦτ)
  have hClock : Continuous clock := (continuous_const.mul continuous_id).add continuous_const
  have hClockRange (τ : ℝ) (hτ : τ ∈ J) : clock τ ∈ Ico 0 T :=
    physicalTime_mem_Ico hscale.ne' hr hs hτ
  have hClockPrefix : MapsTo clock J (Icc 0 s) := by
    intro τ hτ
    exact ⟨(hClockRange τ hτ).1, (physicalTime_monotone scale origin hτ.2).trans_eq
      (physicalTime_normalizedTime hscale.ne' origin s)⟩
  have hψC : ContinuousOn (fun q : ℝ × Space => ψ q.1 q.2) (J ×ˢ univ) := by
    have hΦ' : ContinuousOn (fun q : ℝ × Space => Φ (chart.symm q.2, q.1)) (J ×ˢ univ) :=
      hΦ.comp ((chart.symm.continuous.comp continuous_snd).prodMk continuous_fst).continuousOn
        (fun _ hq => ⟨mem_univ _, hq.1⟩)
    exact (((hχ.comp chart.symm.continuous).comp continuous_snd).continuousOn).smul
      (complexPacketRealVelocity.continuous.comp_continuousOn hΦ')
  let K := tsupport (χ ∘ chart.symm)
  have hK : IsCompact K := hχc.comp_homeomorph chart.symm.toHomeomorph
  have hzero (τ : ℝ) (_ : τ ∈ J) (y : Space) (hy : y ∉ K) : ψ τ y = 0 := by
    have h := image_eq_zero_of_notMem_tsupport (f := χ ∘ chart.symm) hy
    change χ (chart.symm y) = 0 at h
    simp only [ψ, h, zero_smul]
  have hc (i : Fin 3) (n : WaveVector) : ContinuousOn (fun τ => c τ i n) J := by
    by_cases hn : n ∈ E
    · simpa only [c, if_pos hn] using (continuousOn_const (c := w i n)).smul
        ((hu.continuousOn_velocityFourierCoeff hs n).comp hClock.continuousOn hClockPrefix)
    · simpa only [c, if_neg hn] using (continuousOn_const (c := (0 : ComplexVelocity)) (s := J))
  have hv (n : WaveVector) : ContinuousOn (fun τ => v τ n) J := by
    by_cases hn : n ∈ E
    · have hMode := continuousOn_affineHighOutputReceiver_of_compact_support scale e he center hcenter
        ψ K hK hψC hzero n
      simpa only [v, affineRetainedWeightedOutputReceiver, if_pos hn] using
        (continuousOn_const (c := w 2 n)).smul ((smooth_lerayMode n).continuous.comp_continuousOn hMode)
    · simpa only [v, affineRetainedWeightedOutputReceiver, if_neg hn] using
        (continuousOn_const (c := (0 : ComplexVelocity)) (s := J))
  have hwC : ContinuousOn work J := Complex.continuous_re.comp_continuousOn
    (continuousOn_retainedConvectionWork E E (fun τ n hn => if_neg hn)
      (fun τ n hn => by simp [v, affineRetainedWeightedOutputReceiver, hn, waveDot_smul]) (hc 0) (hc 1) hv)
  have hworkI : IntervalIntegrable work volume a b := hwC.intervalIntegrable_of_Icc hab
  have hM : 0 ≤ M := (Real.rpow_pos_of_pos hscale γ).le
  let cap := C * (M ^ 2 * Real.sqrt M) * Real.sqrt (scale⁻¹ ^ 3) * cellEnergy 0 u₀ * B
  have hwork (τ : ℝ) (hτ : τ ∈ J) : |work τ| ≤ cap :=
    (Complex.abs_re_le_norm _).trans (hpoint hu hν (hClockRange τ hτ) hscale hM hB
      (e τ) (hdet τ hτ) (center τ) (corner τ) (ψ τ) (hψ τ hτ) (hcell τ hτ) (hcap τ hτ)
      E hE₀ w hw hhigh hlow)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hworkI, ?_⟩
  rw [← intervalIntegral.integral_of_le hab, ← Real.norm_eq_abs]
  have hterm : (M ^ 2 * Real.sqrt M) * Real.sqrt (scale⁻¹ ^ 3) = scale ^ (5 * γ / 2 - 3 / 2) := by
    have hP : M ^ 2 = scale ^ (γ * 2) := by
      change (scale ^ γ) ^ (2 : ℕ) = scale ^ (γ * 2)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hscale.le]
      norm_num
    have hQ : Real.sqrt M = scale ^ (γ * (1 / 2)) := by
      change Real.sqrt (scale ^ γ) = _
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hscale.le]
    have hR : Real.sqrt (scale⁻¹ ^ 3) = scale ^ (- (3 / 2 : ℝ)) := by
      calc
        _ = (scale⁻¹ : ℝ) ^ ((3 : ℝ) * (1 / 2)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hscale.le)]
          norm_num
        _ = _ := by rw [Real.inv_rpow hscale.le, ← Real.rpow_neg hscale.le]; norm_num
    rw [hP, hQ, hR, ← Real.rpow_add hscale, ← Real.rpow_add hscale]
    congr 1
    ring
  have hlength : b - a = scale ^ 2 * (s - r) := by dsimp only [a, b, normalizedTime]; ring
  calc
    _ ≤ cap * |b - a| := intervalIntegral.norm_integral_le_of_norm_le_const (fun τ hτ => by
      rw [uIoc_of_le hab] at hτ
      rw [Real.norm_eq_abs]
      exact hwork τ (Ioc_subset_Icc_self hτ))
    _ = _ := by rw [abs_of_nonneg (sub_nonneg.mpr hab), hlength]; dsimp only [cap]; rw [← hterm]; ring

/-- A chart exponent below `3/5` makes the low second-slot debit uniformly
    small for bounded receiver energy and normalized window length. -/
theorem exists_ultraLowSecond_debit_threshold {γ C E B duration ε : ℝ}
    (hγ : γ < 3 / 5) (hε : 0 < ε) :
    ∃ Λ ≥ (1 : ℝ), ∀ scale ≥ Λ,
      C * scale ^ (5 * γ / 2 - 3 / 2) * E * B * duration < ε := by
  have hpow : 0 < 3 / 2 - 5 * γ / 2 := by linarith
  have hlim : Tendsto (fun scale : ℝ => C * scale ^ (5 * γ / 2 - 3 / 2) * E * B * duration) atTop (𝓝 0) := by
    have h := ((((tendsto_rpow_neg_atTop hpow).const_mul C).mul_const E).mul_const B).mul_const duration
    simpa only [neg_sub, zero_mul, mul_zero] using h
  obtain ⟨L, hL⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 ε hε)
  exact ⟨max 1 L, le_max_left _ _, fun scale hscale => hL scale ((le_max_right _ _).trans hscale)⟩

/-- The low second-input work is the exact difference when the second input
    is cut above `M`. The other input and the receiver are kept fixed. -/
theorem periodicConvectionWork_sub_cutSecond_eq_lowSecond (E : Finset WaveVector) (M : ℝ)
    (a b v : WaveVector → ComplexVelocity) (ha : ∀ n ∉ E, a n = 0)
    (hv : ∀ n ∈ E, waveDot n (v n) = 0) :
    let lo (n : WaveVector) := if frequencyMagnitude n ≤ M then b n else 0
    let hi (n : WaveVector) := if frequencyMagnitude n ≤ M then 0 else b n
    periodicConvectionWork E a b v - periodicConvectionWork E a hi v = periodicConvectionWork E a lo v := by
  intro lo hi
  have hparts : lo + hi = b := by
    funext n
    by_cases hn : frequencyMagnitude n ≤ M <;> simp [lo, hi, hn]
  have hwork : periodicConvectionWork E a (lo + hi) v =
      periodicConvectionWork E a lo v + periodicConvectionWork E a hi v := by
    unfold periodicConvectionWork
    rw [inner_periodicModeSynthesis_projectedConvection_eq_sum E E _ _ _ ha hv,
      inner_periodicModeSynthesis_projectedConvection_eq_sum E E _ _ _ ha hv,
      inner_periodicModeSynthesis_projectedConvection_eq_sum E E _ _ _ ha hv]
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [hparts] at hwork
  rw [hwork, add_sub_cancel_right]

end NavierStokes
