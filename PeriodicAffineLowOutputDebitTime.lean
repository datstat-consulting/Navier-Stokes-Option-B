import PeriodicAffineLowOutputDebit
import PeriodicProjectedConvectionCollarTime

open Filter MeasureTheory Set
open scoped Classical

namespace NavierStokes

/-- The normalized time integral of the physical gradient power is the
    dissipation on the same physical prefix, with the exact clock factor. -/
theorem SolvesOn.integrableOn_normalizedCellGradient_eq_dissipation {T ν r s origin scale : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (hscale : 0 < scale) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (cell : Space) :
    let l := normalizedTime scale origin r
    let q := normalizedTime scale origin s
    let G (τ : ℝ) := cellIntegral cell (gradientSquared (fun x => u (x, physicalTime scale origin τ)))
    IntegrableOn G (Ioc l q) ∧ ν * (∫ τ in Ioc l q, G τ) =
      scale ^ 2 * (dissipationMeasure T ν cell u (Ioc r s)).toReal := by
  intro l q G
  let F (τ : ℝ) := dissipationDensity T 1 cell u (physicalTime scale origin τ)
  have hlq : l ≤ q := normalizedTime_monotone scale origin hrs
  have hFPhys : IntervalIntegrable (dissipationDensity T 1 cell u) volume r s :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hrs).mpr
      ((dissipationDensity_integrableOn hu.velocitySmooth hs cell).mono_set
        (fun _ ht => ⟨hr.trans ht.1.le, ht.2⟩))
  have hFInt : IntegrableOn F (Ioc l q) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hlq).mp (by
    have h := (hFPhys.comp_add_right origin).comp_mul_left (c := scale⁻¹ ^ 2)
    simpa only [F, l, q, physicalTime, normalizedTime, inv_pow, div_inv_eq_mul, mul_comm (scale ^ 2)] using h)
  have hEq (τ : ℝ) (hτ : τ ∈ Ioc l q) : F τ = G τ := by
    have ht := physicalTime_mem_Ico hscale.ne' hr hs ⟨hτ.1.le, hτ.2⟩
    unfold F G
    rw [dissipationDensity_slice (hu.velocitySmooth.differentiableOn (by simp)) ht, one_mul]
  refine ⟨hFInt.congr (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    exact hEq τ hτ), ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioc hEq, ← intervalIntegral.integral_of_le hlq,
    dissipationMeasure_Ioc hu.velocitySmooth hν hr hrs hs]
  change ν * (∫ τ in l..q, dissipationDensity T 1 cell u (physicalTime scale origin τ)) =
    scale ^ 2 * ∫ x in r..s, dissipationDensity T ν cell u x
  rw [intervalIntegral_comp_physicalTime hscale.ne' origin r s]
  have hD : dissipationDensity T ν cell u = fun x => ν * dissipationDensity T 1 cell u x := by
    funext x
    simp [dissipationDensity]
  rw [hD, intervalIntegral.integral_const_mul]
  ring

theorem continuousOn_retainedConvectionWork {I : Set ℝ} (E N : Finset WaveVector)
    {a b v : ℝ → WaveVector → ComplexVelocity}
    (ha : ∀ τ q, q ∉ N → a τ q = 0) (hv : ∀ τ q, q ∈ E → waveDot q (v τ q) = 0)
    (hA : ∀ q, ContinuousOn (fun τ => a τ q) I) (hB : ∀ q, ContinuousOn (fun τ => b τ q) I)
    (hV : ∀ q, ContinuousOn (fun τ => v τ q) I) :
    ContinuousOn (fun τ => periodicConvectionWork E (a τ) (b τ) (v τ)) I := by
  have hEq (τ : ℝ) : periodicConvectionWork E (a τ) (b τ) (v τ) =
      periodicRawConvectionWork E N (a τ) (b τ) (v τ) :=
    inner_periodicModeSynthesis_projectedConvection_eq_sum N E (a τ) (b τ) (v τ) (ha τ) (hv τ)
  simp_rw [hEq, periodicRawConvectionWork]
  refine continuousOn_finset_sum E fun q _ => continuousOn_finset_sum N fun n _ => ?_
  apply (continuousOn_const.mul ((smooth_waveDot q).continuous.comp_continuousOn (hA n))).mul
  refine continuousOn_finset_sum _ fun i _ => ?_
  exact (Complex.continuous_conj.comp_continuousOn ((continuous_apply i).comp_continuousOn (hV q))).mul
    ((continuous_apply i).comp_continuousOn (hB (q - n)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
/-- The low-output part of the exact retained projected receiver is
    paid by dissipation on the same physical prefix, including when both
    inputs carry a common smooth gate of modulus at most one. -/
theorem SolvesOn.abs_integral_retained_affineWeightedInputsLowOutput_le_dissipation
    {T ν r s origin scale M R P B : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hscale : 0 < scale) (hM : 0 < M) (hP : 1 ≤ P)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T)
    (e : ℝ → Space ≃L[ℝ] Space) (center corner : ℝ → Space) (cell : Space)
    (θ : ℝ → Space → Space) (K₀ : Set Space) (hK₀ : IsCompact K₀) (S : Set WaveVector)
    (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (hKE : affineRetainedInputModes M R ⊆ E)
    (wInput : WaveVector → ℂ) (hInput : ∀ q, ‖wInput q‖ ≤ 1)
    (w : WaveVector → ℂ) (hw₁ : ∀ q, ‖w q‖ ≤ 1)
    (hw₀ : ∀ q, P < frequencyMagnitude q → w q = 0) :
    let J := Icc (normalizedTime scale origin r) (normalizedTime scale origin s)
    ContinuousOn (fun τ => (e τ).toContinuousLinearMap) J →
    ContinuousOn center J →
    ContinuousOn (fun q : ℝ × Space => θ q.1 q.2) (J ×ˢ univ) →
    (∀ τ ∈ J, ∀ y ∉ K₀, θ τ y = 0) →
    (∀ τ ∈ J, LinearMap.det (e τ).toLinearEquiv.toLinearMap = 1) →
    (∀ τ ∈ J, tsupport (θ τ) ⊆ affinePosition scale (center τ) (e τ) ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner τ i) (corner τ i + 1)}) →
    (∀ τ ∈ J, Real.sqrt (∑ i : Fin 3, ∫ y, |e τ (θ τ y) i| ^ 2) ≤ B) →
    let K := affineRetainedInputModes M R
    let N := K.filter (fun n => n ∈ S)
    let clock := physicalTime scale origin
    let c (τ : ℝ) (n : WaveVector) := wInput n • velocityFourierCoeff (fun x => u (x, clock τ)) n
    let a (τ : ℝ) (n : WaveVector) := if n ∈ N then c τ n else 0
    let b (τ : ℝ) (n : WaveVector) := if n ∈ K then c τ n else 0
    let v (τ : ℝ) := affineHighOutputReceiver scale (e τ) (center τ) (θ τ)
    let vLow (τ : ℝ) := affineRetainedWeightedOutputReceiver E w (v τ)
    let low (τ : ℝ) := (periodicConvectionWork E (a τ) (b τ) (vLow τ)).re
    let I := Ioc (normalizedTime scale origin r) (normalizedTime scale origin s)
    IntegrableOn low I ∧
      ν * |∫ τ in I, low τ| ≤
        (36 * P * Real.sqrt ((5 * P) ^ 3) * M⁻¹ ^ 2 * B * Real.sqrt scale) *
          (dissipationMeasure T ν cell u (Ioc r s)).toReal := by
  intro J he hc hθ hzero hdet hCell hCap K N clock c a b v vLow low I
  let l := normalizedTime scale origin r
  let q := normalizedTime scale origin s
  let F (τ : ℝ) := dissipationDensity T 1 cell u (clock τ)
  let Q := 36 * P * Real.sqrt ((5 * P) ^ 3) * M⁻¹ ^ 2
  let D := Q * (Real.sqrt (scale⁻¹ ^ 3) * B)
  have hlq : l ≤ q := normalizedTime_monotone scale origin hrs
  have hCclock : Continuous clock := (continuous_const.mul continuous_id).add continuous_const
  have hMap : MapsTo clock J (Icc 0 s) := by
    intro τ hτ
    exact ⟨hr.trans ((physicalTime_normalizedTime hscale.ne' origin r).symm.trans_le
      (physicalTime_monotone scale origin hτ.1)),
      (physicalTime_monotone scale origin hτ.2).trans_eq (physicalTime_normalizedTime hscale.ne' origin s)⟩
  have hModes (n : WaveVector) : ContinuousOn (fun τ => c τ n) J :=
    continuousOn_const.smul ((hu.continuousOn_velocityFourierCoeff hs n).comp hCclock.continuousOn hMap)
  have hA (n : WaveVector) : ContinuousOn (fun τ => a τ n) J := by
    by_cases hn : n ∈ N
    · simpa only [a, if_pos hn] using hModes n
    · simpa only [a, if_neg hn] using (continuousOn_const (c := (0 : ComplexVelocity)) (s := J))
  have hB (n : WaveVector) : ContinuousOn (fun τ => b τ n) J := by
    by_cases hn : n ∈ K
    · simpa only [b, if_pos hn] using hModes n
    · simpa only [b, if_neg hn] using (continuousOn_const (c := (0 : ComplexVelocity)) (s := J))
  have hV (n : WaveVector) : ContinuousOn (fun τ => vLow τ n) J := by
    by_cases hn : n ∈ E
    · have hv' : ContinuousOn (fun τ => v τ n) J :=
        continuousOn_affineHighOutputReceiver_of_compact_support scale e he center hc θ K₀ hK₀ hθ hzero n
      simpa only [vLow, affineRetainedWeightedOutputReceiver, if_pos hn] using
        (continuousOn_const (c := w n)).smul ((smooth_lerayMode n).continuous.comp_continuousOn hv')
    · simpa only [vLow, affineRetainedWeightedOutputReceiver, if_neg hn] using
        (continuousOn_const (c := (0 : ComplexVelocity)) (s := J))
  have ha (τ : ℝ) (n : WaveVector) (hn : n ∉ N) : a τ n = 0 := if_neg hn
  have hv (τ : ℝ) (n : WaveVector) (_ : n ∈ E) : waveDot n (vLow τ n) = 0 := by
    by_cases hn : n ∈ E <;> simp [vLow, affineRetainedWeightedOutputReceiver, hn, waveDot_smul]
  have hLow : ContinuousOn low J := Complex.continuous_re.comp_continuousOn
    (continuousOn_retainedConvectionWork E N ha hv hA hB hV)
  have hLowI : IntegrableOn low I := (intervalIntegrable_iff_integrableOn_Ioc_of_le hlq).mp
    (hLow.intervalIntegrable_of_Icc hlq)
  refine ⟨hLowI, ?_⟩
  have hFPhys : IntervalIntegrable (dissipationDensity T 1 cell u) volume r s :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hrs).mpr
      ((dissipationDensity_integrableOn hu.velocitySmooth hs cell).mono_set
        (fun _ ht => ⟨hr.trans ht.1.le, ht.2⟩))
  have hFInt : IntegrableOn F I := (intervalIntegrable_iff_integrableOn_Ioc_of_le hlq).mp (by
    have h := (hFPhys.comp_add_right origin).comp_mul_left (c := scale⁻¹ ^ 2)
    simpa only [F, clock, l, q, physicalTime, normalizedTime, inv_pow, div_inv_eq_mul,
      mul_comm (scale ^ 2)] using h)
  have hFIntegral : ν * (∫ τ in I, F τ) = scale ^ 2 *
      (dissipationMeasure T ν cell u (Ioc r s)).toReal := by
    change ν * (∫ τ in Ioc l q, F τ) = _
    rw [← intervalIntegral.integral_of_le hlq, dissipationMeasure_Ioc hu.velocitySmooth hν.le hr hrs hs]
    change ν * (∫ τ in l..q, dissipationDensity T 1 cell u (physicalTime scale origin τ)) =
      scale ^ 2 * ∫ x in r..s, dissipationDensity T ν cell u x
    rw [intervalIntegral_comp_physicalTime hscale.ne' origin r s]
    have hD : dissipationDensity T ν cell u = fun x => ν * dissipationDensity T 1 cell u x := by
      funext x
      simp [dissipationDensity]
    rw [hD, intervalIntegral.integral_const_mul]
    ring
  have hpoint (τ : ℝ) (hτ : τ ∈ J) : |low τ| ≤ D * F τ := by
    have ht : clock τ ∈ Ico 0 T := physicalTime_mem_Ico hscale.ne' hr hs hτ
    have hθτ : Continuous (θ τ) :=
      continuousOn_univ.mp (hθ.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ _ => ⟨hτ, mem_univ _⟩))
    have hbound := norm_retained_affineWeightedLowOutput_work_le (R := R) hM hP hscale (e τ) (hdet τ hτ)
      (center τ) (corner τ) hθτ (hCell τ hτ) E hE₀ hKE S (c τ) w hw₁ hw₀
    let G := cellIntegral cell (gradientSquared (fun x => u (x, clock τ)))
    have hG : 0 ≤ G := integral_nonneg (gradientSquared_nonneg _)
    have hGle : (∑ n ∈ K, ∑ i : Fin 3, (frequencyMagnitude n * ‖c τ n i‖) ^ 2) ≤ G := by
      refine le_trans ?_ (sum_sq_weighted_velocityFourierCoeff_components_le_cellGradient
        (hu.smoothPeriodicSolenoidal_slice ht).1 (hu.smoothPeriodicSolenoidal_slice ht).2.1 cell K)
      refine Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun i _ => ?_
      apply pow_le_pow_left₀ (mul_nonneg (frequencyMagnitude_nonneg _) (norm_nonneg _)) _ 2
      apply mul_le_mul_of_nonneg_left _ (frequencyMagnitude_nonneg _)
      simp only [c, Pi.smul_apply, norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hInput n)
    have hY : Real.sqrt (scale⁻¹ ^ 3 * ∑ i : Fin 3, ∫ y, |e τ (θ τ y) i| ^ 2) ≤
        Real.sqrt (scale⁻¹ ^ 3) * B := by
      rw [Real.sqrt_mul (show 0 ≤ scale⁻¹ ^ 3 by positivity)]
      exact mul_le_mul_of_nonneg_left (hCap τ hτ) (Real.sqrt_nonneg _)
    have hEq : F τ = G := by
      unfold F G
      rw [dissipationDensity_slice (hu.velocitySmooth.differentiableOn (by simp)) ht, one_mul]
    have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
    calc
      _ ≤ ‖periodicConvectionWork E (a τ) (b τ) (vLow τ)‖ := Complex.abs_re_le_norm _
      _ ≤ _ := hbound.trans
        ((mul_le_mul (mul_le_mul_of_nonneg_left hGle hQ) hY (Real.sqrt_nonneg _)
          (mul_nonneg hQ hG)).trans_eq (by rw [hEq]; dsimp only [D]; ring))
  have hAbs : |∫ τ in I, low τ| ≤ ∫ τ in I, D * F τ := by
    refine abs_integral_le_integral_abs.trans (integral_mono_ae hLowI.abs (hFInt.const_mul D) ?_)
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Ioc)] with τ hτ
    exact hpoint τ ⟨hτ.1.le, hτ.2⟩
  have hScale : scale ^ 2 * Real.sqrt (scale⁻¹ ^ 3) = Real.sqrt scale := by
    rw [← Real.sqrt_sq (sq_nonneg scale), ← Real.sqrt_mul (sq_nonneg (scale ^ 2))]
    congr 1
    field_simp [hscale.ne']
  calc
    _ ≤ ν * ∫ τ in I, D * F τ := mul_le_mul_of_nonneg_left hAbs hν.le
    _ = D * (ν * ∫ τ in I, F τ) := by rw [integral_const_mul]; ring
    _ = _ := by rw [hFIntegral]; dsimp only [D, Q]; rw [← hScale]; ring

set_option maxRecDepth 4096 in
/-- The weighted output debit with the original unweighted input modes. -/
theorem SolvesOn.abs_integral_retained_affineWeightedLowOutput_le_dissipation
    {T ν r s origin scale M R P B : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hscale : 0 < scale) (hM : 0 < M) (hP : 1 ≤ P)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T)
    (e : ℝ → Space ≃L[ℝ] Space) (center corner : ℝ → Space) (cell : Space)
    (θ : ℝ → Space → Space) (K₀ : Set Space) (hK₀ : IsCompact K₀) (S : Set WaveVector)
    (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (hKE : affineRetainedInputModes M R ⊆ E)
    (w : WaveVector → ℂ) (hw₁ : ∀ q, ‖w q‖ ≤ 1)
    (hw₀ : ∀ q, P < frequencyMagnitude q → w q = 0) :
    let J := Icc (normalizedTime scale origin r) (normalizedTime scale origin s)
    ContinuousOn (fun τ => (e τ).toContinuousLinearMap) J →
    ContinuousOn center J →
    ContinuousOn (fun q : ℝ × Space => θ q.1 q.2) (J ×ˢ univ) →
    (∀ τ ∈ J, ∀ y ∉ K₀, θ τ y = 0) →
    (∀ τ ∈ J, LinearMap.det (e τ).toLinearEquiv.toLinearMap = 1) →
    (∀ τ ∈ J, tsupport (θ τ) ⊆ affinePosition scale (center τ) (e τ) ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner τ i) (corner τ i + 1)}) →
    (∀ τ ∈ J, Real.sqrt (∑ i : Fin 3, ∫ y, |e τ (θ τ y) i| ^ 2) ≤ B) →
    let K := affineRetainedInputModes M R
    let N := K.filter (fun n => n ∈ S)
    let clock := physicalTime scale origin
    let c (τ : ℝ) := velocityFourierCoeff (fun x => u (x, clock τ))
    let a (τ : ℝ) (n : WaveVector) := if n ∈ N then c τ n else 0
    let b (τ : ℝ) (n : WaveVector) := if n ∈ K then c τ n else 0
    let v (τ : ℝ) := affineHighOutputReceiver scale (e τ) (center τ) (θ τ)
    let vLow (τ : ℝ) := affineRetainedWeightedOutputReceiver E w (v τ)
    let low (τ : ℝ) := (periodicConvectionWork E (a τ) (b τ) (vLow τ)).re
    let I := Ioc (normalizedTime scale origin r) (normalizedTime scale origin s)
    IntegrableOn low I ∧
      ν * |∫ τ in I, low τ| ≤
        (36 * P * Real.sqrt ((5 * P) ^ 3) * M⁻¹ ^ 2 * B * Real.sqrt scale) *
          (dissipationMeasure T ν cell u (Ioc r s)).toReal := by
  simpa only [one_smul] using
    hu.abs_integral_retained_affineWeightedInputsLowOutput_le_dissipation (B := B)
      hν hscale hM hP hr hrs hs e center corner cell θ K₀ hK₀ S E hE₀ hKE
        (fun _ => 1) (fun _ => by simp) w hw₁ hw₀

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5900000 in
/-- The physical dissipation debit for the sharp indicator cutoff. -/
theorem SolvesOn.abs_integral_retained_affineLowOutput_le_dissipation
    {T ν r s origin scale M R P B : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hscale : 0 < scale) (hM : 0 < M) (hP : 1 ≤ P)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T)
    (e : ℝ → Space ≃L[ℝ] Space) (center corner : ℝ → Space) (cell : Space)
    (θ : ℝ → Space → Space) (K₀ : Set Space) (hK₀ : IsCompact K₀) (S : Set WaveVector) :
    let J := Icc (normalizedTime scale origin r) (normalizedTime scale origin s)
    ContinuousOn (fun τ => (e τ).toContinuousLinearMap) J →
    ContinuousOn center J →
    ContinuousOn (fun q : ℝ × Space => θ q.1 q.2) (J ×ˢ univ) →
    (∀ τ ∈ J, ∀ y ∉ K₀, θ τ y = 0) →
    (∀ τ ∈ J, LinearMap.det (e τ).toLinearEquiv.toLinearMap = 1) →
    (∀ τ ∈ J, tsupport (θ τ) ⊆ affinePosition scale (center τ) (e τ) ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner τ i) (corner τ i + 1)}) →
    (∀ τ ∈ J, Real.sqrt (∑ i : Fin 3, ∫ y, |e τ (θ τ y) i| ^ 2) ≤ B) →
    let K := affineRetainedInputModes M R
    let N := K.filter (fun n => n ∈ S)
    let E := affineRetainedConvectionModes M R
    let clock := physicalTime scale origin
    let c (τ : ℝ) := velocityFourierCoeff (fun x => u (x, clock τ))
    let a (τ : ℝ) (n : WaveVector) := if n ∈ N then c τ n else 0
    let b (τ : ℝ) (n : WaveVector) := if n ∈ K then c τ n else 0
    let v (τ : ℝ) := affineHighOutputReceiver scale (e τ) (center τ) (θ τ)
    let vLow (τ : ℝ) := affineRetainedLowOutputReceiver E P (v τ)
    let low (τ : ℝ) := (periodicConvectionWork E (a τ) (b τ) (vLow τ)).re
    let I := Ioc (normalizedTime scale origin r) (normalizedTime scale origin s)
    IntegrableOn low I ∧
      ν * |∫ τ in I, low τ| ≤
        (36 * P * Real.sqrt ((5 * P) ^ 3) * M⁻¹ ^ 2 * B * Real.sqrt scale) *
          (dissipationMeasure T ν cell u (Ioc r s)).toReal := by
  intro J he hc hθ hzero hdet hCell hCap K N E clock c a b v vLow low I
  let w (q : WaveVector) : ℂ := if frequencyMagnitude q ≤ P then 1 else 0
  have hw₁ (q : WaveVector) : ‖w q‖ ≤ 1 := by
    by_cases hq : frequencyMagnitude q ≤ P <;> simp [w, hq]
  have hw₀ (q : WaveVector) (hq : P < frequencyMagnitude q) : w q = 0 := if_neg hq.not_ge
  have hEq (τ : ℝ) : affineRetainedWeightedOutputReceiver E w (v τ) = vLow τ := by
    funext q
    by_cases hq : q ∈ E <;> by_cases hp : frequencyMagnitude q ≤ P <;>
      simp [vLow, affineRetainedWeightedOutputReceiver, affineRetainedLowOutputReceiver, w, hq, hp]
  have h := hu.abs_integral_retained_affineWeightedLowOutput_le_dissipation (R := R) hν hscale hM hP
    hr hrs hs e center corner cell θ K₀ hK₀ S E (zero_notMem_affineRetainedConvectionModes hM.le)
    (affineRetainedInputModes_subset_convectionModes M R) w hw₁ hw₀ he hc hθ hzero hdet hCell hCap
  change IntegrableOn (fun τ => (periodicConvectionWork E (a τ) (b τ)
    (affineRetainedWeightedOutputReceiver E w (v τ))).re) I ∧
    ν * |∫ τ in I, (periodicConvectionWork E (a τ) (b τ)
      (affineRetainedWeightedOutputReceiver E w (v τ))).re| ≤ _ at h
  simpa only [hEq] using h

/-- Restricting a supported input to its own finite section leaves the
    signed Fourier work unchanged. -/
theorem periodicConvectionWork_restrict_supported_inputs_eq
    (E D₀ D₁ : Finset WaveVector) (a b v : WaveVector → ComplexVelocity)
    (ha : ∀ n ∉ D₀, a n = 0) (hb : ∀ n ∉ D₁, b n = 0) :
    periodicConvectionWork E (fun n => if n ∈ D₀ then a n else 0)
      (fun n => if n ∈ D₁ then b n else 0) v = periodicConvectionWork E a b v := by
  have h₀ : (fun n => if n ∈ D₀ then a n else 0) = a := by
    funext n
    by_cases hn : n ∈ D₀ <;> simp [hn, ha n]
  have h₁ : (fun n => if n ∈ D₁ then b n else 0) = b := by
    funext n
    by_cases hn : n ∈ D₁ <;> simp [hn, hb n]
  rw [h₀, h₁]

#print axioms SolvesOn.abs_integral_retained_affineWeightedLowOutput_le_dissipation
#print axioms SolvesOn.abs_integral_retained_affineLowOutput_le_dissipation

end NavierStokes
