import PeriodicForcingScaling
import PeriodicLowFrequencyAffine

/-!
# Exterior Fourier inputs in a normalized output band

Cauchy–Schwarz in the input lattice bounds each convolution mode by the
two square sums. The size of the normalized output band then controls the
forcing norm uniformly in the parabolic scale. The same estimate applied
to the exterior input gives the error made by retaining a finite section.
-/

open Filter MeasureTheory Set
open scoped Matrix Topology

namespace NavierStokes

noncomputable def periodicModeSquareSum (a : WaveVector → ComplexVelocity) : ℝ := ∑' k, ‖a k‖ ^ 2

private theorem periodicModeSquareSum_nonneg (a : WaveVector → ComplexVelocity) : 0 ≤ periodicModeSquareSum a :=
  tsum_nonneg fun _ => sq_nonneg _

private theorem summable_modeSquare_of_summable_norm {a : WaveVector → ComplexVelocity}
    (ha : Summable (fun j => ‖a j‖)) : Summable (fun j => ‖a j‖ ^ 2) :=
  (ha.mul_right (fourierMass a)).of_nonneg_of_le (fun _ => sq_nonneg _) fun j => by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (norm_le_fourierMass ha j) (norm_nonneg _)

/-- The projected convolution on one output mode extends to square
    summable input coefficients. -/
theorem norm_fullProjectedConvection_le_squareSums {a b : WaveVector → ComplexVelocity}
    (ha : Summable (fun j => ‖a j‖ ^ 2)) (hb : Summable (fun j => ‖b j‖ ^ 2)) (k : WaveVector) :
    ‖fullProjectedConvection a b k‖ ≤ 12 * frequencyMagnitude k *
      (Real.sqrt (periodicModeSquareSum a) * Real.sqrt (periodicModeSquareSum b)) := by
  have hbshift : Summable (fun j => ‖b (k - j)‖ ^ 2) := (Equiv.subLeft k).summable_iff.mpr hb
  have hB : (∑' j, ‖b (k - j)‖ ^ 2) = periodicModeSquareSum b :=
    (Equiv.subLeft k).tsum_eq (fun j => ‖b j‖ ^ 2)
  have hp : Summable (fun j => ‖a j‖ * ‖b (k - j)‖) :=
    (ha.add hbshift).of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun j => by
      nlinarith only [sq_nonneg (‖a j‖ - ‖b (k - j)‖), sq_nonneg ‖a j‖, sq_nonneg ‖b (k - j)‖]
  have hCS : (∑' j, ‖a j‖ * ‖b (k - j)‖) ≤
      Real.sqrt (periodicModeSquareSum a) * Real.sqrt (periodicModeSquareSum b) := by
    apply hp.tsum_le_of_sum_le
    intro S
    refine (Real.sum_mul_le_sqrt_mul_sqrt S (fun j => ‖a j‖) (fun j => ‖b (k - j)‖)).trans ?_
    exact mul_le_mul (Real.sqrt_le_sqrt (ha.sum_le_tsum S (fun _ _ => sq_nonneg _)))
      (Real.sqrt_le_sqrt ((hbshift.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans_eq hB))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  let C := 3 * Real.sqrt (waveLengthSq k)
  have hterm (j : WaveVector) : ‖convectionSummand k a b j‖ ≤ C * (‖a j‖ * ‖b (k - j)‖) := by
    rw [convectionSummand, norm_smul]
    exact (mul_le_mul_of_nonneg_right (norm_waveDot_le k (a j)) (norm_nonneg _)).trans_eq (mul_assoc _ _ _)
  have hdom : Summable (fun j => C * (‖a j‖ * ‖b (k - j)‖)) := hp.mul_left C
  have hn := hdom.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  have hs : ‖∑' j, convectionSummand k a b j‖ ≤ C * (Real.sqrt (periodicModeSquareSum a) *
      Real.sqrt (periodicModeSquareSum b)) := by
    refine (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum hterm hdom).trans ?_)
    rw [hp.tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hCS (by dsimp [C]; positivity)
  calc
    _ ≤ 4 * ‖frequencyUnit • ∑' j, convectionSummand k a b j‖ := norm_lerayMode_le k _
    _ = 4 * ((2 * Real.pi) * ‖∑' j, convectionSummand k a b j‖) := by rw [norm_smul, norm_frequencyUnit]
    _ ≤ 4 * ((2 * Real.pi) * (C * (Real.sqrt (periodicModeSquareSum a) * Real.sqrt (periodicModeSquareSum b)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by positivity)) (by norm_num)
    _ = _ := by dsimp [C, frequencyMagnitude]; ring

/-- The difference estimate uses one square-sum factor from the input
    difference and one from the total input energy. -/
theorem norm_fullProjectedConvection_diag_sub_le_squareSums {a b : WaveVector → ComplexVelocity}
    (ha : Summable (fun j => ‖a j‖)) (hb : Summable (fun j => ‖b j‖)) (k : WaveVector) :
    ‖fullProjectedConvection a a k - fullProjectedConvection b b k‖ ≤ 12 * frequencyMagnitude k *
      (Real.sqrt (periodicModeSquareSum a) + Real.sqrt (periodicModeSquareSum b)) *
        Real.sqrt (periodicModeSquareSum (a - b)) := by
  have ha₂ := summable_modeSquare_of_summable_norm ha
  have hb₂ := summable_modeSquare_of_summable_norm hb
  have hd₂ := summable_modeSquare_of_summable_norm (summable_fourier_norm_sub ha hb)
  rw [fullProjectedConvection_diag_sub ha hb]
  calc
    _ ≤ ‖fullProjectedConvection (a - b) a k‖ + ‖fullProjectedConvection b (a - b) k‖ := norm_add_le _ _
    _ ≤ (12 * frequencyMagnitude k * (Real.sqrt (periodicModeSquareSum (a - b)) * Real.sqrt (periodicModeSquareSum a))) +
        12 * frequencyMagnitude k * (Real.sqrt (periodicModeSquareSum b) * Real.sqrt (periodicModeSquareSum (a - b))) :=
      add_le_add (norm_fullProjectedConvection_le_squareSums hd₂ ha₂ k) (norm_fullProjectedConvection_le_squareSums hb₂ hd₂ k)
    _ = _ := by ring

private theorem periodicSectionForcingCostAtScale_le_of_mode_bound {scale R C : ℝ}
    (hscale : 1 ≤ scale) (hR : 1 ≤ R) (hC : 0 ≤ C) (O : Finset WaveVector) (hO : 0 ∉ O)
    (hband : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale) {weight : WaveVector → ℝ}
    (hw : ∀ k ∈ O, 0 ≤ weight k ∧ weight k ≤ 1) {force : WaveVector → ComplexVelocity}
    (hforce : ∀ k ∈ O, ‖force k‖ ≤ C * frequencyMagnitude k) :
    periodicSectionForcingCostAtScale O weight scale force ≤ 375 * R ^ 5 * scale ^ 4 * C ^ 2 := by
  have hlo : 0 < scale := zero_lt_one.trans_le hscale
  have hbox : O ⊆ annularCutoffModes (R * scale) := fun k hk =>
    mem_annularCutoffModes.2 ⟨fun hz => hO (hz ▸ hk), hband k hk⟩
  have hcard : (O.card : ℝ) ≤ (5 * (R * scale)) ^ 3 :=
    (by exact_mod_cast Finset.card_le_card hbox : (O.card : ℝ) ≤ (annularCutoffModes (R * scale)).card).trans
      (annularCutoffModes_card_le (one_le_mul_of_one_le_of_one_le hR hscale))
  calc
    _ ≤ ∑ _ ∈ O, scale⁻¹ * (3 * (C * (R * scale)) ^ 2) := by
      apply Finset.sum_le_sum
      intro k hk
      have hh : scale ≤ Real.sqrt (scale ^ 2 + frequencyMagnitude k ^ 2) :=
        (Real.le_sqrt hlo.le (by positivity)).2 (le_add_of_nonneg_right (sq_nonneg _))
      have hw' : weight k / Real.sqrt (scale ^ 2 + frequencyMagnitude k ^ 2) ≤ scale⁻¹ := by
        calc
          _ ≤ 1 / Real.sqrt (scale ^ 2 + frequencyMagnitude k ^ 2) :=
            div_le_div_of_nonneg_right (hw k hk).2 (Real.sqrt_nonneg _)
          _ ≤ 1 / scale := div_le_div_of_nonneg_left zero_le_one hlo hh
          _ = _ := one_div _
      have hcomp (i : Fin 3) : ‖force k i‖ ^ 2 ≤ (C * (R * scale)) ^ 2 := by
        apply pow_le_pow_left₀ (norm_nonneg _)
        exact ((pi_norm_le_iff_of_nonneg (norm_nonneg (force k))).mp le_rfl i).trans
          ((hforce k hk).trans (mul_le_mul_of_nonneg_left (hband k hk) hC))
      calc
        _ ≤ scale⁻¹ * (∑ _ : Fin 3, (C * (R * scale)) ^ 2) :=
          mul_le_mul hw' (Finset.sum_le_sum fun i _ => hcomp i)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _) (inv_nonneg.mpr hlo.le)
        _ = _ := by simp only [Fin.sum_univ_three]; ring
    _ = (O.card : ℝ) * (scale⁻¹ * (3 * (C * (R * scale)) ^ 2)) := by simp
    _ ≤ (5 * (R * scale)) ^ 3 * (scale⁻¹ * (3 * (C * (R * scale)) ^ 2)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by field_simp [hlo.ne']; ring

/-- The error after keeping only the interactions of the retained inputs. -/
noncomputable def periodicExteriorConvection (D : Finset WaveVector) (a : WaveVector → ComplexVelocity) :
    WaveVector → ComplexVelocity :=
  fullProjectedConvection a a -
    fullProjectedConvection (modeValue D (fun k => a k)) (modeValue D (fun k => a k))

/-- On a bounded normalized output band, the exterior error costs the
    product of the normalized total energy and the normalized tail energy. -/
theorem periodicSectionForcingCostAtScale_exterior_le {scale R : ℝ}
    (hscale : 1 ≤ scale) (hR : 1 ≤ R) (O D : Finset WaveVector) (hO : 0 ∉ O)
    (hband : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale) {weight : WaveVector → ℝ}
    (hw : ∀ k ∈ O, 0 ≤ weight k ∧ weight k ≤ 1) {a : WaveVector → ComplexVelocity}
    (ha : Summable (fun k => ‖a k‖)) :
    periodicSectionForcingCostAtScale O weight scale (periodicExteriorConvection D a) ≤
      (216000 * R ^ 5 * scale ^ 2) * (scale * periodicModeSquareSum a) *
        (scale * periodicModeSquareSum (periodicHighInputModes D a)) := by
  classical
  let l := modeValue D (fun k => a k)
  let A := periodicModeSquareSum a
  let E := periodicModeSquareSum (periodicHighInputModes D a)
  let C := 24 * Real.sqrt A * Real.sqrt E
  have hA : 0 ≤ A := periodicModeSquareSum_nonneg a
  have hE : 0 ≤ E := periodicModeSquareSum_nonneg _
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hl : Summable (fun k => ‖l k‖) := summable_modeValue_norm (fun k : {k // k ∈ D} => a k)
  have hlA : periodicModeSquareSum l ≤ A := (summable_modeSquare_of_summable_norm hl).tsum_le_tsum (fun k => by
    by_cases hk : k ∈ D
    · rw [show l k = a k from modeValue_of_mem _ hk]
    · rw [show l k = 0 from modeValue_of_notMem _ hk, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      exact sq_nonneg _) (summable_modeSquare_of_summable_norm ha)
  have hmode (k : WaveVector) (hk : k ∈ O) : ‖periodicExteriorConvection D a k‖ ≤ C * frequencyMagnitude k := by
    have h := norm_fullProjectedConvection_diag_sub_le_squareSums ha hl k
    change ‖periodicExteriorConvection D a k‖ ≤ 12 * frequencyMagnitude k *
      (Real.sqrt A + Real.sqrt (periodicModeSquareSum l)) * Real.sqrt E at h
    refine h.trans ?_
    calc
      _ ≤ 12 * frequencyMagnitude k * (Real.sqrt A + Real.sqrt A) * Real.sqrt E := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (add_le_add le_rfl (Real.sqrt_le_sqrt hlA))
            (mul_nonneg (by norm_num) (frequencyMagnitude_nonneg k))) (Real.sqrt_nonneg _)
      _ = _ := by dsimp only [C]; ring
  refine (periodicSectionForcingCostAtScale_le_of_mode_bound hscale hR hC O hO hband hw hmode).trans_eq ?_
  dsimp only [C]
  rw [mul_pow, mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hE]
  ring

/-- The normalized forcing density of the discarded interactions is small
    whenever the normalized exterior input energy is small. -/
theorem periodicNormalizedExteriorForcingCost_le {scale origin τ R total tail : ℝ}
    (hscale : 1 ≤ scale) (hR : 1 ≤ R) (O D : Finset WaveVector) (hO : 0 ∉ O)
    (hband : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale) {weight : WaveVector → ℝ}
    (hw : ∀ k ∈ O, 0 ≤ weight k ∧ weight k ≤ 1) {phase : ℝ → WaveVector → ℂ} (hphase : ∀ k ∈ O, ‖phase τ k‖ = 1)
    {c : ℝ → WaveVector → ComplexVelocity} (hc : Summable (fun k => ‖c (physicalTime scale origin τ) k‖))
    (hTotal : scale * periodicModeSquareSum (c (physicalTime scale origin τ)) ≤ total)
    (hTail : scale * periodicModeSquareSum (periodicHighInputModes D (c (physicalTime scale origin τ))) ≤ tail) :
    periodicNormalizedForcingCost O weight scale (periodicNormalizedForcingCoeff scale origin phase
      (fun t => periodicExteriorConvection D (c t)) τ) ≤ 216000 * R ^ 5 * total * tail := by
  let a := c (physicalTime scale origin τ)
  let A := scale * periodicModeSquareSum a
  let E := scale * periodicModeSquareSum (periodicHighInputModes D a)
  have hlo : 0 < scale := zero_lt_one.trans_le hscale
  have hA : 0 ≤ A := mul_nonneg hlo.le (periodicModeSquareSum_nonneg _)
  have hE : 0 ≤ E := mul_nonneg hlo.le (periodicModeSquareSum_nonneg _)
  rw [periodicNormalizedForcingCost_eq_atScale hlo O weight _ hphase]
  calc
    _ ≤ scale⁻¹ ^ 2 * ((216000 * R ^ 5 * scale ^ 2) * A * E) :=
      mul_le_mul_of_nonneg_left (periodicSectionForcingCostAtScale_exterior_le hscale hR O D hO hband hw hc) (sq_nonneg _)
    _ = (216000 * R ^ 5) * (A * E) := by field_simp [hlo.ne']
    _ ≤ (216000 * R ^ 5) * (total * tail) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hTotal hTail hE (hA.trans hTotal)) (by positivity)
    _ = _ := (mul_assoc _ _ _).symm

private theorem SolvesOn.continuousOn_periodicExteriorConvection {T ν r s : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hr : 0 ≤ r) (hs : s < T) (D : Finset WaveVector) (k : WaveVector) :
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    ContinuousOn (fun t => periodicExteriorConvection D (c t) k) (Icc r s) := by
  classical
  intro c
  let low (t : ℝ) := modeValue D (fun j => c t j)
  have hdec : UniformFourierDecayOn (Icc 0 s) c :=
    uniformFourierDecayOn_of_smooth_periodic_prefix hu.velocitySmooth hu.velocityPeriodic hs
  have hc (j : WaveVector) : ContinuousOn (fun t => c t j) (Icc 0 s) := hu.continuousOn_velocityFourierCoeff hs j
  have hldec : UniformFourierDecayOn (Icc 0 s) low := hdec.of_multiplier_bound zero_le_one 0 (by
    intro t _ j
    by_cases hj : j ∈ D <;> simp [low, hj, waveWeight])
  have hlc (j : WaveVector) : ContinuousOn (fun t => low t j) (Icc 0 s) := by
    by_cases hj : j ∈ D
    · simpa [low, hj] using hc j
    · simpa [low, hj] using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ComplexVelocity)) (Icc 0 s))
  exact (((smooth_lerayMode k).continuous.comp_continuousOn (continuousOn_fullConvection hdec hdec hc hc k)).sub
      ((smooth_lerayMode k).continuous.comp_continuousOn (continuousOn_fullConvection hldec hldec hlc hlc k))).mono
        (Icc_subset_Icc_left hr)

/-- The exterior input estimate on a normalized interval of a periodic
    solution. Its bound is uniform in `scale`, the output mask and the
    retained input section. -/
theorem SolvesOn.integral_periodicNormalizedExteriorForcingCost_le
    {T ν scale origin r s R total tail duration : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hscale : 1 ≤ scale) (hR : 1 ≤ R)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T)
    (hlen : normalizedTime scale origin s - normalizedTime scale origin r ≤ duration)
    (htotal₀ : 0 ≤ total) (htail₀ : 0 ≤ tail) (O D : Finset WaveVector) (hO : 0 ∉ O)
    (hband : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale) {weight : WaveVector → ℝ}
    (hw : ∀ k ∈ O, 0 ≤ weight k ∧ weight k ≤ 1) {phase : ℝ → WaveVector → ℂ}
    (hphase : ∀ τ k, k ∈ O → ‖phase τ k‖ = 1) :
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    (∀ t ∈ Icc r s, scale * periodicModeSquareSum (c t) ≤ total) →
    (∀ t ∈ Icc r s, scale * periodicModeSquareSum (periodicHighInputModes D (c t)) ≤ tail) →
    (∫ τ in normalizedTime scale origin r..normalizedTime scale origin s,
      periodicNormalizedForcingCost O weight scale (periodicNormalizedForcingCoeff scale origin phase
        (fun t => periodicExteriorConvection D (c t)) τ)) ≤ duration * (216000 * R ^ 5 * total * tail) := by
  classical
  intro c hTotal hTail
  let F (t : ℝ) := periodicExteriorConvection D (c t)
  let C := 216000 * R ^ 5 * total * tail
  let a := normalizedTime scale origin r
  let b := normalizedTime scale origin s
  have ha : a ≤ b := normalizedTime_monotone scale origin hrs
  have hscale₀ : 0 < scale := zero_lt_one.trans_le hscale
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hFc (k : WaveVector) : ContinuousOn (fun t => F t k) (Icc r s) :=
    hu.continuousOn_periodicExteriorConvection hr hs D k
  have hCost : ContinuousOn (fun t => periodicSectionForcingCostAtScale O weight scale (F t)) (Icc r s) := by
    apply continuousOn_finset_sum
    intro k _
    apply ContinuousOn.const_mul
    exact continuousOn_finset_sum _ fun i _ => (((continuous_apply i).comp_continuousOn (hFc k)).norm.pow 2)
  have hclock : Continuous (physicalTime scale origin) := (continuous_const.mul continuous_id).add continuous_const
  have hclockMap : MapsTo (physicalTime scale origin) (Icc a b) (Icc r s) := by
    intro τ hτ
    exact ⟨(physicalTime_normalizedTime hscale₀.ne' origin r).symm.trans_le (physicalTime_monotone scale origin hτ.1),
      (physicalTime_monotone scale origin hτ.2).trans_eq (physicalTime_normalizedTime hscale₀.ne' origin s)⟩
  let cost (τ : ℝ) := periodicNormalizedForcingCost O weight scale (periodicNormalizedForcingCoeff scale origin phase F τ)
  have heq (τ : ℝ) : cost τ = scale⁻¹ ^ 2 * periodicSectionForcingCostAtScale O weight scale (F (physicalTime scale origin τ)) :=
    periodicNormalizedForcingCost_eq_atScale hscale₀ O weight F (hphase τ)
  have hcont : ContinuousOn cost (Icc a b) := by
    rw [funext heq]
    exact (hCost.comp hclock.continuousOn hclockMap).const_mul _
  have hpoint (τ : ℝ) (hτ : τ ∈ Icc a b) : cost τ ≤ C := by
    have ht := hclockMap hτ
    have hreg : physicalTime scale origin τ ∈ Ico 0 T := ⟨hr.trans ht.1, ht.2.trans_lt hs⟩
    have hnorm : Summable (fun k => ‖c (physicalTime scale origin τ) k‖) := by
      simpa only [c, waveWeight, pow_zero, one_mul] using
        summable_weighted_velocityFourierCoeff (hu.smoothPeriodicSolenoidal_slice hreg) 0
    exact periodicNormalizedExteriorForcingCost_le hscale hR O D hO hband hw (hphase τ) hnorm
      (hTotal _ ht) (hTail _ ht)
  change (∫ τ in a..b, cost τ) ≤ duration * C
  calc
    _ ≤ ∫ _ in a..b, C := intervalIntegral.integral_mono_on ha (hcont.intervalIntegrable_of_Icc ha)
      intervalIntegrable_const hpoint
    _ = (b - a) * C := by rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hlen hC

/-- The same exterior estimate bounds the weighted transverse forcing
    payment in a moving orthogonal frame. -/
theorem SolvesOn.integral_periodicNormalizedProjectedExteriorForcing_le
    {T ν scale origin r s R total tail duration : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hscale : 1 ≤ scale) (hR : 1 ≤ R)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T)
    (hlen : normalizedTime scale origin s - normalizedTime scale origin r ≤ duration)
    (htotal₀ : 0 ≤ total) (htail₀ : 0 ≤ tail) (O D : Finset WaveVector) (hO : 0 ∉ O)
    (hband : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale) {weight : WaveVector → ℝ}
    (hw : ∀ k ∈ O, 0 ≤ weight k ∧ weight k ≤ 1) {phase : ℝ → WaveVector → ℂ}
    (hphase : ∀ τ k, k ∈ O → ‖phase τ k‖ = 1) {frame : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {q : ℝ → ℝ} (hq : Continuous q) :
    let a := normalizedTime scale origin r
    let b := normalizedTime scale origin s
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    let F (t : ℝ) := periodicExteriorConvection D (c t)
    (∀ t ∈ Icc r s, scale * periodicModeSquareSum (c t) ≤ total) →
    (∀ t ∈ Icc r s, scale * periodicModeSquareSum (periodicHighInputModes D (c t)) ≤ tail) →
    (∀ τ ∈ Icc a b, 0 ≤ q τ) →
    (∀ τ ∈ Icc a b, (frame τ)ᵀ * frame τ = 1) →
    (∀ j i, ContinuousOn (fun τ => frame τ j i) (Icc a b)) →
    (∀ k ∈ O, ContinuousOn (fun τ => phase τ k) (Icc a b)) →
    let ρ (τ : ℝ) := transverseBandForcingNorm Measure.count (fun k : {k // k ∈ O} => weight k)
      (fun k => scale⁻¹ * frequencyMagnitude k)
      (fun k => centeredTransverseAmplitude (frame τ) (periodicNormalizedForcingCoeff scale origin phase F τ k))
    (∫ τ in a..b, Real.exp (-(∫ t in τ..b, q t)) * ρ τ ^ 2) ≤ duration * (216000 * R ^ 5 * total * tail) := by
  intro a b c F hTotal hTail hq₀ hframe hfc hpc ρ
  have hFc (k : WaveVector) (_ : k ∈ O) : ContinuousOn (fun t => F t k) (Icc r s) :=
    hu.continuousOn_periodicExteriorConvection hr hs D k
  exact (intervalIntegral_normalizedPeriodicProjectedForcing_le_normalized (origin := origin) (phase := phase)
    (zero_lt_one.trans_le hscale) hrs O (fun k hk => (hw k hk).1) hFc hq hq₀ hframe hfc hpc).trans
    (hu.integral_periodicNormalizedExteriorForcingCost_le hscale hR hr hrs hs hlen htotal₀ htail₀
      O D hO hband hw hphase hTotal hTail)

end NavierStokes
