import PeriodicFloorResiduals
import AffineFramePayment

/-!
# Physical energy bounds for floor residuals

The output gradient and mask quadratic form in the floor estimate are
bounded by the unlocalized physical energy budget. Neither bound depends
on the retained shell cutoff or the number of components of the mask.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

local notation "Phase" => PeriodicFramePhase
local notation "PacketPoint" => PacketTorus × WaveVector
local notation "PacketTriple" => PacketPoint × PacketPoint × PacketPoint

private theorem periodicFloor_cutCoefficients_solenoidal {w : Space → Space}
    (hw : SmoothPeriodicSolenoidal w) (D : Finset WaveVector) (n : WaveVector) :
    lerayMode n (if n ∈ D then velocityFourierCoeff w n else 0) =
      if n ∈ D then velocityFourierCoeff w n else 0 := by
  by_cases hn : n ∈ D
  · simp only [if_pos hn]
    exact lerayMode_of_solenoidal (velocityFourierCoeff_solenoidal hw n)
  · simp only [if_neg hn, lerayMode_zero]

set_option maxHeartbeats 650000 in
/-- A contractive phase mask preserves a gradient bound by the original
    finite Fourier section, including after the Leray projection. -/
theorem sum_periodicLerayLocalizedModes_gradient_le_input (K : Finset ℤ) (E : Finset WaveVector)
    (hE₀ : (0 : WaveVector) ∉ E) (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (haK : ∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) (d : WaveVector → ComplexVelocity)
    (hsol : ∀ n ∈ E, lerayMode n (d n) = d n) :
    let m := periodicDyadicLerayLocalizedModes E a ha ha₁ d
    ∑ n ∈ E, ∑ i : Fin 3, (frequencyMagnitude n * ‖m n i‖) ^ 2 ≤
      16 * ∑ n ∈ E, frequencyMagnitude n ^ 2 * ∑ i : Fin 3, ‖d n i‖ ^ 2 := by
  intro m
  let f := periodicSolenoidalSectionSignal E hE₀ d
  have hf (i : Fin 3) : (f i : PeriodicSignalL2) = periodicModeSynthesis E (fun n => d n i) := by
    change periodicModeSynthesis E (fun n => lerayMode n (d n) i) = _
    unfold periodicModeSynthesis
    exact Finset.sum_congr rfl fun n hn => by simp only [hsol n hn]
  have hnorm (k : ℤ) (g : PeriodicSignalL2) : ‖periodicDyadicMaskedShellCoefficients a ha ha₁ k g‖ ≤
      ‖periodicDyadicUnmaskedShellCoefficients k g‖ :=
    norm_realL2Multiplier_apply_le _ _ _
  refine (sum_periodicLerayLocalizedModes_gradient_le_masked K E hE₀ a ha ha₁ haK d).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    (∑ i : Fin 3, ∑ k ∈ K, (periodicDyadicScale k * ‖periodicDyadicMaskedShellCoefficients a ha ha₁ k (f i)‖) ^ 2) ≤
        ∑ i : Fin 3, ∑ k ∈ K, (periodicDyadicScale k * ‖periodicDyadicUnmaskedShellCoefficients k (f i)‖) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.sum_le_sum fun k _ => pow_le_pow_left₀
        (mul_nonneg (periodicDyadicScale_pos k).le (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (hnorm k (f i)) (periodicDyadicScale_pos k).le) 2
    _ ≤ ∑ i : Fin 3, ∑ n ∈ E, (frequencyMagnitude n * ‖d n i‖) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [hf i]
      simpa only [pow_one] using sum_periodicDyadicWeightedCoefficient_norm_sq_le K E (fun n => d n i) 1
    _ = _ := by rw [Finset.sum_comm]; simp only [mul_pow, Finset.mul_sum]

private theorem SolvesOn.periodicFloor_cutSection_energy_le_initial {T ν t : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (ht : t ∈ Ico 0 T) (D E : Finset WaveVector) (hDE : D ⊆ E)
    (hE₀ : (0 : WaveVector) ∉ E) :
    let d (n : WaveVector) := if n ∈ D then velocityFourierCoeff (fun x => u (x, t)) n else 0
    let f := periodicSolenoidalSectionSignal E hE₀ d
    ∑ i : Fin 3, ‖(f i : PeriodicSignalL2)‖ ^ 2 ≤ cellEnergy 0 u₀ := by
  classical
  intro d f
  let w (x : Space) := u (x, t)
  have hw := hu.smoothPeriodicSolenoidal_slice ht
  have hf (i : Fin 3) : ‖(f i : PeriodicSignalL2)‖ ^ 2 = ∑ n ∈ D, ‖velocityFourierCoeff w n i‖ ^ 2 := by
    change ‖periodicModeSynthesis E (fun n => lerayMode n (d n) i)‖ ^ 2 = _
    rw [norm_sq_periodicModeSynthesis]
    simp only [d, periodicFloor_cutCoefficients_solenoidal hw D]
    rw [← Finset.sum_subset hDE (fun n _ hn => by simp [hn])]
    exact Finset.sum_congr rfl fun n hn => by simp only [if_pos hn, w]
  have hsum := velocityModeEnergy_hasSum hw.1.continuous hw.2.1 0
  calc
    _ = ∑ n ∈ D, velocityModeEnergy w n := by
      simp only [hf]
      exact Finset.sum_comm
    _ ≤ cellEnergy 0 w := (hsum.summable.sum_le_tsum D (fun n _ => velocityModeEnergy_nonneg w n)).trans_eq hsum.tsum_eq
    _ ≤ _ := cellEnergy_le_initial hu hν ht 0

/-- The quadratic form on a cut solenoidal section is bounded by the
    physical kinetic energy, uniformly in the contractive mask. -/
theorem SolvesOn.periodicFloor_quadratic_le_initial {T ν t : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (ht : t ∈ Ico 0 T) (D E : Finset WaveVector) (hDE : D ⊆ E)
    (hE₀ : (0 : WaveVector) ∉ E) (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1) :
    let d (n : WaveVector) := if n ∈ D then velocityFourierCoeff (fun x => u (x, t)) n else 0
    let f := periodicSolenoidalSectionSignal E hE₀ d
    let Q := periodicDyadicAmbientAntiWick a ha ha₁
    ∑ i : Fin 3, (⟪Q (f i), (f i : PeriodicSignalL2)⟫_ℂ).re ≤ cellEnergy 0 u₀ := by
  intro d f Q
  refine le_trans ?_ (hu.periodicFloor_cutSection_energy_le_initial hν ht D E hDE hE₀)
  apply Finset.sum_le_sum
  intro i _
  have hop := mul_le_mul_of_nonneg_right (norm_periodicDyadicAmbientAntiWick_le_one a ha ha₁)
    (norm_nonneg (f i : PeriodicSignalL2))
  have hQ := (Q.le_opNorm (f i : PeriodicSignalL2)).trans (by simpa only [one_mul] using hop)
  exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (by rw [sq]; exact mul_le_mul_of_nonneg_right hQ (norm_nonneg _)))

private theorem sum_sq_periodicLerayLocalizedModes_le_section (E : Finset WaveVector)
    (hE₀ : (0 : WaveVector) ∉ E) (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (d : WaveVector → ComplexVelocity) :
    let v := periodicDyadicLerayLocalizedModes E a ha ha₁ d
    ∑ n ∈ E, ∑ i : Fin 3, ‖v n i‖ ^ 2 ≤ ∑ i : Fin 3, ‖periodicSolenoidalSectionSignal E hE₀ d i‖ ^ 2 := by
  intro v
  let f := periodicSolenoidalSectionSignal E hE₀ d
  let Q := periodicDyadicAmbientAntiWick a ha ha₁
  let g (n : WaveVector) (i : Fin 3) := periodicModeFunctional n (Q (f i))
  have hv (n : WaveVector) (hn : n ∈ E) : v n = lerayMode n (g n) := by
    simp only [v, periodicDyadicLerayLocalizedModes, if_pos hn]
    rfl
  calc
    _ ≤ ∑ n ∈ E, ∑ i : Fin 3, ‖g n i‖ ^ 2 := by
      exact Finset.sum_le_sum fun n hn => (hv n hn).symm ▸ sum_sq_norm_lerayMode_le n (g n)
    _ = ∑ i : Fin 3, ∑ n ∈ E, ‖g n i‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ i : Fin 3, ‖(f i : PeriodicSignalL2)‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      have hop := mul_le_mul_of_nonneg_right (norm_periodicDyadicAmbientAntiWick_le_one a ha ha₁)
        (norm_nonneg (f i : PeriodicSignalL2))
      have hQ := (Q.le_opNorm (f i : PeriodicSignalL2)).trans (by simpa only [one_mul] using hop)
      exact (sum_norm_sq_periodicModeFunctional_le E (Q (f i))).trans
        (pow_le_pow_left₀ (norm_nonneg _) hQ 2)

/-- A contractive mask and the Leray projections preserve the input's
    Fourier square-sum bound. -/
theorem sum_sq_periodicLerayLocalizedModes_le_input (E : Finset WaveVector)
    (hE₀ : (0 : WaveVector) ∉ E) (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (d : WaveVector → ComplexVelocity) :
    let v := periodicDyadicLerayLocalizedModes E a ha ha₁ d
    ∑ n ∈ E, ∑ i : Fin 3, ‖v n i‖ ^ 2 ≤ ∑ n ∈ E, ∑ i : Fin 3, ‖d n i‖ ^ 2 := by
  intro v
  refine (sum_sq_periodicLerayLocalizedModes_le_section E hE₀ a ha ha₁ d).trans ?_
  have hf (i : Fin 3) : ‖periodicSolenoidalSectionSignal E hE₀ d i‖ ^ 2 = ∑ n ∈ E, ‖lerayMode n (d n) i‖ ^ 2 :=
    norm_sq_periodicModeSynthesis E (fun n => lerayMode n (d n) i)
  simp only [hf]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun n _ => sum_sq_norm_lerayMode_le n (d n)

/-- The localized Fourier modes of a cut section have a physical energy
    bound for every contractive mask. -/
theorem SolvesOn.periodicFloor_localized_energy_le_initial {T ν t : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (ht : t ∈ Ico 0 T) (D E : Finset WaveVector) (hDE : D ⊆ E)
    (hE₀ : (0 : WaveVector) ∉ E) (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1) :
    let d (n : WaveVector) := if n ∈ D then velocityFourierCoeff (fun x => u (x, t)) n else 0
    let v := periodicDyadicLerayLocalizedModes E a ha ha₁ d
    ∑ n ∈ E, ∑ i : Fin 3, ‖v n i‖ ^ 2 ≤ cellEnergy 0 u₀ := by
  intro d v
  exact (sum_sq_periodicLerayLocalizedModes_le_section E hE₀ a ha ha₁ d).trans
    (hu.periodicFloor_cutSection_energy_le_initial hν ht D E hDE hE₀)

/-- The localized gradient on a cut section spends at most sixteen times
    the physical gradient energy on the same slice. -/
theorem SolvesOn.periodicFloor_gradient_le_physical {T ν t : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (ht : t ∈ Ico 0 T) (D : Finset WaveVector) (K : Finset ℤ) (E : Finset WaveVector)
    (hE₀ : (0 : WaveVector) ∉ E) (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (haK : ∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) (x₀ : Space) :
    let d (n : WaveVector) := if n ∈ D then velocityFourierCoeff (fun x => u (x, t)) n else 0
    let m := periodicDyadicLerayLocalizedModes E a ha ha₁ d
    ∑ n ∈ E, ∑ i : Fin 3, (frequencyMagnitude n * ‖m n i‖) ^ 2 ≤
      16 * cellIntegral x₀ (gradientSquared (fun x => u (x, t))) := by
  intro d m
  let w (x : Space) := u (x, t)
  have hw := hu.smoothPeriodicSolenoidal_slice ht
  have hsum := frequency_sq_mul_velocityModeEnergy_hasSum hw.1 hw.2.1 x₀
  refine (sum_periodicLerayLocalizedModes_gradient_le_input K E hE₀ a ha ha₁ haK d
    (fun n _ => periodicFloor_cutCoefficients_solenoidal hw D n)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    (∑ n ∈ E, frequencyMagnitude n ^ 2 * ∑ i : Fin 3, ‖d n i‖ ^ 2) ≤
        ∑ n ∈ E, frequencyMagnitude n ^ 2 * velocityModeEnergy w n := by
      apply Finset.sum_le_sum
      intro n _
      by_cases hn : n ∈ D
      · simp only [d, if_pos hn, velocityModeEnergy, w, le_rfl]
      · simpa only [d, if_neg hn, Pi.zero_apply, norm_zero, zero_pow (by decide : 2 ≠ 0),
          Finset.sum_const_zero, mul_zero] using mul_nonneg (sq_nonneg (frequencyMagnitude n)) (velocityModeEnergy_nonneg w n)
    _ ≤ _ := (hsum.summable.sum_le_tsum E (fun n _ => mul_nonneg (sq_nonneg _) (velocityModeEnergy_nonneg w n))).trans_eq hsum.tsum_eq

set_option maxHeartbeats 850000 in
/-- Bound the two time integrals appearing in the floor work by the
    localized block's length, physical dissipation, and initial energy. -/
theorem SolvesOn.periodicFloor_integral_output_bounds {T ν r q : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hr : 0 ≤ r) (hrq : r ≤ q) (hq : q < T)
    (D E : Finset WaveVector) (hDE : D ⊆ E) (hE₀ : (0 : WaveVector) ∉ E)
    (K : Finset ℤ) (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (haK : ∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) :
    let d (t : ℝ) (n : WaveVector) := if n ∈ D then velocityFourierCoeff (fun x => u (x, t)) n else 0
    let f (t : ℝ) := periodicSolenoidalSectionSignal E hE₀ (d t)
    let m (t : ℝ) := periodicDyadicLerayLocalizedModes E a ha ha₁ (d t)
    let Q := periodicDyadicAmbientAntiWick a ha ha₁
    let V (t : ℝ) := Real.sqrt (∑ i : Fin 3, (⟪Q (f t i), (f t i : PeriodicSignalL2)⟫_ℂ).re)
    let G (t : ℝ) := Real.sqrt (∑ n ∈ E, ∑ i : Fin 3, (frequencyMagnitude n * ‖m t n i‖) ^ 2)
    (∫ t in r..q, G t) ≤ Real.sqrt ((q - r) * (16 * (dissipationMeasure T ν 0 u (Ioc r q)).toReal / ν)) ∧
      (∫ t in r..q, V t) ≤ (q - r) * Real.sqrt (cellEnergy 0 u₀) := by
  intro d f m Q V G
  let X (t : ℝ) := ∑ n ∈ E, ∑ i : Fin 3, (frequencyMagnitude n * ‖m t n i‖) ^ 2
  let diss := dissipationDensity T ν 0 u
  have hregular (t : ℝ) (ht : t ∈ Icc r q) : t ∈ Ico 0 T := ⟨hr.trans ht.1, ht.2.trans_lt hq⟩
  have hd (n : WaveVector) : ContinuousOn (fun t => d t n) (Icc r q) := by
    by_cases hn : n ∈ D
    · simpa only [d, if_pos hn] using (hu.continuousOn_velocityFourierCoeff hq n).mono (Icc_subset_Icc_left hr)
    · simpa only [d, if_neg hn] using (continuousOn_const (c := (0 : ComplexVelocity)) (s := Icc r q))
  have hX : ContinuousOn X (Icc r q) := by
    refine continuousOn_finset_sum E fun n _ => continuousOn_finset_sum Finset.univ fun i _ => ?_
    have hm := continuousOn_periodicLerayLocalizedModes E a ha ha₁ d hd n
    exact ((continuousOn_const.mul (((continuous_apply i).comp_continuousOn hm).norm)).pow 2)
  have hX₀ (t : ℝ) : 0 ≤ X t := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hG : ContinuousOn G (Icc r q) := Real.continuous_sqrt.comp_continuousOn hX
  have hV : ContinuousOn V (Icc r q) := by
    apply Real.continuous_sqrt.comp_continuousOn
    refine continuousOn_finset_sum Finset.univ fun i _ => ?_
    have hf : ContinuousOn (fun t => (f t i : PeriodicSignalL2)) (Icc r q) :=
      continuous_subtype_val.comp_continuousOn (continuousOn_periodicSolenoidalSectionSignal E hE₀ d hd i)
    exact Complex.continuous_re.comp_continuousOn ((Q.continuous.comp_continuousOn hf).inner hf)
  have hdiss : IntervalIntegrable diss volume r q := (intervalIntegrable_iff_integrableOn_Ioc_of_le hrq).mpr
    ((dissipationDensity_integrableOn hu.velocitySmooth hq 0).mono_set fun _ ht => ⟨hr.trans ht.1.le, ht.2⟩)
  have hmeasure : (dissipationMeasure T ν 0 u (Ioc r q)).toReal = ∫ t in r..q, diss t :=
    dissipationMeasure_Ioc hu.velocitySmooth hν.le hr hrq hq 0
  have hweighted : ν * (∫ t in r..q, X t) ≤ 16 * (dissipationMeasure T ν 0 u (Ioc r q)).toReal := by
    rw [hmeasure, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hrq ((hX.intervalIntegrable_of_Icc hrq).const_mul ν) (hdiss.const_mul 16)
    intro t ht
    change ν * X t ≤ 16 * dissipationDensity T ν 0 u t
    rw [dissipationDensity_slice (hu.velocitySmooth.differentiableOn (by simp)) (hregular t ht), mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hu.periodicFloor_gradient_le_physical (hregular t ht) D K E hE₀ a ha ha₁ haK 0) hν.le
  constructor
  · rcases hrq.eq_or_lt with rfl | hlt
    · simp only [intervalIntegral.integral_same, sub_self, zero_mul, Real.sqrt_zero, le_rfl]
    have hCS := sq_integral_le_interval_length_mul_integral_sq hlt hG (fun _ _ => Real.sqrt_nonneg _)
    have hGsq : (∫ t in r..q, G t ^ 2) = ∫ t in r..q, X t := by
      apply intervalIntegral.integral_congr
      intro t _
      exact Real.sq_sqrt (hX₀ t)
    rw [hGsq] at hCS
    exact Real.le_sqrt_of_sq_le (hCS.trans (mul_le_mul_of_nonneg_left
      ((le_div_iff₀ hν).mpr (by rw [mul_comm]; exact hweighted)) (sub_nonneg.mpr hrq)))
  · calc
      _ ≤ ∫ _t in r..q, Real.sqrt (cellEnergy 0 u₀) :=
        intervalIntegral.integral_mono_on hrq (hV.intervalIntegrable_of_Icc hrq) intervalIntegrable_const
          (fun t ht => Real.sqrt_le_sqrt (hu.periodicFloor_quadratic_le_initial hν.le (hregular t ht) D E hDE hE₀ a ha ha₁))
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]

set_option maxHeartbeats 1400000 in
/-- Replacing the floor pairing by its finite remainder and localized
    transport costs the measured deficit and off-collar tail times an
    explicit norm of the physical time interval. -/
theorem SolvesOn.exists_integral_recurrentFloor_highResidual_core_bound {T ν : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (order : ℕ) :
    ∃ C₁ ≥ (0 : ℝ), ∃ C₀ ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ {r q : ℝ}, 0 ≤ r → r ≤ q → q < T →
      ∀ (K cover : Finset ℤ), K ⊆ cover → ∀ (M : ℝ), 0 ≤ M → (∀ k ∈ K, M ≤ periodicDyadicScale k) →
      ∀ (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E),
      (∀ k ∈ cover, periodicDyadicBandModes k ⊆ E) →
      (∀ n ∈ retainedRegistryInputModes N E, M < frequencyMagnitude n →
        ∀ k, n ∈ periodicDyadicBandModes k → k ∈ cover) →
      ∀ (core : Set Phase), MeasurableSet core → ∀ {L δ : ℝ}, 0 < L → 0 ≤ δ →
      ∀ (a : Phase → ℝ) (ha : Measurable a), (∀ z, 0 ≤ a z) → ∀ ha₁ : ∀ z, |a z| ≤ 1,
      (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
      (∀ z ∈ core, ∀ w : Phase, z.1 ≤ w.1 + 1 → w.1 ≤ z.1 + 1 →
        periodicDyadicPhaseDistance z w < L → w.1 ∈ cover → 1 - a w ≤ δ) →
      ∀ (w : ℕ → ℕ → ℕ → PacketTriple → ℂ), (∀ k l m, Measurable (w k l m)) → (∀ k l m z, ‖w k l m z‖ ≤ 1) →
      let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
      let D := retainedRegistryInputModes N E
      let d (t : ℝ) (n : WaveVector) := if n ∈ D then c t n else 0
      let lo (t : ℝ) (n : WaveVector) := if frequencyMagnitude n ≤ M then d t n else 0
      let g (t : ℝ) := periodicSolenoidalSectionSignal E hE₀ (lo t)
      let v (t : ℝ) := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ (d t)
      let source (t : ℝ) := normalizedFourierSourceAt hu zero_lt_one 0 t
      let error (t : ℝ) :=
        ⟪periodicFloorMixedRegistrySourceTest M S N E hE₀ a ha ha₁ false w (c t), source t⟫_ℂ -
          periodicDyadicConvectionAnalysisSum S ![g t, v t, v t] w -
          ⟪periodicFloorRemainderSourceTest M S N E hE₀ a ha ha₁ core w (c t), source t⟫_ℂ
      let budget := Real.sqrt ((q - r) * (16 * (dissipationMeasure T ν 0 u (Ioc r q)).toReal / ν))
      (∫ t in r..q, ‖error t‖) ≤ C₁ * (C₀ * δ + C / L ^ order) * cellEnergy 0 u₀ *
        ((M * Real.sqrt M) * budget + (M ^ 2 * Real.sqrt M) * ((q - r) * Real.sqrt (cellEnergy 0 u₀))) := by
  obtain ⟨C₁, hC₁, C₀, hC₀, C, hC, hpoint⟩ := hu.exists_recurrentFloor_highResidual_core_bound hν.le order
  refine ⟨C₁, hC₁, C₀, hC₀, C, hC, ?_⟩
  intro r q hr hrq hq K cover hK M hM hKM S N E hE₀ hE hcover core hcore L δ hL hδ a ha ha₀ ha₁ haK hnear
    w hw hw₁ c D d lo g v source error budget
  let hi (t : ℝ) (n : WaveVector) := if frequencyMagnitude n ≤ M then 0 else d t n
  let z (t : ℝ) := periodicSolenoidalSectionSignal E hE₀ (hi t) - v t
  let U₁ (_ l _ : ℕ) : Set PacketTriple := {x | ((l : ℤ), x.2.1) ∈ core}
  let U₀ (k _ _ : ℕ) : Set PacketTriple := {x | ((k : ℤ), x.1) ∈ core}
  let core₁ (t : ℝ) := periodicDyadicConvectionAnalysisSum S ![g t, z t, v t]
    (fun k l m => (U₁ k l m).indicator (w k l m))
  let core₀ (t : ℝ) := periodicDyadicConvectionAnalysisSum S ![z t, g t, v t]
    (fun k l m => (U₀ k l m).indicator (w k l m))
  let work (t : ℝ) := core₁ t + core₀ t
  let m (t : ℝ) := periodicDyadicLerayLocalizedModes E a ha ha₁ (d t)
  let Q := periodicDyadicAmbientAntiWick a ha ha₁
  let f (t : ℝ) := periodicSolenoidalSectionSignal E hE₀ (d t)
  let V (t : ℝ) := Real.sqrt (∑ i : Fin 3, (⟪Q (f t i), (f t i : PeriodicSignalL2)⟫_ℂ).re)
  let G (t : ℝ) := Real.sqrt (∑ n ∈ E, ∑ i : Fin 3, (frequencyMagnitude n * ‖m t n i‖) ^ 2)
  let B := C₁ * (C₀ * δ + C / L ^ order) * cellEnergy 0 u₀
  let P := M * Real.sqrt M
  let R := M ^ 2 * Real.sqrt M
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg hC₁ (add_nonneg (mul_nonneg hC₀ hδ)
    (div_nonneg hC (pow_nonneg hL.le _)))) (cellEnergy_nonneg 0 u₀)
  have hd (n : WaveVector) : ContinuousOn (fun t => d t n) (Icc r q) := by
    by_cases hn : n ∈ D
    · simpa only [d, c, if_pos hn] using (hu.continuousOn_velocityFourierCoeff hq n).mono (Icc_subset_Icc_left hr)
    · simpa only [d, if_neg hn] using (continuousOn_const (c := (0 : ComplexVelocity)) (s := Icc r q))
  have hlo (n : WaveVector) : ContinuousOn (fun t => lo t n) (Icc r q) := by
    by_cases hn : frequencyMagnitude n ≤ M
    · simpa only [lo, if_pos hn] using hd n
    · simp only [lo, if_neg hn]; exact continuousOn_const
  have hhi (n : WaveVector) : ContinuousOn (fun t => hi t n) (Icc r q) := by
    by_cases hn : frequencyMagnitude n ≤ M
    · simp only [hi, if_pos hn]; exact continuousOn_const
    · simpa only [hi, if_neg hn] using hd n
  have hg := continuousOn_periodicSolenoidalSectionSignal E hE₀ lo hlo
  have hv := continuousOn_periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d hd
  have hz (i : Fin 3) : ContinuousOn (fun t => z t i) (Icc r q) :=
    (continuousOn_periodicSolenoidalSectionSignal E hE₀ hi hhi i).sub (hv i)
  have htest (Y : ℝ → Fin 3 → Fin 3 → PeriodicMeanZeroL2)
      (hY : ∀ i j, ContinuousOn (fun t => Y t i j) (Icc r q))
      (U : ℕ → ℕ → ℕ → Set PacketTriple) (hU : ∀ k l m, MeasurableSet (U k l m)) :
      ContinuousOn (fun t => periodicDyadicConvectionAnalysisSum S (Y t)
        (fun k l m => (U k l m).indicator (w k l m))) (Icc r q) := by
    refine continuousOn_periodicDyadicConvectionAnalysisSum S Y hY _
      (fun k l m => (hw k l m).indicator (hU k l m)) ?_
    intro k l m x
    classical
    by_cases hx : x ∈ U k l m
    · simpa only [indicator_of_mem hx] using hw₁ k l m x
    · simp only [indicator_of_notMem hx, norm_zero, zero_le_one]
  have hwork : ContinuousOn work (Icc r q) :=
    (htest (fun t => ![g t, z t, v t]) (fun i j => by fin_cases i <;> first | exact hg j | exact hz j | exact hv j)
      U₁ (fun _ _ _ => hcore.preimage (measurable_const.prodMk (measurable_fst.comp measurable_snd)))).add
    (htest (fun t => ![z t, g t, v t]) (fun i j => by fin_cases i <;> first | exact hz j | exact hg j | exact hv j)
      U₀ (fun _ _ _ => hcore.preimage (measurable_const.prodMk measurable_fst)))
  have hG : ContinuousOn G (Icc r q) := by
    apply Real.continuous_sqrt.comp_continuousOn
    refine continuousOn_finset_sum E fun n _ => continuousOn_finset_sum Finset.univ fun i _ => ?_
    have hm := continuousOn_periodicLerayLocalizedModes E a ha ha₁ d hd n
    exact ((continuousOn_const.mul (((continuous_apply i).comp_continuousOn hm).norm)).pow 2)
  have hV : ContinuousOn V (Icc r q) := by
    apply Real.continuous_sqrt.comp_continuousOn
    refine continuousOn_finset_sum Finset.univ fun i _ => ?_
    have hf : ContinuousOn (fun t => (f t i : PeriodicSignalL2)) (Icc r q) :=
      continuous_subtype_val.comp_continuousOn (continuousOn_periodicSolenoidalSectionSignal E hE₀ d hd i)
    exact Complex.continuous_re.comp_continuousOn ((Q.continuous.comp_continuousOn hf).inner hf)
  obtain ⟨hGrad, hMass⟩ := hu.periodicFloor_integral_output_bounds hν hr hrq hq D E
    (Finset.filter_subset _ _) hE₀ K a ha ha₁ haK
  have hGi : IntervalIntegrable (fun t => P * G t) volume r q := (hG.intervalIntegrable_of_Icc hrq).const_mul P
  have hVi : IntervalIntegrable (fun t => R * V t) volume r q := (hV.intervalIntegrable_of_Icc hrq).const_mul R
  have hError : (∫ t in r..q, ‖error t‖) = ∫ t in r..q, ‖work t‖ := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hrq] at ht
    have hsplit := hu.floorMixedRegistrySourceTest_pairing_eq_core_add_remainder ⟨hr.trans ht.1, ht.2.trans_lt hq⟩
      K M hKM S N E hE₀ a ha ha₁ haK core hcore w hw hw₁
    let transport := periodicDyadicConvectionAnalysisSum S ![g t, v t, v t] w
    let remainder := ⟪periodicFloorRemainderSourceTest M S N E hE₀ a ha ha₁ core w (c t), source t⟫_ℂ
    change ⟪periodicFloorMixedRegistrySourceTest M S N E hE₀ a ha ha₁ false w (c t), source t⟫_ℂ =
      transport + core₁ t + core₀ t + remainder at hsplit
    change ‖⟪periodicFloorMixedRegistrySourceTest M S N E hE₀ a ha ha₁ false w (c t), source t⟫_ℂ -
      transport - remainder‖ = ‖work t‖
    rw [hsplit]
    congr 1
    dsimp only [work]
    abel
  rw [hError]
  change (∫ t in r..q, ‖work t‖) ≤ B * (P * budget + R * ((q - r) * Real.sqrt (cellEnergy 0 u₀)))
  calc
    _ ≤ ∫ t in r..q, B * (P * G t + R * V t) := by
      apply intervalIntegral.integral_mono_on hrq (hwork.norm.intervalIntegrable_of_Icc hrq) ((hGi.add hVi).const_mul B)
      intro t ht
      exact hpoint t ⟨hr.trans ht.1, ht.2.trans_lt hq⟩ K cover hK M hM hKM S N E hE₀ hE hcover
        core hcore hL hδ a ha ha₀ ha₁ haK hnear w hw₁
    _ = B * (P * (∫ t in r..q, G t) + R * (∫ t in r..q, V t)) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hGi hVi]
      simp only [intervalIntegral.integral_const_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hGrad (mul_nonneg hM (Real.sqrt_nonneg _)))
        (mul_le_mul_of_nonneg_left hMass (mul_nonneg (sq_nonneg M) (Real.sqrt_nonneg _)))) hB

set_option maxHeartbeats 850000 in
/-- The real work of the low advecting input vanishes on the complete shell
    sum. The selector is identically one, and the common shell list depends
    only on the Fourier section. -/
theorem SolvesOn.exists_periodicFloor_full_shell_transport_cancel {T ν : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (hER : ∀ n, -n ∈ E ↔ n ∈ E) :
    ∃ S : Finset ℕ, ∀ t ∈ Ico 0 T, ∀ (N : ℕ) (M : ℝ)
      (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
      (∀ k x n, a (k, (x, -n)) = a (k, (x, n))) →
      let c := velocityFourierCoeff (fun x => u (x, t))
      let D := retainedRegistryInputModes N E
      let d (n : WaveVector) := if n ∈ D then c n else 0
      let lo (n : WaveVector) := if frequencyMagnitude n ≤ M then d n else 0
      let g := periodicSolenoidalSectionSignal E hE₀ lo
      let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
      (periodicDyadicConvectionAnalysisSum S ![g, v, v] (fun _ _ _ _ => 1)).re = 0 := by
  obtain ⟨S, hS⟩ := exists_periodicConvectionAnalysisSum_eq_work E hE₀
  refine ⟨S, ?_⟩
  intro t ht N M a ha ha₁ haR c D d lo g v
  let m := periodicDyadicLerayLocalizedModes E a ha ha₁ d
  have hw := hu.smoothPeriodicSolenoidal_slice ht
  have hcut (n : WaveVector) : -n ∈ D ↔ n ∈ D := by
    simp only [D, retainedRegistryInputModes, Finset.mem_filter, hER, frequencyMagnitude_neg]
  have hdR (n : WaveVector) : d (-n) = conjugateVelocity (d n) := by
    by_cases hn : n ∈ D
    · simpa only [d, if_pos hn, if_pos ((hcut n).mpr hn)] using velocityFourierCoeff_hermitian hw n
    · simp only [d, if_neg hn, if_neg (fun h => hn ((hcut n).mp h)), conjugateVelocity_zero]
  have hloR (n : WaveVector) : lo (-n) = conjugateVelocity (lo n) := by
    by_cases hn : frequencyMagnitude n ≤ M
    · simpa only [lo, frequencyMagnitude_neg, if_pos hn] using hdR n
    · simp only [lo, frequencyMagnitude_neg, if_neg hn, conjugateVelocity_zero]
  have hlo₀ (n : WaveVector) (hn : n ∉ E) : lo n = 0 := by
    have hnD : n ∉ D := fun h => hn (Finset.filter_subset _ _ h)
    simp only [lo, d, if_neg hnD, ite_self]
  have hloSol (n : WaveVector) : waveDot n (lo n) = 0 := by
    by_cases hn : n ∈ D ∧ frequencyMagnitude n ≤ M
    · simpa only [lo, d, if_pos hn.1, if_pos hn.2] using velocityFourierCoeff_solenoidal hw n
    · by_cases hM : frequencyMagnitude n ≤ M
      · have hnD : n ∉ D := fun h => hn ⟨h, hM⟩
        simp [lo, d, hM, hnD, waveDot]
      · simp [lo, hM, waveDot]
  have hm₀ (n : WaveVector) (hn : n ∉ E) : m n = 0 := if_neg hn
  have hmSol (n : WaveVector) : waveDot n (m n) = 0 := by
    change waveDot n (periodicDyadicLerayLocalizedModes E a ha ha₁ d n) = 0
    unfold periodicDyadicLerayLocalizedModes
    split_ifs <;> simp
  have hmR := periodicDyadicLerayLocalizedModes_reflect E hER hE₀ a ha ha₁ haR d hdR
  have hv (j : Fin 3) : periodicSolenoidalSectionSignal E hE₀ m j = v j := by
    apply Subtype.ext
    change periodicModeSynthesis E (fun n => lerayMode n (m n) j) = periodicModeSynthesis E (fun n => m n j)
    simp only [lerayMode_of_solenoidal (hmSol _)]
  have hsignals : (fun i => periodicSolenoidalSectionSignal E hE₀ (![lo, m, m] i)) = ![g, v, v] := by
    funext i j
    fin_cases i
    · rfl
    · exact hv j
    · exact hv j
  have hwork := hS ![lo, m, m] (fun i => by fin_cases i <;> first | exact hlo₀ | exact hm₀)
    (fun i => by fin_cases i <;> first | exact hloSol | exact hmSol)
  rw [hsignals] at hwork
  change periodicConvectionWork E lo m m = _ at hwork
  rw [← hwork]
  simpa only [periodicConvectionWork, Complex.re_sum] using
    re_inner_periodicModeSynthesis_projectedTransport_eq_zero E lo m hlo₀ hm₀ hloR hmR hloSol hmSol

end NavierStokes
