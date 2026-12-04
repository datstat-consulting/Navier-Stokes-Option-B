import PeriodicRecordedAffineAnnularSolenoidalProjection
import EuclideanPressureHeatKernel
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

private theorem exists_periodic_derivative_kernels :
    ∃ K : Fin 3 → 𝓢(V, ℂ), ∀ i (ξ : V), ‖ξ‖ ≤ 4 →
      (𝓕 (K i) : 𝓢(V, ℂ)) ξ = frequencyUnit * (ξ.ofLp i : ℂ) := by
  let h : ContDiffBump (0 : V) := ⟨4, 5, by norm_num, by norm_num⟩
  let symbol (i : Fin 3) (ξ : V) := (h ξ : ℂ) * (frequencyUnit * (ξ.ofLp i : ℂ))
  have hcut : ContDiff ℝ ∞ (fun ξ : V => (h ξ : ℂ)) := Complex.ofRealCLM.contDiff.comp h.contDiff
  have hsmooth (i : Fin 3) : ContDiff ℝ ∞ (symbol i) :=
    hcut.mul (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (EuclideanSpace.proj i : V →L[ℝ] ℝ).contDiff))
  have hcompact (i : Fin 3) : HasCompactSupport (symbol i) :=
    (h.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
  let P (i : Fin 3) : 𝓢(V, ℂ) := (hcompact i).toSchwartzMap (hsmooth i)
  refine ⟨fun i => 𝓕⁻ (P i), ?_⟩
  intro i ξ hξ
  rw [FourierInvPair.fourier_fourierInv_eq]
  change (h ξ : ℂ) * (frequencyUnit * (ξ.ofLp i : ℂ)) = _
  rw [h.one_of_mem_closedBall (by simpa only [Metric.mem_closedBall, dist_zero_right] using hξ),
    Complex.ofReal_one, one_mul]

private theorem modeCharacter_sub_position (k : WaveVector) (x z : Space) :
    modeCharacter k (x - z) = modeCharacter k x * modeCharacter (-k) z := by
  have hneg : modePhase (-k) z = -modePhase k z := by
    simp only [modePhase_apply, Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib]
  simp only [modeCharacter, sub_eq_add_neg, map_add, map_neg, hneg, Complex.exp_add]

private theorem modeCharacter_integral_scaled (K : 𝓢(V, ℂ)) (k : WaveVector) (a : ℝ) :
    (∫ y : V, K y * modeCharacter (-k) (chart (a⁻¹ • y))) =
      (𝓕 K : 𝓢(V, ℂ)) (a⁻¹ • euclideanWaveVector k) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    change K y * modeCharacter (-k) (chart (a⁻¹ • y)) =
      (↑(𝐞 (-⟪y, a⁻¹ • euclideanWaveVector k⟫_ℝ)) : ℂ) * K y
    have h := modeCharacter_neg_euclideanWaveVector k (a⁻¹ • y)
    change modeCharacter (-k) (chart (a⁻¹ • y)) =
      (↑(𝐞 (-⟪a⁻¹ • y, euclideanWaveVector k⟫_ℝ)) : ℂ) at h
    rw [h, real_inner_smul_left, real_inner_smul_right, mul_comm]

private theorem complexSpatialDerivative_eq_scaled_kernel
    (i : Fin 3) (K : 𝓢(V, ℂ))
    (hK : ∀ ξ : V, ‖ξ‖ ≤ 4 → (𝓕 K : 𝓢(V, ℂ)) ξ = frequencyUnit * (ξ.ofLp i : ℂ))
    {a : ℝ} (ha : 0 < a) (S : Finset WaveVector)
    (hS : ∀ k ∈ S, frequencyMagnitude k ≤ 4 * a) (c : WaveVector → ℂ) (x : Space) :
    complexSpatialDerivative i (scalarPolynomial S c) x = (a : ℂ) *
      ∫ y : V, K y * scalarPolynomial S c (x - chart (a⁻¹ • y)) := by
  have hfreq (k : WaveVector) (hk : k ∈ S) : ‖a⁻¹ • euclideanWaveVector k‖ ≤ 4 := by
    have hnorm : ‖euclideanWaveVector k‖ ≤ frequencyMagnitude k := by
      rw [frequencyMagnitude, ← norm_euclideanWaveVector_sq, Real.sqrt_sq (norm_nonneg _)]
      exact le_mul_of_one_le_left (norm_nonneg _) (by linarith only [Real.pi_gt_three])
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
    calc
      _ ≤ a⁻¹ * (4 * a) := mul_le_mul_of_nonneg_left (hnorm.trans (hS k hk)) (inv_nonneg.mpr ha.le)
      _ = _ := by field_simp [ha.ne']
  have hsample (k : WaveVector) (hk : k ∈ S) :
      (a : ℂ) * (𝓕 K : 𝓢(V, ℂ)) (a⁻¹ • euclideanWaveVector k) = frequencyUnit * (k i : ℂ) := by
    rw [hK _ (hfreq k hk)]
    change (a : ℂ) * (frequencyUnit * ((a⁻¹ * (k i : ℝ) : ℝ) : ℂ)) = _
    have hc : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_intCast]
    field_simp [hc]
  let g (k : WaveVector) (y : V) := K y * modeCharacter (-k) (chart (a⁻¹ • y))
  have hg (k : WaveVector) : Integrable (g k) := by
    have hC : Continuous (g k) := K.continuous.mul ((smooth_modeCharacter _).continuous.comp
      (chart.continuous.comp (continuous_const.smul continuous_id)))
    apply (K.integrable (μ := (volume : Measure V))).norm.mono' hC.aestronglyMeasurable
    exact Eventually.of_forall fun y => by
      change ‖K y * modeCharacter (-k) (chart (a⁻¹ • y))‖ ≤ ‖K y‖
      rw [norm_mul, norm_modeCharacter, mul_one]
  have hpoint (y : V) :
      K y * scalarPolynomial S c (x - chart (a⁻¹ • y)) =
        ∑ k ∈ S, (c k * modeCharacter k x) * g k y := by
    rw [scalarPolynomial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [modeCharacter_sub_position]; dsimp only [g]; ring
  simp_rw [hpoint]
  rw [integral_finset_sum S (fun k _ => (hg k).const_mul _), Finset.mul_sum,
    scalarPolynomial_partial, scalarPolynomial]
  apply Finset.sum_congr rfl
  intro k hk
  have hIntegral : (∫ y : V, (c k * modeCharacter k x) * g k y) =
      (c k * modeCharacter k x) * ∫ y : V, g k y := integral_const_mul _ _
  have hkernel : (∫ y : V, g k y) = (𝓕 K : 𝓢(V, ℂ)) (a⁻¹ • euclideanWaveVector k) :=
    modeCharacter_integral_scaled K k a
  calc
    _ = (a : ℂ) * ((c k * modeCharacter k x) * ∫ y : V, g k y) := by
      rw [hkernel, ← hsample k hk]
      ring
    _ = _ := congrArg ((a : ℂ) * ·) hIntegral.symm

private theorem ofReal_periodicTerminalAnnularVelocity_apply {w : Space → Space}
    (hw : SmoothPeriodicSolenoidal w) (S : Finset WaveVector)
    (hSym : ∀ k, -k ∈ S ↔ k ∈ S) (x : Space) (i : Fin 3) :
    (periodicTerminalAnnularVelocity S w x i : ℂ) = scalarPolynomial S (fun k => velocityFourierCoeff w k i) x := by
  let v := periodicTerminalAnnularVelocity S w
  have h := congrFun (velocityFourierSeries_initial (smoothPeriodicSolenoidal_periodicTerminalAnnularVelocity hw S) x) i
  change (∑' k, velocityFourierCoeff v k i * modeCharacter k x) = (v x i : ℂ) at h
  rw [tsum_eq_sum (s := S) (fun k hk => by
    rw [show velocityFourierCoeff v k = _ from velocityFourierCoeff_periodicTerminalAnnularVelocity hw S hSym k,
      if_neg hk, Pi.zero_apply, zero_mul])] at h
  rw [← h, scalarPolynomial]
  exact Finset.sum_congr rfl fun k hk => by
    rw [show velocityFourierCoeff v k = _ from velocityFourierCoeff_periodicTerminalAnnularVelocity hw S hSym k, if_pos hk]

private theorem opNorm_space_le_sum_directions (L : Space →L[ℝ] Space) :
    ‖L‖ ≤ ∑ i : Fin 3, ‖L (basis i)‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  intro v
  have hb : (∑ i : Fin 3, v i • basis i) = v := by
    ext j
    simp [basis, Finset.sum_apply, Pi.single_apply]
  have hL : L v = ∑ i : Fin 3, v i • L (basis i) := by
    calc
      _ = L (∑ i : Fin 3, v i • basis i) := congrArg L hb.symm
      _ = _ := by simp only [map_sum, map_smul]
  rw [hL, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
    rw [norm_smul, mul_comm ‖v i‖]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) (norm_nonneg _))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3300000 in
/-- Physical Bernstein in the supremum norm for the actual symmetric
    annular velocity. A fixed Euclidean kernel differentiates each finite
    torus section at the retained scale. -/
theorem exists_periodicTerminalAnnularVelocity_supDerivative_bound :
    ∃ D > (0 : ℝ), ∀ {w : Space → Space}, SmoothPeriodicSolenoidal w →
      ∀ S : Finset WaveVector, (∀ k, -k ∈ S ↔ k ∈ S) →
      ∀ {a M : ℝ}, 0 < a → 0 ≤ M → (∀ k ∈ S, frequencyMagnitude k ≤ 4 * a) →
      let v := periodicTerminalAnnularVelocity S w
      (∀ x, ‖v x‖ ≤ M) → ∀ x, ‖fderiv ℝ v x‖ ≤ D * a * M := by
  obtain ⟨K, hK⟩ := exists_periodic_derivative_kernels
  let b (i : Fin 3) := ∫ y : V, ‖K i y‖
  let D := 1 + ∑ i : Fin 3, b i
  have hb (i : Fin 3) : 0 ≤ b i := integral_nonneg fun _ => norm_nonneg _
  refine ⟨D, (zero_lt_one : (0 : ℝ) < 1).trans_le (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hb i)), ?_⟩
  intro w hw S hSym a M ha hM hS v hsup x
  have hdir (i : Fin 3) : ‖fderiv ℝ v x (basis i)‖ ≤ b i * a * M := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    let c (k : WaveVector) := velocityFourierCoeff w k j
    have hread (z : Space) : scalarPolynomial S c z = (v z j : ℂ) :=
      (ofReal_periodicTerminalAnnularVelocity_apply hw S hSym z j).symm
    have hf : (fun z => v z j) = fun z => (scalarPolynomial S c z).re := rfl
    have hd := Complex.reCLM.hasFDerivAt.comp x
      (((smooth_scalarPolynomial S c).differentiable (by simp) x).hasFDerivAt)
    have hj : fderiv ℝ v x (basis i) j = (complexSpatialDerivative i (scalarPolynomial S c) x).re := by
      have hproj := (ContinuousLinearMap.proj j : Space →L[ℝ] ℝ).hasFDerivAt.comp x
        (((smooth_periodicTerminalAnnularVelocity S w).differentiable (by simp) x).hasFDerivAt)
      change HasFDerivAt (fun z => v z j) _ x at hproj
      rw [hf] at hproj
      exact congrArg (fun L : Space →L[ℝ] ℝ => L (basis i)) (hproj.fderiv.symm.trans hd.fderiv)
    rw [hj, complexSpatialDerivative_eq_scaled_kernel i (K i) (hK i) ha S hS c x]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_of_nonneg ha.le]
    have hInt : Integrable (fun y : V => ‖K i y‖ * M) :=
      ((K i).integrable (μ := (volume : Measure V))).norm.mul_const M
    have hBound (y : V) : ‖K i y * scalarPolynomial S c (x - chart (a⁻¹ • y))‖ ≤ ‖K i y‖ * M := by
      rw [norm_mul, hread, Complex.norm_real]
      exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ j).trans (hsup _)) (norm_nonneg _)
    have hg : Integrable (fun y : V => ‖K i y * scalarPolynomial S c (x - chart (a⁻¹ • y))‖) := by
      apply hInt.mono' _ (Eventually.of_forall (fun y => by
        simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hBound y))
      exact ((K i).continuous.mul ((smooth_scalarPolynomial S c).continuous.comp
        (continuous_const.sub (chart.continuous.comp (continuous_const.smul continuous_id))))).norm.aestronglyMeasurable
    calc
      _ ≤ a * (∫ y : V, ‖K i y * scalarPolynomial S c (x - chart (a⁻¹ • y))‖) :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) ha.le
      _ ≤ a * (∫ y : V, ‖K i y‖ * M) :=
        mul_le_mul_of_nonneg_left (integral_mono hg hInt hBound) ha.le
      _ = b i * a * M := by rw [integral_mul_const]; dsimp only [b]; ring
  calc
    _ ≤ ∑ i : Fin 3, ‖fderiv ℝ v x (basis i)‖ := opNorm_space_le_sum_directions _
    _ ≤ ∑ i : Fin 3, b i * a * M := Finset.sum_le_sum fun i _ => hdir i
    _ ≤ D * a * M := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) ha.le) hM

#print axioms exists_periodicTerminalAnnularVelocity_supDerivative_bound

end NavierStokes
