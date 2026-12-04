import PeriodicAffineCutoffBandLeakage
import PeriodicAnnularPointPayment
import PeriodicFrameKernelBounds
import EuclideanPressureHeatKernel

open MeasureTheory Set
open scoped FourierTransform SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

private theorem normalizedAnnular_fourierMass_le {a A : ℝ} (ha : 1 ≤ a) (hA : 0 ≤ A)
    (w : Space → Space) (S : Finset WaveVector) (hzero : 0 ∉ S)
    (hModes : ∀ k ∈ S, frequencyMagnitude k ≤ 4 * a)
    (hEnergy : a * ∑ k ∈ S, velocityModeEnergy w k ≤ A ^ 2) :
    ∑ k ∈ S, ‖velocityFourierCoeff w k‖ ≤ (100 * A) * a := by
  let E := ∑ k ∈ S, velocityModeEnergy w k
  have hE : 0 ≤ E := Finset.sum_nonneg fun k _ => velocityModeEnergy_nonneg w k
  have hSub : S ⊆ annularCutoffModes (4 * a) := fun k hk =>
    mem_annularCutoffModes.mpr ⟨fun h => hzero (h ▸ hk), hModes k hk⟩
  have hCard : (S.card : ℝ) ≤ 8000 * a ^ 3 := by
    calc
      _ ≤ ((annularCutoffModes (4 * a)).card : ℝ) := by exact_mod_cast Finset.card_le_card hSub
      _ ≤ _ := (annularCutoffModes_card_le (by linarith only [ha])).trans_eq (by ring)
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ (S.card : ℝ) * E := fourierMass_finset_sq_le_card_mul_modeEnergy w S
    _ ≤ (8000 * a ^ 3) * E := mul_le_mul_of_nonneg_right hCard hE
    _ = (8000 * a ^ 2) * (a * E) := by ring
    _ ≤ (8000 * a ^ 2) * A ^ 2 := mul_le_mul_of_nonneg_left hEnergy (by positivity)
    _ ≤ _ := by nlinarith only [mul_nonneg (sq_nonneg a) (sq_nonneg A)]

private theorem exists_uniform_fourierCutoff_shift_decay (χ : 𝓢(V, ℂ)) (m : ℕ)
    {B : ℝ} (hB : 0 ≤ B) :
    ∃ C ≥ (0 : ℝ), ∀ η : V, ‖η‖ ≤ B → ∀ ξ : V,
      ‖(𝓕 χ : 𝓢(V, ℂ)) (ξ - η)‖ ≤ C / (1 + ‖ξ‖) ^ m := by
  let f := (𝓕 χ : 𝓢(V, ℂ))
  let Q := SchwartzMap.seminorm ℂ 0 0 f + SchwartzMap.seminorm ℂ m 0 f
  have hQ : 0 ≤ Q := add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
  let C := 2 ^ m * Q * (1 + B) ^ m
  refine ⟨C, by dsimp only [C]; positivity, fun η hη ξ => ?_⟩
  have hf : ‖f (ξ - η)‖ ≤ 2 ^ m * Q / (1 + ‖ξ - η‖) ^ m := by
    apply le_two_pow_mul_div_one_add_pow_of_le m (norm_nonneg _) (norm_nonneg _)
    · exact (f.norm_le_seminorm ℂ _).trans (le_add_of_nonneg_right (apply_nonneg _ _))
    · exact (f.norm_pow_mul_le_seminorm ℂ m _).trans
        (le_add_of_nonneg_left (apply_nonneg _ _))
  have hTriangle : ‖ξ‖ ≤ ‖ξ - η‖ + B := by
    have h := norm_add_le (ξ - η) η
    rw [sub_add_cancel] at h
    exact h.trans (add_le_add le_rfl hη)
  have hBase : 1 + ‖ξ‖ ≤ (1 + B) * (1 + ‖ξ - η‖) := by
    nlinarith only [hTriangle, mul_nonneg hB (norm_nonneg (ξ - η))]
  have hPow := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖ξ‖) hBase m
  rw [mul_pow] at hPow
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ ‖f (ξ - η)‖ * ((1 + B) ^ m * (1 + ‖ξ - η‖) ^ m) :=
      mul_le_mul_of_nonneg_left hPow (norm_nonneg _)
    _ = (1 + B) ^ m * (‖f (ξ - η)‖ * (1 + ‖ξ - η‖) ^ m) := by ring
    _ ≤ (1 + B) ^ m * (2 ^ m * Q) :=
      mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mp hf) (by positivity)
    _ = C := by dsimp only [C]; ring

set_option maxHeartbeats 4300000 in
/-- The exact normalized finite section with a fixed spatial cutoff has
    uniform Fourier decay of every prescribed polynomial order. The
    constant uses the uncut normalized energy and the affine chart bound. -/
theorem exists_periodicTerminalAnnular_cutoff_fourier_decay
    (χ : 𝓢(V, ℂ)) (m : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C ≥ (0 : ℝ), ∀ {w : Space → Space}, SmoothPeriodicSolenoidal w →
      ∀ S : Finset WaveVector, (0 : WaveVector) ∉ S → (∀ k, -k ∈ S ↔ k ∈ S) →
      ∀ {a A : ℝ}, 1 ≤ a → 0 ≤ A → (∀ k ∈ S, frequencyMagnitude k ≤ 4 * a) →
      a * ∑ k ∈ S, velocityModeEnergy w k ≤ A ^ 2 →
      ∀ (center : Space) (L : V →L[ℝ] V), ‖L‖ ≤ a⁻¹ * B →
      ∀ (i : Fin 3) (ξ : V),
        ‖𝓕 (fun y : V => χ y * ((a⁻¹ : ℝ) : ℂ) *
          (periodicTerminalAnnularVelocity S w (center + chart (L y)) i : ℂ)) ξ‖ ≤
          C * A / (1 + ‖ξ‖) ^ m := by
  classical
  obtain ⟨D, hD, hDecay⟩ := exists_uniform_fourierCutoff_shift_decay χ m (mul_nonneg (by norm_num) hB :
    0 ≤ 4 * B)
  refine ⟨100 * D, by positivity, ?_⟩
  intro w hw S hzero hsym a A ha hA hModes hEnergy center L hL i ξ
  let v := periodicTerminalAnnularVelocity S w
  let coeff (k : WaveVector) : ℂ := if k ∈ S then ((a⁻¹ : ℝ) : ℂ) * velocityFourierCoeff w k i else 0
  let η (k : WaveVector) := L.adjoint (euclideanWaveVector k)
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have hNormη (k : WaveVector) (hk : k ∈ S) : ‖η k‖ ≤ 4 * B := by
    have hWave : ‖euclideanWaveVector k‖ ≤ frequencyMagnitude k := by
      rw [frequencyMagnitude, ← norm_euclideanWaveVector_sq, Real.sqrt_sq (norm_nonneg _)]
      exact le_mul_of_one_le_left (norm_nonneg _) (by linarith only [Real.pi_gt_three])
    calc
      _ ≤ ‖L.adjoint‖ * ‖euclideanWaveVector k‖ := L.adjoint.le_opNorm _
      _ ≤ (a⁻¹ * B) * (4 * a) := mul_le_mul
        ((ContinuousLinearMap.adjoint.norm_map L).le.trans hL) (hWave.trans (hModes k hk))
        (norm_nonneg _) (by positivity)
      _ = _ := by field_simp [ha₀.ne']
  have hSummable : Summable (fun k => ‖coeff k‖) :=
    summable_of_ne_finset_zero (s := S) fun k hk => by simp [coeff, hk]
  have hCoeff (k : WaveVector) : coeff k = ((a⁻¹ : ℝ) : ℂ) * velocityFourierCoeff v k i := by
    have hv := velocityFourierCoeff_periodicTerminalAnnularVelocity hw S hsym k
    rw [show velocityFourierCoeff v k = _ from hv]
    by_cases hk : k ∈ S <;> simp [coeff, hk]
  have hSeries (x : Space) : (∑' k, coeff k * modeCharacter k x) = ((a⁻¹ : ℝ) : ℂ) * (v x i : ℂ) := by
    simp_rw [hCoeff, mul_assoc, tsum_mul_left]
    exact congrArg (((a⁻¹ : ℝ) : ℂ) * ·)
      (congrFun (velocityFourierSeries_initial (smoothPeriodicSolenoidal_periodicTerminalAnnularVelocity hw S) x) i)
  have hFourier := fourier_cutoff_affine_periodicSeries χ L center coeff hSummable ξ
  simp_rw [hSeries, ← mul_assoc] at hFourier
  have hShift (k : WaveVector) (hk : k ∈ S) :
      ‖coeff k * modeCharacter k center * (𝓕 χ : 𝓢(V, ℂ)) (ξ - η k)‖ ≤
        (a⁻¹ * ‖velocityFourierCoeff w k‖) * (D / (1 + ‖ξ‖) ^ m) := by
    rw [norm_mul, norm_mul, norm_modeCharacter, mul_one, show coeff k = _ from if_pos hk,
      norm_mul, Complex.norm_of_nonneg (inv_nonneg.mpr ha₀.le)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (by positivity))
      (hDecay (η k) (hNormη k hk) ξ) (norm_nonneg _) (by positivity)
  rw [hFourier, tsum_eq_sum (s := S) (fun k hk => by simp [coeff, hk])]
  calc
    _ ≤ ∑ k ∈ S, (a⁻¹ * ‖velocityFourierCoeff w k‖) * (D / (1 + ‖ξ‖) ^ m) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum hShift)
    _ = (a⁻¹ * ∑ k ∈ S, ‖velocityFourierCoeff w k‖) * (D / (1 + ‖ξ‖) ^ m) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ (a⁻¹ * ((100 * A) * a)) * (D / (1 + ‖ξ‖) ^ m) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (normalizedAnnular_fourierMass_le ha hA w S hzero hModes hEnergy)
          (by positivity)) (by positivity)
    _ = _ := by field_simp [ha₀.ne']

#print axioms exists_periodicTerminalAnnular_cutoff_fourier_decay

end NavierStokes
