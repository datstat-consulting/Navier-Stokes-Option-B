import PeriodicGuardedAnnularFirstHit
import PeriodicAffineCutoffGuardDecay
import AffineLerayTransport
import AffineEuclideanFrameBound
import EuclideanPressureHeatKernel
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "chart" => EuclideanSpace.equiv (Fin 3) ℝ

private theorem frequencyMagnitude_eq_two_pi_mul_wave_norm (k : WaveVector) :
    frequencyMagnitude k = (2 * Real.pi) * ‖euclideanWaveVector k‖ := by
  rw [frequencyMagnitude, ← norm_euclideanWaveVector_sq, Real.sqrt_sq (norm_nonneg _)]

private theorem adjoint_periodicAffineEuclideanLinearPart (a : ℝ) (e : Space ≃L[ℝ] Space) :
    (periodicAffineEuclideanLinearPart a e).adjoint =
      a⁻¹ • (affineEuclideanFrame e).toContinuousLinearMap.adjoint := by
  have hLinear : periodicAffineEuclideanLinearPart a e = a⁻¹ • (affineEuclideanFrame e).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro x
    change (chart).symm (a⁻¹ • e (chart x)) = a⁻¹ • (chart).symm (e (chart x))
    exact map_smul (chart).symm _ _
  rw [hLinear]
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [ContinuousLinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right]

private theorem norm_periodicAffine_frequency_bounds
    {a M D : ℝ} (ha : 0 < a) (e : Space ≃L[ℝ] Space)
    (hM : ‖(affineEuclideanFrame e).toContinuousLinearMap‖ ≤ M)
    (hD : ‖(affineEuclideanFrame e).symm.toContinuousLinearMap‖ ≤ D)
    (k : WaveVector) :
    let η := (periodicAffineEuclideanLinearPart a e).adjoint (euclideanWaveVector k)
    a * ‖η‖ ≤ M * frequencyMagnitude k ∧
      frequencyMagnitude k ≤ (2 * Real.pi * D) * (a * ‖η‖) := by
  intro η
  let A := affineEuclideanFrame e
  let v := euclideanWaveVector k
  have hNorm : a * ‖η‖ = ‖A.toContinuousLinearMap.adjoint v‖ := by
    change a * ‖(periodicAffineEuclideanLinearPart a e).adjoint v‖ = _
    rw [adjoint_periodicAffineEuclideanLinearPart, ContinuousLinearMap.smul_apply, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr ha.le), ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  have hNormV : ‖v‖ ≤ frequencyMagnitude k := by
    rw [frequencyMagnitude_eq_two_pi_mul_wave_norm]
    exact le_mul_of_one_le_left (norm_nonneg _) (by linarith only [Real.pi_gt_three])
  have hInv : A.symm.toContinuousLinearMap.adjoint (A.toContinuousLinearMap.adjoint v) = v := by
    have hComp : A.toContinuousLinearMap.comp A.symm.toContinuousLinearMap = ContinuousLinearMap.id ℝ V := by
      apply ContinuousLinearMap.ext
      exact A.apply_symm_apply
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_comp, hComp, ContinuousLinearMap.adjoint_id]
    rfl
  have hInvNorm : ‖v‖ ≤ D * ‖A.toContinuousLinearMap.adjoint v‖ := by
    calc
      _ = ‖A.symm.toContinuousLinearMap.adjoint (A.toContinuousLinearMap.adjoint v)‖ :=
        congrArg norm hInv.symm
      _ ≤ ‖A.symm.toContinuousLinearMap.adjoint‖ * ‖A.toContinuousLinearMap.adjoint v‖ :=
        A.symm.toContinuousLinearMap.adjoint.le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_right ((ContinuousLinearMap.adjoint.norm_map _).le.trans hD) (norm_nonneg _)
  constructor
  · rw [hNorm]
    exact (A.toContinuousLinearMap.adjoint.le_opNorm v).trans (mul_le_mul
      ((ContinuousLinearMap.adjoint.norm_map _).le.trans hM) hNormV (norm_nonneg _) ((norm_nonneg _).trans hM))
  · rw [hNorm]
    calc
      _ = (2 * Real.pi) * ‖v‖ := frequencyMagnitude_eq_two_pi_mul_wave_norm k
      _ ≤ (2 * Real.pi) * (D * ‖A.toContinuousLinearMap.adjoint v‖) :=
        mul_le_mul_of_nonneg_left hInvNorm (by positivity)
      _ = _ := (mul_assoc _ _ _).symm

/-- A compact detector band can be widened at fixed positive radial edges so
    that it contains every retained physical mode and a uniform buffer.
    The original detector, scale, and physical annulus remain available. -/
theorem exists_bufferedAnnularBand_of_periodic_section
    {K₀ : Set V} (hK₀ : IsCompact K₀) {r₀ lo hi E : ℝ}
    (hr₀ : 0 < r₀) (hKlo : ∀ ξ ∈ K₀, r₀ ≤ ‖ξ‖)
    (hlo : 0 < lo) (hhi : 0 ≤ hi) (hE : 0 ≤ E) :
    ∃ K : Set V, IsCompact K ∧ K₀ ⊆ K ∧ ∃ r > 0, ∃ R ≥ 0, ∃ d > 0,
      (∀ ξ ∈ K, r ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ R) ∧
      ∀ {a : ℝ}, 0 < a → ∀ e : Space ≃L[ℝ] Space,
        ‖e.toContinuousLinearMap‖ ≤ E → ‖e.symm.toContinuousLinearMap‖ ≤ E →
        ∀ k : WaveVector, lo * a ≤ frequencyMagnitude k → frequencyMagnitude k ≤ hi * a →
        ∀ ξ ∉ K, d ≤ ‖ξ - (periodicAffineEuclideanLinearPart a e).adjoint (euclideanWaveVector k)‖ := by
  obtain ⟨R₀, hR₀⟩ := hK₀.exists_bound_of_continuousOn continuous_id.continuousOn
  let coord := EuclideanSpace.equiv (Fin 3) ℝ
  let M := 1 + ‖coord.symm.toContinuousLinearMap‖ * E * ‖coord.toContinuousLinearMap‖
  have hM : 0 < M := by dsimp only [M]; positivity
  have hFrame (e : Space ≃L[ℝ] Space) (he : ‖e.toContinuousLinearMap‖ ≤ E) :
      ‖(affineEuclideanFrame e).toContinuousLinearMap‖ ≤ M := by
    have hSame : (affineEuclideanFrame e).toContinuousLinearMap =
        (euclideanPressureFrame e).toContinuousLinearMap := by ext x; rfl
    rw [hSame]
    exact (norm_euclideanPressureFrame_le e).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he (norm_nonneg _)) (norm_nonneg _)).trans
      (le_add_of_nonneg_left zero_le_one))
  let d := lo / (2 * (2 * Real.pi * M))
  have hd : 0 < d := div_pos hlo (by positivity)
  let A : Set V := {ξ | d ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ M * hi + d}
  let K := K₀ ∪ A
  have hAclosed : IsClosed A := (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)
  have hAcompact : IsCompact A := (isCompact_closedBall (0 : V) (M * hi + d)).of_isClosed_subset hAclosed
    (fun ξ hξ => Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hξ.2))
  let R := max R₀ (M * hi + d)
  refine ⟨K, hK₀.union hAcompact, subset_union_left, min r₀ d, lt_min hr₀ hd, R,
    (by positivity : 0 ≤ M * hi + d).trans (le_max_right _ _), d, hd, ?_, ?_⟩
  · intro ξ hξ
    rcases hξ with hξ | hξ
    · exact ⟨(min_le_left _ _).trans (hKlo ξ hξ), (hR₀ ξ hξ).trans (le_max_left _ _)⟩
    · exact ⟨(min_le_right _ _).trans hξ.1, hξ.2.trans (le_max_right _ _)⟩
  · intro a ha e hF hFi k hklo hkhi ξ hξ
    let η := (periodicAffineEuclideanLinearPart a e).adjoint (euclideanWaveVector k)
    have hFi' : ‖(affineEuclideanFrame e).symm.toContinuousLinearMap‖ ≤ M := by
      convert hFrame e.symm hFi using 2
    obtain ⟨hUpper, hLower⟩ := norm_periodicAffine_frequency_bounds ha e (hFrame e hF) hFi' k
    have hηUpper : ‖η‖ ≤ M * hi := by
      apply le_of_mul_le_mul_left _ ha
      exact (hUpper.trans (mul_le_mul_of_nonneg_left hkhi hM.le)).trans_eq (by ring)
    have hηLower : 2 * d ≤ ‖η‖ := by
      have hP : 0 < (2 * Real.pi * M) := by positivity
      apply le_of_mul_le_mul_left (a := a) _ ha
      apply le_of_mul_le_mul_left (a := 2 * Real.pi * M) _ hP
      calc
        _ = lo * a := by dsimp only [d]; field_simp
        _ ≤ _ := hklo.trans hLower
    have hNotA : ξ ∉ A := fun h => hξ (Or.inr h)
    change ¬ (d ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ M * hi + d) at hNotA
    push Not at hNotA
    by_cases hξlo : ‖ξ‖ < d
    · rw [norm_sub_rev]
      exact (by linarith only [hξlo, hηLower] : d ≤ ‖η‖ - ‖ξ‖).trans (norm_sub_norm_le η ξ)
    · have hξhi := hNotA (le_of_not_gt hξlo)
      exact (by linarith only [hξhi, hηUpper] : d ≤ ‖ξ‖ - ‖η‖).trans (norm_sub_norm_le ξ η)

/-- Fixed frequency guard edges work for all children of all roots whose
    Euclidean affine frames obey the two operator norm bounds. -/
theorem exists_guardedAnnularModes_frequency_gap {c C M D : ℝ}
    (hc : 0 < c) (hC : c ≤ C) (hM : 0 < M) (hD : 0 < D) :
    ∃ ρ > (0 : ℝ), ∃ R : ℝ, ρ ≤ 1 ∧ 4 ≤ R ∧
      ∀ {a : ℝ}, 0 < a → ∀ (e : Space ≃L[ℝ] Space),
      ‖(affineEuclideanFrame e).toContinuousLinearMap‖ ≤ M →
      ‖(affineEuclideanFrame e).symm.toContinuousLinearMap‖ ≤ D →
      ∀ (j : ℤ) (ξ : V),
      let q := periodicDyadicScale j / a
      c * q ≤ ‖ξ‖ → ‖ξ‖ ≤ C * q →
      ∀ k ∉ guardedAnnularModes ρ R j,
        (c / 2) * q ≤ ‖ξ - (periodicAffineEuclideanLinearPart a e).adjoint (euclideanWaveVector k)‖ := by
  let ρ := min 1 ((c / 2) / M)
  let R := max 4 (2 * (2 * Real.pi * D) * C)
  have hρ : 0 < ρ := lt_min zero_lt_one (div_pos (half_pos hc) hM)
  have hρM : M * ρ ≤ c / 2 := mul_comm ρ M ▸ (le_div_iff₀ hM).mp (min_le_right 1 _)
  have hR := le_max_right (4 : ℝ) (2 * (2 * Real.pi * D) * C)
  refine ⟨ρ, hρ, R, min_le_left _ _, le_max_left _ _, ?_⟩
  intro a ha e hFrame hInverse j ξ q hξlo hξhi k hk
  let scale := periodicDyadicScale j
  have hScale := periodicDyadicScale_pos j
  have hq : 0 < q := div_pos hScale ha
  have hqScale : a * q = scale := by
    change a * (scale / a) = scale
    rw [mul_comm, div_mul_cancel₀ _ ha.ne']
  let η := (periodicAffineEuclideanLinearPart a e).adjoint (euclideanWaveVector k)
  obtain ⟨hForward, hBackward⟩ := norm_periodicAffine_frequency_bounds ha e hFrame hInverse k
  have hOutside : frequencyMagnitude k < ρ * scale ∨ R * scale < frequencyMagnitude k := by
    by_cases hk₀ : k = 0
    · left
      rw [hk₀, show frequencyMagnitude 0 = 0 by simp [frequencyMagnitude, waveLengthSq]]
      exact mul_pos hρ hScale
    · by_contra! h
      exact hk (mem_guardedAnnularModes.mpr ⟨hk₀, h.1, h.2⟩)
  change c / 2 * q ≤ ‖ξ - η‖
  rcases hOutside with hLo | hHi
  · have hη : ‖η‖ ≤ (c / 2) * q := by
      apply le_of_mul_le_mul_left _ ha
      calc
        _ ≤ M * frequencyMagnitude k := hForward
        _ ≤ M * (ρ * scale) := mul_le_mul_of_nonneg_left hLo.le hM.le
        _ = (M * ρ) * scale := (mul_assoc _ _ _).symm
        _ ≤ (c / 2) * scale := mul_le_mul_of_nonneg_right hρM hScale.le
        _ = a * ((c / 2) * q) := by rw [← hqScale]; ring
    exact (by linarith only [hη, hξlo] : c / 2 * q ≤ ‖ξ‖ - ‖η‖).trans (norm_sub_norm_le ξ η)
  · have hη : 2 * C * q ≤ ‖η‖ := by
      apply le_of_mul_le_mul_left _ ha
      apply le_of_mul_le_mul_left (a := 2 * Real.pi * D) _ (by positivity)
      calc
        _ = (2 * (2 * Real.pi * D) * C) * scale := by rw [← hqScale]; ring
        _ ≤ R * scale := mul_le_mul_of_nonneg_right hR hScale.le
        _ ≤ frequencyMagnitude k := hHi.le
        _ ≤ _ := hBackward
    rw [norm_sub_rev]
    have hCq := mul_le_mul_of_nonneg_right hC hq.le
    have hcq := mul_nonneg hc.le hq.le
    exact (by linarith only [hη, hξhi, hCq, hcq] : c / 2 * q ≤ ‖η‖ - ‖ξ‖).trans (norm_sub_norm_le η ξ)

/-- A root shell of diameter proportional to the relative scale has the
    volume used in the cutoff leakage bound. -/
theorem volume_rootBand_le_of_frequency_bound {q C : ℝ} (hq : 0 < q) (hC : 0 < C)
    {K : Set V} (hK : ∀ ξ ∈ K, ‖ξ‖ ≤ C * q) :
    ((volume : Measure V) K).toReal ≤ ((4 * Real.pi / 3) * (2 * C) ^ 3) * q ^ 3 := by
  let r := 2 * C * q
  have hr : 0 < r := mul_pos (mul_pos (by norm_num) hC) hq
  have hsub : K ⊆ Metric.ball (0 : V) r := by
    intro ξ hξ
    rw [Metric.mem_ball, dist_zero_right]
    exact (hK ξ hξ).trans_lt (by dsimp only [r]; linarith only [mul_pos hC hq])
  have h := ENNReal.toReal_mono (measure_ball_ne_top : (volume : Measure V) (Metric.ball (0 : V) r) ≠ ∞)
    (measure_mono hsub)
  rw [EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)] at h
  exact h.trans_eq (by dsimp only [r]; ring)

#print axioms exists_guardedAnnularModes_frequency_gap
#print axioms exists_bufferedAnnularBand_of_periodic_section

end NavierStokes
