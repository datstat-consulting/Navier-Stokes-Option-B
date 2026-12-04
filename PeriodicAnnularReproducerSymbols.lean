import PeriodicEuclideanConvolution
import EuclideanPressureHeatKernel
import GradientPlancherel
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

open Filter MeasureTheory Set
open scoped ContDiff SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)

private theorem exists_hermitian_schwartz_annular_plateau {r R : ℝ} (hr : 0 < r) (hR : r ≤ R) :
    let K : Set V := {ξ | r / 2 ≤ ‖ξ‖} ∩ Metric.closedBall 0 (R + 1)
    ∃ p : 𝓢(V, ℂ), (∀ ξ ∉ K, p ξ = 0) ∧ (∀ ξ, star (p (-ξ)) = p ξ) ∧
      (∀ ξ, r ≤ ‖ξ‖ → ‖ξ‖ ≤ R → p ξ = 1) := by
  intro K
  let low : ContDiffBump (0 : V) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let high : ContDiffBump (0 : V) := ⟨R, R + 1, hr.trans_le hR, lt_add_one R⟩
  let f (ξ : V) := (1 - low ξ) * high ξ
  let h (ξ : V) := (f ξ + f (-ξ)) / 2
  have hSmooth : ContDiff ℝ ∞ h := by
    have hf : ContDiff ℝ ∞ f := (contDiff_const.sub low.contDiff).mul high.contDiff
    exact (hf.add (hf.comp contDiff_id.neg)).div_const _
  have hFOut (ξ : V) (hOut : ξ ∉ K) : f ξ = 0 := by
    by_cases hLow : r / 2 ≤ ‖ξ‖
    · have hHigh : R + 1 < ‖ξ‖ := lt_of_not_ge (fun h => hOut ⟨hLow, by
        simpa only [Metric.mem_closedBall, dist_zero_right] using h⟩)
      have hz : high ξ = 0 := by
        by_contra h
        change ξ ∈ Function.support (high : V → ℝ) at h
        rw [high.support_eq] at h
        exact (show ‖ξ‖ < R + 1 by simpa only [Metric.mem_ball, dist_zero_right] using h).not_ge hHigh.le
      simp only [f, hz, mul_zero]
    · have ho : low ξ = 1 := low.one_of_mem_closedBall (by
        simpa only [Metric.mem_closedBall, dist_zero_right] using (lt_of_not_ge hLow).le)
      simp only [f, ho, sub_self, zero_mul]
  have hSym (ξ : V) : -ξ ∈ K ↔ ξ ∈ K := by
    simp only [K, mem_inter_iff, mem_setOf_eq, Metric.mem_closedBall, dist_zero_right, norm_neg]
  have hOut (ξ : V) (hξ : ξ ∉ K) : h ξ = 0 := by
    simp only [h, hFOut ξ hξ, hFOut (-ξ) (fun hh => hξ ((hSym ξ).mp hh)), add_zero, zero_div]
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const continuous_norm)
  have hSupport : HasCompactSupport h := hK.of_isClosed_subset (isClosed_tsupport _) <|
    closure_minimal (fun ξ hξ => by by_contra hn; exact hξ (hOut ξ hn)) hK.isClosed
  let p : 𝓢(V, ℂ) := (hSupport.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hSmooth)
  have hVal (ξ : V) : p ξ = (h ξ : ℂ) := rfl
  refine ⟨p, fun ξ hξ => by rw [hVal, hOut ξ hξ, Complex.ofReal_zero], ?_, ?_⟩
  · intro ξ
    rw [hVal, hVal, Complex.star_def, Complex.conj_ofReal]
    simp [h, add_comm]
  · intro ξ hlo hhi
    have hFOne (z : V) (hz : r ≤ ‖z‖) (hz' : ‖z‖ ≤ R) : f z = 1 := by
      have hl : low z = 0 := by
        by_contra hn
        change z ∈ Function.support (low : V → ℝ) at hn
        rw [low.support_eq] at hn
        exact (show ‖z‖ < r by simpa only [Metric.mem_ball, dist_zero_right] using hn).not_ge hz
      have hh : high z = 1 := high.one_of_mem_closedBall (by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hz')
      simp [f, hl, hh]
    rw [hVal]
    have : h ξ = 1 := by
      simp only [h, hFOne ξ hlo hhi,
        hFOne (-ξ) (by simpa only [norm_neg]) (by simpa only [norm_neg])]
      norm_num
    rw [this, Complex.ofReal_one]

/-- A single real-even Schwartz plateau covers all normalized lattice
    frequencies of a physical intermediate annulus. The larger symbol
    allows a Schwartz pressure recovery on the full reproducer band. -/
theorem exists_periodicAnnularReproducer_fourier_symbols :
    ∃ p η : 𝓢(V, ℂ), ∃ K : Set V, IsCompact K ∧ (0 : V) ∉ K ∧
      (∀ ξ ∉ K, p ξ = 0) ∧ (∀ ξ, star (p (-ξ)) = p ξ) ∧
      HasCompactSupport (η : V → ℂ) ∧ (0 : V) ∉ tsupport (η : V → ℂ) ∧
      (∀ ξ, η ξ ≠ 1 → p ξ = 0) ∧
      ∀ {a : ℝ}, 0 < a → ∀ k : WaveVector, a ≤ frequencyMagnitude k → frequencyMagnitude k ≤ 4 * a →
        p (a⁻¹ • euclideanWaveVector k) = 1 := by
  let b := 2 * Real.pi
  have hb : 0 < b := by dsimp only [b]; positivity
  let r := b⁻¹
  let R := 4 * r
  have hr : 0 < r := inv_pos.mpr hb
  have hR : r ≤ R := le_mul_of_one_le_left hr.le (by norm_num)
  obtain ⟨p, hp, hpHerm, hpOne⟩ := exists_hermitian_schwartz_annular_plateau hr hR
  obtain ⟨η, hη, _, hη₁⟩ := exists_hermitian_schwartz_annular_plateau (half_pos hr)
    ((half_le_self hr.le).trans (hR.trans (le_add_of_nonneg_right zero_le_one)))
  let K : Set V := {ξ | r / 2 ≤ ‖ξ‖} ∩ Metric.closedBall 0 (R + 1)
  let H : Set V := {ξ | r / 2 / 2 ≤ ‖ξ‖} ∩ Metric.closedBall 0 (R + 1 + 1)
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const continuous_norm)
  have hH : IsCompact H := (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const continuous_norm)
  have hηsupp : tsupport (η : V → ℂ) ⊆ H := closure_minimal (fun ξ hξ => by
    by_contra ho
    exact hξ (hη ξ ho)) hH.isClosed
  have hKzero : (0 : V) ∉ K := fun h => (half_pos hr).not_ge (by simpa only [mem_setOf_eq, norm_zero] using h.1)
  have hηzero : (0 : V) ∉ tsupport (η : V → ℂ) := fun h => (half_pos (half_pos hr)).not_ge
    (by simpa only [mem_setOf_eq, norm_zero] using (hηsupp h).1)
  refine ⟨p, η, K, hK, hKzero, hp, hpHerm, hH.of_isClosed_subset (isClosed_tsupport _) hηsupp, hηzero, ?_, ?_⟩
  · intro ξ hξ
    apply hp ξ
    intro h
    exact hξ (hη₁ ξ h.1 (by simpa only [Metric.mem_closedBall, dist_zero_right] using h.2))
  · intro a ha k hlo hhi
    have hFreq : frequencyMagnitude k = b * ‖euclideanWaveVector k‖ := by
      rw [frequencyMagnitude, ← norm_euclideanWaveVector_sq, Real.sqrt_sq (norm_nonneg _)]
    have hnorm : ‖a⁻¹ • euclideanWaveVector k‖ = ‖euclideanWaveVector k‖ / a := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le), div_eq_inv_mul]
    apply hpOne (a⁻¹ • euclideanWaveVector k)
    · rw [hnorm]
      apply (le_div_iff₀ ha).mpr
      rw [hFreq] at hlo
      change b⁻¹ * a ≤ _
      rw [← div_eq_inv_mul]
      exact (div_le_iff₀ hb).mpr (by simpa only [mul_comm _ b] using hlo)
    · rw [hnorm]
      apply (div_le_iff₀ ha).mpr
      rw [hFreq] at hhi
      change ‖euclideanWaveVector k‖ ≤ (4 * b⁻¹) * a
      have hs := (le_div_iff₀ hb).mpr (by simpa only [mul_comm _ b] using hhi)
      refine hs.trans_eq ?_
      ring

#print axioms exists_periodicAnnularReproducer_fourier_symbols

end NavierStokes
