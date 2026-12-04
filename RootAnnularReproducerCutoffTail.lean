import RootAnnularSolenoidalReproducer

open Filter MeasureTheory Set
open scoped InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
local notation "Field" => 𝓢(V, C³)

private theorem exists_integrable_exteriorTail_small {f : V → ℝ} (hf : Integrable f vol) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, (∫ y in (Metric.closedBall (0 : V) (n + 1 : ℝ))ᶜ, f y ∂vol) < ε := by
  let K (n : ℕ) := (Metric.closedBall (0 : V) (n + 1 : ℝ))ᶜ
  have hm (n : ℕ) : MeasurableSet (K n) := measurableSet_closedBall.compl
  let F (n : ℕ) := (K n).indicator f
  have hlim := tendsto_integral_filter_of_dominated_convergence (l := atTop) (F := F)
    (f := fun _ : V => (0 : ℝ)) (fun x => ‖f x‖)
    (Eventually.of_forall fun n => hf.aestronglyMeasurable.indicator (hm n)) ?_ hf.norm ?_
  · rw [integral_zero] at hlim
    have h := hlim.congr (fun n => integral_indicator (hm n))
    exact (h.eventually_lt_const hε).exists
  · exact Eventually.of_forall fun n => Eventually.of_forall fun x => by
      by_cases hx : x ∈ K n <;> simp [F, hx]
  · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    have hnR : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    have hx : x ∈ Metric.closedBall (0 : V) (n + 1 : ℝ) :=
      Metric.mem_closedBall.mpr (by rw [dist_zero_right]; linarith)
    exact (indicator_of_notMem (show x ∉ K n from by simpa [K] using hx) f).symm

set_option maxHeartbeats 2400000 in
/-- A growing cutoff preserves the integral read of a bounded normalized
    periodic slice against each member of a fixed Schwartz family. The
    threshold only uses their L¹ tails and the amplitude cap. -/
theorem exists_sqrtRootCutoff_reproducer_read_error_lt
    (χ : 𝓢(V, ℂ)) (hχabs : ∀ y, |(χ y).re| ≤ 1)
    (hχone : ∀ y ∈ Metric.closedBall (0 : V) 1, χ y = 1) (φ : Fin 3 → Field)
    {cap ε : ℝ} (hCap : 0 < cap) (hε : 0 < ε) :
    ∃ Λ ≥ (1 : ℝ), ∀ a ≥ Λ, ∀ (v : V → C³), Continuous v → (∀ y, ‖v y‖ ≤ cap) →
      ∀ U : Packet, (∀ᵐ y ∂vol, U y = (((χ ((Real.sqrt a)⁻¹ • y)).re : ℂ)) • v y) →
        ∀ i, |(⟪U, (φ i).toLp 2 vol⟫_ℂ).re - (∫ y : V, ⟪v y, φ i y⟫_ℂ ∂vol).re| < ε := by
  let e (y : V) := ∑ i : Fin 3, ‖φ i y‖
  have he : Integrable e vol := integrable_finset_sum _ (fun i _ => ((φ i).integrable (μ := vol)).norm)
  obtain ⟨n, hn⟩ := exists_integrable_exteriorTail_small he (div_pos hε (by positivity : 0 < 2 * cap))
  let R := (n : ℝ) + 1
  let K := Metric.closedBall (0 : V) R
  have hR : 1 ≤ R := le_add_of_nonneg_left (Nat.cast_nonneg n)
  refine ⟨R ^ 2, by nlinarith only [hR, sq_nonneg (R - 1)], ?_⟩
  intro a ha v hv hBound U hU i
  let η (y : V) := (χ ((Real.sqrt a)⁻¹ • y)).re
  let f (y : V) := ⟪v y, φ i y⟫_ℂ
  let q (y : V) := ((η y : ℂ) - 1) * f y
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have ha₀ : 0 ≤ a := (sq_nonneg R).trans ha
  have hr := (Real.le_sqrt hR₀ ha₀).mpr ha
  have hrPos : 0 < Real.sqrt a := zero_lt_one.trans_le (hR.trans hr)
  have hη (y : V) (hy : y ∈ K) : η y = 1 := by
    have hyR : ‖y‖ ≤ R := by simpa only [K, Metric.mem_closedBall, dist_zero_right] using hy
    have hBall : (Real.sqrt a)⁻¹ • y ∈ Metric.closedBall (0 : V) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hrPos.le), ← div_eq_inv_mul]
      exact (div_le_one hrPos).mpr (hyR.trans hr)
    rw [show η y = (χ ((Real.sqrt a)⁻¹ • y)).re from rfl, hχone _ hBall, Complex.one_re]
  have hf : Integrable f vol := by
    exact (((φ i).integrable (μ := vol)).norm.const_mul cap).mono'
      (hv.inner (φ i).continuous).aestronglyMeasurable (Eventually.of_forall fun y =>
        (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hBound y) (norm_nonneg _)))
  have hDiff : (fun y : V => ⟪U y, ((φ i).toLp 2 vol : Packet) y⟫_ℂ - f y) =ᵐ[vol] q := by
    filter_upwards [hU, (φ i).coeFn_toLp 2 vol] with y hυ hφ
    rw [hυ, hφ, inner_smul_left, Complex.conj_ofReal]
    change (η y : ℂ) * f y - f y = ((η y : ℂ) - 1) * f y
    ring
  have hSource := L2.integrable_inner (𝕜 := ℂ) U ((φ i).toLp 2 vol)
  have hq := (hSource.sub hf).congr hDiff
  have hNorm (y : V) : ‖q y‖ ≤ (2 * cap) * Kᶜ.indicator e y := by
    by_cases hy : y ∈ K
    · rw [indicator_of_notMem (show y ∉ Kᶜ from fun hh => hh hy)]
      simp only [q, hη y hy, Complex.ofReal_one, sub_self, zero_mul, norm_zero, mul_zero, le_refl]
    · rw [indicator_of_mem (show y ∈ Kᶜ from hy), show ‖q y‖ = ‖(η y : ℂ) - 1‖ * ‖f y‖ from norm_mul _ _]
      have hCut : ‖(η y : ℂ) - 1‖ ≤ 2 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have h := abs_sub_le (η y) (0 : ℝ) 1
        simp only [sub_zero, zero_sub, abs_neg, abs_one] at h
        exact h.trans (by linarith only [hχabs ((Real.sqrt a)⁻¹ • y)])
      have hφE : ‖φ i y‖ ≤ e y := Finset.single_le_sum (fun j _ => norm_nonneg (φ j y)) (Finset.mem_univ i)
      have hFy : ‖f y‖ ≤ cap * e y := (norm_inner_le_norm _ _).trans
        (mul_le_mul (hBound y) hφE (norm_nonneg _) hCap.le)
      exact (mul_le_mul hCut hFy (norm_nonneg _) (by norm_num)).trans_eq (mul_assoc _ _ _).symm
  have hIntBound : (∫ y : V, ‖q y‖ ∂vol) < ε := by
    calc
      _ ≤ ∫ y : V, (2 * cap) * Kᶜ.indicator e y ∂vol := integral_mono_ae hq.norm
        ((he.indicator measurableSet_closedBall.compl).const_mul _) (Eventually.of_forall hNorm)
      _ = (2 * cap) * ∫ y in Kᶜ, e y ∂vol := by rw [integral_const_mul, integral_indicator measurableSet_closedBall.compl]
      _ < (2 * cap) * (ε / (2 * cap)) := mul_lt_mul_of_pos_left hn (by positivity)
      _ = _ := by field_simp
  rw [L2.inner_def, ← Complex.sub_re]
  change |((∫ y : V, ⟪U y, ((φ i).toLp 2 vol : Packet) y⟫_ℂ ∂vol) - ∫ y : V, f y ∂vol).re| < ε
  have hSub : (∫ y : V, ⟪U y, ((φ i).toLp 2 vol : Packet) y⟫_ℂ ∂vol) - (∫ y : V, f y ∂vol) =
      ∫ y : V, (⟪U y, ((φ i).toLp 2 vol : Packet) y⟫_ℂ - f y) ∂vol := (integral_sub hSource hf).symm
  rw [hSub, integral_congr_ae hDiff]
  exact (Complex.abs_re_le_norm _).trans_lt ((norm_integral_le_integral_norm _).trans_lt hIntBound)

#print axioms exists_sqrtRootCutoff_reproducer_read_error_lt

end NavierStokes
