import PeriodicCollarParentGaussianDerivatives

open Set
open scoped ContDiff

namespace NavierStokes

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4200000 in
/-- A fixed smooth compact frequency symbol times a translated Gaussian
    retains modulation decay after taking any prescribed number of
    Fourier derivatives. -/
theorem exists_norm_iteratedFDeriv_compactGaussianProfile_le {f : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) {K : Set Space} (hK : IsCompact K) (hSupp : tsupport f ⊆ K)
    (m N : ℕ) : ∃ C ≥ (0 : ℝ), ∀ (q x : Space),
      ‖iteratedFDeriv ℝ m (fun y => f y * terminalFrequencyGaussian (y - q)) x‖ ≤
        C / (1 + (2 * Real.pi) * ‖q‖) ^ N := by
  classical
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  let R₀ := max 0 R
  have hR₀ : 0 ≤ R₀ := le_max_left _ _
  let L := 1 + (2 * Real.pi) * R₀
  have hL : 0 < L := by dsimp only [L]; positivity
  have hLocal (r : ℕ) : ∃ B ≥ (0 : ℝ), ∀ x ∈ K, ‖iteratedFDeriv ℝ r f x‖ ≤ B := by
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn
    exact ⟨max 0 B, le_max_left _ _, fun x hx => (hB x hx).trans (le_max_right _ _)⟩
  choose B hB hDeriv using hLocal
  choose A hA hGaussian using fun r : ℕ => exists_norm_iteratedFDeriv_terminalFrequencyGaussian_le r N
  let D := ∑ r ∈ Finset.range (m + 1), B r
  let G := ∑ r ∈ Finset.range (m + 1), A r
  have hD : 0 ≤ D := Finset.sum_nonneg fun r _ => hB r
  have hG : 0 ≤ G := Finset.sum_nonneg fun r _ => hA r
  let S := ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)
  let C := S * D * (G * L ^ N)
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro q x
  let g (y : Space) := terminalFrequencyGaussian (y - q)
  have hg : ContDiff ℝ ∞ g := contDiff_terminalFrequencyGaussian.comp (contDiff_id.sub contDiff_const)
  by_cases hx : x ∈ K
  · have hx' : ‖x‖ ≤ R₀ := (hR x hx).trans (le_max_right _ _)
    have hq : ‖q‖ ≤ ‖x‖ + ‖x - q‖ := by
      have he : x - (x - q) = q := by abel
      simpa only [he] using norm_sub_le x (x - q)
    have hBase : 1 + (2 * Real.pi) * ‖q‖ ≤ L * (1 + (2 * Real.pi) * ‖x - q‖) := by
      have hk : 0 ≤ 2 * Real.pi := by positivity
      have he := mul_le_mul_of_nonneg_left hq hk
      have hf₀ := mul_le_mul_of_nonneg_left hx' hk
      dsimp only [L]
      nlinarith only [he, hf₀, mul_nonneg (mul_nonneg hk hR₀) (mul_nonneg hk (norm_nonneg (x - q)))]
    let Q := (1 + (2 * Real.pi) * ‖q‖) ^ N
    have hQ : 0 < Q := by dsimp only [Q]; positivity
    have hBound (r : ℕ) (hr : r ≤ m) : ‖iteratedFDeriv ℝ r f x‖ ≤ D :=
      (hDeriv r x hx).trans (Finset.single_le_sum (fun j _ => hB j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)))
    have hGaussian' (r : ℕ) (hr : r ≤ m) : ‖iteratedFDeriv ℝ r g x‖ ≤ (G * L ^ N) / Q := by
      refine (hGaussian r q x).trans ?_
      have hAr : A r ≤ G := Finset.single_le_sum (fun j _ => hA j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
      apply (div_le_div_iff₀ (pow_pos (by positivity) _) hQ).mpr
      have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + (2 * Real.pi) * ‖q‖) hBase N
      rw [mul_pow] at hp
      exact (mul_le_mul hAr hp (by positivity) hG).trans_eq (by ring)
    change ‖iteratedFDeriv ℝ m (fun y => f y * g y) x‖ ≤ C / Q
    refine (norm_iteratedFDeriv_mul_le hf hg x (n := m) (by exact_mod_cast le_top)).trans ?_
    calc
      _ ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * D * ((G * L ^ N) / Q) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hiₘ := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hBound i hiₘ) (Nat.cast_nonneg _))
          (hGaussian' _ (Nat.sub_le _ _)) (norm_nonneg _) (by positivity)
      _ = _ := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        change S * D * ((G * L ^ N) / Q) = C / Q
        dsimp only [C]
        ring
  · have hSupport : tsupport (fun y => f y * g y) ⊆ tsupport f :=
      closure_mono fun y hy hfyn => hy (by simp [hfyn])
    have hOut : x ∉ tsupport (iteratedFDeriv ℝ m (fun y => f y * g y)) :=
      fun h => hx (hSupp (hSupport (tsupport_iteratedFDeriv_subset m h)))
    change ‖iteratedFDeriv ℝ m (fun y => f y * g y) x‖ ≤ _
    rw [image_eq_zero_of_notMem_tsupport hOut, norm_zero]
    positivity

#print axioms exists_norm_iteratedFDeriv_compactGaussianProfile_le

end NavierStokes
