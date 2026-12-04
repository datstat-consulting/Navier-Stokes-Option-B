import RootResidualExhaustion

open Filter Set

namespace NavierStokes

private theorem sqrt_pow_nonneg {R : ℝ} (hR : 0 ≤ R) (k : ℕ) :
    Real.sqrt (R ^ k) = (Real.sqrt R) ^ k := by
  induction k with
  | zero => simp
  | succ j ih =>
    rw [pow_succ R, Real.sqrt_mul (pow_nonneg hR _), ih, pow_succ]

private theorem relativeShell_sqrt_scale {scale : ℕ → ℝ} {R : ℝ} {n k : ℕ}
    (hR : 0 ≤ R) (hpos : ∀ j, 0 ≤ scale j) :
    RelativeShell (fun j => Real.sqrt (scale j)) (Real.sqrt R) n k = RelativeShell scale R n k := by
  have hle {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : Real.sqrt x ≤ Real.sqrt y ↔ x ≤ y := by
    refine ⟨fun h => ?_, Real.sqrt_le_sqrt⟩
    have hh := pow_le_pow_left₀ (Real.sqrt_nonneg x) h 2
    simpa only [Real.sq_sqrt hx, Real.sq_sqrt hy] using hh
  have hlt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : Real.sqrt x < Real.sqrt y ↔ x < y := by
    rw [← not_le, hle hy hx, not_le]
  ext j
  change (n ≤ j ∧ (Real.sqrt R) ^ k * Real.sqrt (scale n) ≤ Real.sqrt (scale j) ∧
    Real.sqrt (scale j) < (Real.sqrt R) ^ (k + 1) * Real.sqrt (scale n)) ↔
      n ≤ j ∧ R ^ k * scale n ≤ scale j ∧ scale j < R ^ (k + 1) * scale n
  rw [← sqrt_pow_nonneg hR k, ← sqrt_pow_nonneg hR (k + 1),
    ← Real.sqrt_mul (pow_nonneg hR k), ← Real.sqrt_mul (pow_nonneg hR (k + 1)),
    hle (mul_nonneg (pow_nonneg hR _) (hpos n)) (hpos j),
    hlt (hpos j) (mul_nonneg (pow_nonneg hR _) (hpos n))]

/-- The weight in the physical energy pairing is the ratio of the square
    roots of the root scale and child scale. -/
theorem rootHalfScaleWeight_eq_sqrt_ratio {base q : ℝ} (hbase : 0 < base) (hq : 0 < q) :
    (q / base) ^ (-(1 / 2) : ℝ) = Real.sqrt base / Real.sqrt q := by
  rw [Real.rpow_neg (div_nonneg hq.le hbase.le), ← Real.sqrt_eq_rpow, Real.sqrt_div hq.le, inv_div]

/-- The summable tolerance tail bounds the energy pairing weights on a
    finite prefix at a future-minimum root. -/
theorem rootHalfScale_prefix_le_tolerance_tail {scale ε : ℕ → ℝ} {n : ℕ}
    (hpos : ∀ j, 0 < scale j) (hn : FutureMinimum scale n) (hε : ∀ j, 0 ≤ ε j)
    (hεsum : Summable ε) (J : Finset ℕ) (hJ : ∀ j ∈ J, n ≤ j) :
    (∑ j ∈ J, (scale j / scale n) ^ (-(1 / 2) : ℝ) * ε j) ≤ ∑' j, ε (j + n) := by
  have htail : (∑ j ∈ J, ε j) ≤ ∑' j, ε (j + n) := by
    simpa only [div_one, Real.one_rpow, one_mul] using
      rootResidual_prefix_le_tolerance_tail (scale := fun _ => 1) (η := 0)
        (fun _ => zero_lt_one) le_rfl (fun _ _ => le_rfl) hε hεsum J hJ
  refine (Finset.sum_le_sum fun j hj => ?_).trans htail
  rw [rootHalfScaleWeight_eq_sqrt_ratio (hpos n) (hpos j)]
  have hle := (div_le_one₀ (Real.sqrt_pos.2 (hpos j))).mpr (Real.sqrt_le_sqrt (hn j (hJ j hj)))
  exact mul_le_of_le_one_left (hε j) hle

set_option maxHeartbeats 850000 in
/-- A bounded shell occupation gives the geometric high-shell tail for
    the half-power scale weights in the finite-prefix energy work. -/
theorem rootHalfScale_prefix_high_le_of_shellOccupation
    {scale ε : ℕ → ℝ} {R E : ℝ} {n M K : ℕ}
    (hscale : Tendsto scale atTop atTop) (hR : 1 < R) (hpos : ∀ j, 0 < scale j)
    (hn : FutureMinimum scale n) (hM : ∀ k, shellOccupation scale R n k ≤ M) (hE : 0 ≤ E)
    (J : Finset ℕ) (hJ : ∀ j ∈ J, n ≤ j) (hHigh : ∀ j ∈ J, R ^ K * scale n ≤ scale j)
    (hε : ∀ j ∈ J, ε j ≤ E) :
    (∑ j ∈ J, (scale j / scale n) ^ (-(1 / 2) : ℝ) * ε j) ≤
      E * (((M : ℝ) / (1 - (Real.sqrt R)⁻¹)) * ((Real.sqrt R)⁻¹) ^ K) := by
  let s (j : ℕ) := Real.sqrt (scale j)
  let ρ := Real.sqrt R
  have hR₀ : 0 ≤ R := zero_le_one.trans hR.le
  have hρ : 1 < ρ := by
    change 1 < Real.sqrt R
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hR
  have hs : Tendsto s atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun x => ?_
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hscale (x ^ 2)
    exact ⟨N, fun j hj => Real.le_sqrt_of_sq_le (hN j hj)⟩
  have hspos (j : ℕ) : 0 < s j := Real.sqrt_pos.2 (hpos j)
  have hsn : FutureMinimum s n := fun j hj => Real.sqrt_le_sqrt (hn j hj)
  have hsM (k : ℕ) : shellOccupation s ρ n k ≤ M := by
    change (RelativeShell (fun j => Real.sqrt (scale j)) (Real.sqrt R) n k).ncard ≤ M
    rw [relativeShell_sqrt_scale hR₀ (fun j => (hpos j).le)]
    exact hM k
  have hsHigh (j : ℕ) (hj : j ∈ J) : ρ ^ K * s n ≤ s j := by
    change (Real.sqrt R) ^ K * Real.sqrt (scale n) ≤ Real.sqrt (scale j)
    rw [← sqrt_pow_nonneg hR₀ K, ← Real.sqrt_mul (pow_nonneg hR₀ K)]
    exact Real.sqrt_le_sqrt (hHigh j hj)
  have hsTail := root_prefix_high_tail_le_of_shellOccupation hs hρ hspos hsn hsM J hJ hsHigh
  calc
    _ = ∑ j ∈ J, (s n / s j) * ε j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [rootHalfScaleWeight_eq_sqrt_ratio (hpos n) (hpos j)]
    _ ≤ ∑ j ∈ J, (s n / s j) * E := Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (hε j hj) (div_nonneg (hspos n).le (hspos j).le)
    _ = E * ∑ j ∈ J, s n / s j := by rw [← Finset.sum_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsTail hE

end NavierStokes
