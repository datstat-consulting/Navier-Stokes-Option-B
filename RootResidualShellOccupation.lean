import RootResidualExhaustion

open Filter Set
open scoped Topology

namespace NavierStokes

private theorem rpow_mul_shellScale {R a : ℝ} (hR : 0 ≤ R) (ha : 0 ≤ a) (s : ℝ) (k : ℕ) :
    (R ^ s) ^ k * a ^ s = (R ^ k * a) ^ s := by
  rw [Real.mul_rpow (pow_nonneg hR k) ha]
  congr 1
  rw [← Real.rpow_natCast (R ^ s) k, ← Real.rpow_mul hR, mul_comm s,
    Real.rpow_mul hR, Real.rpow_natCast]

private theorem relativeShell_rpow_scale {scale : ℕ → ℝ} {R s : ℝ} {n k : ℕ}
    (hR : 0 ≤ R) (hs : 0 < s) (hpos : ∀ j, 0 ≤ scale j) :
    RelativeShell (fun j => scale j ^ s) (R ^ s) n k = RelativeShell scale R n k := by
  have hle {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : x ^ s ≤ y ^ s ↔ x ≤ y :=
    ⟨fun h => le_of_not_gt fun hlt => (Real.rpow_lt_rpow hy hlt hs).not_ge h,
      fun h => Real.rpow_le_rpow hx h hs.le⟩
  have hlt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : x ^ s < y ^ s ↔ x < y := by
    rw [← not_le, hle hy hx, not_le]
  ext j
  change (n ≤ j ∧ (R ^ s) ^ k * scale n ^ s ≤ scale j ^ s ∧ scale j ^ s < (R ^ s) ^ (k + 1) * scale n ^ s) ↔
    n ≤ j ∧ R ^ k * scale n ≤ scale j ∧ scale j < R ^ (k + 1) * scale n
  rw [rpow_mul_shellScale hR (hpos n), rpow_mul_shellScale hR (hpos n),
    hle (mul_nonneg (pow_nonneg hR k) (hpos n)) (hpos j),
    hlt (hpos j) (mul_nonneg (pow_nonneg hR (k + 1)) (hpos n))]

set_option maxHeartbeats 950000 in
/-- A bounded occupation of relative shells gives the geometric high-shell
    norm tail for child residuals pulled back at parabolic order `s`.
    The bound is uniform over finite prefixes and over the root. -/
theorem rootResidual_prefix_high_le_of_shellOccupation
    {scale ε : ℕ → ℝ} {R E s : ℝ} {n M K : ℕ}
    (hscale : Tendsto scale atTop atTop) (hR : 1 < R) (hs : 0 < s) (hpos : ∀ j, 0 < scale j)
    (hn : FutureMinimum scale n) (hM : ∀ k, shellOccupation scale R n k ≤ M) (hE : 0 ≤ E)
    (J : Finset ℕ) (hJ : ∀ j ∈ J, n ≤ j) (hHigh : ∀ j ∈ J, R ^ K * scale n ≤ scale j)
    (hε : ∀ j ∈ J, ε j ≤ E) :
    (∑ j ∈ J, (scale j / scale n) ^ (-s) * ε j) ≤
      E * (((M : ℝ) / (1 - (R ^ s)⁻¹)) * ((R ^ s)⁻¹) ^ K) := by
  let scaleₛ (j : ℕ) := scale j ^ s
  let Rₛ := R ^ s
  have hR₀ : 0 ≤ R := zero_le_one.trans hR.le
  have hRₛ : 1 < Rₛ := by simpa only [Real.one_rpow] using Real.rpow_lt_rpow zero_le_one hR hs
  have hscaleₛ : Tendsto scaleₛ atTop atTop := (tendsto_rpow_atTop hs).comp hscale
  have hposₛ (j : ℕ) : 0 < scaleₛ j := Real.rpow_pos_of_pos (hpos j) _
  have hnₛ : FutureMinimum scaleₛ n := fun j hj => Real.rpow_le_rpow (hpos n).le (hn j hj) hs.le
  have hMₛ (k : ℕ) : shellOccupation scaleₛ Rₛ n k ≤ M := by
    unfold shellOccupation
    rw [relativeShell_rpow_scale hR₀ hs (fun j => (hpos j).le)]
    exact hM k
  have hHighₛ (j : ℕ) (hj : j ∈ J) : Rₛ ^ K * scaleₛ n ≤ scaleₛ j := by
    change (R ^ s) ^ K * scale n ^ s ≤ scale j ^ s
    rw [rpow_mul_shellScale hR₀ (hpos n).le]
    exact Real.rpow_le_rpow (mul_nonneg (pow_nonneg hR₀ _) (hpos n).le) (hHigh j hj) hs.le
  have hTail := root_prefix_high_tail_le_of_shellOccupation hscaleₛ hRₛ hposₛ hnₛ hMₛ J hJ hHighₛ
  calc
    _ = ∑ j ∈ J, (scaleₛ n / scaleₛ j) * ε j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Real.rpow_neg (div_nonneg (hpos j).le (hpos n).le), Real.div_rpow (hpos j).le (hpos n).le, inv_div]
    _ ≤ ∑ j ∈ J, (scaleₛ n / scaleₛ j) * E := Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (hε j hj) (div_nonneg (hposₛ n).le (hposₛ j).le)
    _ = E * ∑ j ∈ J, scaleₛ n / scaleₛ j := by rw [← Finset.sum_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hTail hE

#print axioms rootResidual_prefix_high_le_of_shellOccupation

end NavierStokes
