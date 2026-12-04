import BranchLedger
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter
open scoped Topology

namespace NavierStokes

/-- The reciprocal-scale factor in a root chart is at most one, even
    after including the extra decay from the negative Sobolev order. -/
theorem rootResidual_weight_le_one {q η : ℝ} (hq : 1 ≤ q) (hη : 0 ≤ η) :
    q ^ (-1 - η) ≤ 1 := by
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  rw [show -1 - η = -(1 + η) by ring, Real.rpow_neg hq₀.le]
  apply inv_le_one_of_one_le₀
  calc
    1 = (1 : ℝ) ^ (1 + η) := (Real.one_rpow _).symm
    _ ≤ q ^ (1 + η) := Real.rpow_le_rpow zero_le_one hq (by linarith)

private theorem sum_tolerances_le_tail {ε : ℕ → ℝ} {n : ℕ}
    (hε : ∀ j, 0 ≤ ε j) (hεsum : Summable ε)
    (J : Finset ℕ) (hJ : ∀ j ∈ J, n ≤ j) :
    (∑ j ∈ J, ε j) ≤ ∑' j, ε (j + n) := by
  classical
  let shift : ℕ ↪ ℕ := ⟨fun j => j + n, fun j k hjk => Nat.add_right_cancel hjk⟩
  let I := J.image (fun j => j - n)
  have hmap : I.map shift = J := by
    ext j
    constructor
    · intro hj
      obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hj
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hk
      change l - n + n ∈ J
      simpa only [Nat.sub_add_cancel (hJ l hl)] using hl
    · intro hj
      exact Finset.mem_map.mpr ⟨j - n, Finset.mem_image_of_mem _ hj,
        Nat.sub_add_cancel (hJ j hj)⟩
  rw [← hmap, Finset.sum_map]
  exact ((summable_nat_add_iff n).mpr hεsum).sum_le_tsum I (fun j _ => hε (j + n))

/-- Pulling a finite prefix of subthreshold residuals to a future-minimum
    root consumes at most the full tail of the summable tolerances. -/
theorem rootResidual_prefix_le_tolerance_tail {scale ε : ℕ → ℝ} {η : ℝ} {n : ℕ}
    (hscale : ∀ j, 0 < scale j) (hη : 0 ≤ η) (hminimum : FutureMinimum scale n)
    (hε : ∀ j, 0 ≤ ε j) (hεsum : Summable ε)
    (J : Finset ℕ) (hJ : ∀ j ∈ J, n ≤ j) :
    (∑ j ∈ J, (scale j / scale n) ^ (-1 - η) * ε j) ≤ ∑' j, ε (j + n) := by
  refine (Finset.sum_le_sum fun j hj => ?_).trans (sum_tolerances_le_tail hε hεsum J hJ)
  have hq : 1 ≤ scale j / scale n := (one_le_div (hscale n)).mpr (hminimum j (hJ j hj))
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (rootResidual_weight_le_one hq hη) (hε j)

/-- Summable stage tolerances suffice for the interior of every finite
    prefix. The boundary and registry tail converge independently. -/
theorem tendsto_rootResidual_of_prefix_with_tolerance_tail
    {F : Type*} [NormedAddCommGroup F]
    {ε : ℕ → ℝ} {root : ℕ → ℕ} {C₁ : ℝ}
    (hC₁ : 0 ≤ C₁) (hε : ∀ j, 0 ≤ ε j) (hεsum : Summable ε)
    (hroot : Tendsto root atTop atTop)
    (J : ℕ → Finset ℕ) (hJ : ∀ k j, j ∈ J k → root k ≤ j)
    (residual boundary registry : ℕ → F) (subthreshold : ℕ → ℕ → F)
    (hdecomp : ∀ k, residual k = (∑ j ∈ J k, subthreshold k j) + boundary k + registry k)
    (hsub : ∀ k j, j ∈ J k → ‖subthreshold k j‖ ≤ C₁ * ε j)
    (hboundary : Tendsto boundary atTop (𝓝 0))
    (hregistry : Tendsto registry atTop (𝓝 0)) :
    Tendsto residual atTop (𝓝 0) := by
  let tail (k : ℕ) := ∑' j, ε (j + root k)
  have htail : Tendsto tail atTop (𝓝 0) := (tendsto_sum_nat_add ε).comp hroot
  have hboundaryNorm : Tendsto (fun k => ‖boundary k‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hboundary.norm
  have hregNorm : Tendsto (fun k => ‖registry k‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hregistry.norm
  have hlimit : Tendsto (fun k => C₁ * tail k + ‖boundary k‖ + ‖registry k‖)
      atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using ((htail.const_mul C₁).add hboundaryNorm).add hregNorm
  have hbound (k : ℕ) : ‖residual k‖ ≤ C₁ * tail k + ‖boundary k‖ + ‖registry k‖ := by
    have htailBound : ∑ j ∈ J k, ε j ≤ tail k := sum_tolerances_le_tail hε hεsum (J k) (hJ k)
    have hsum : ‖∑ j ∈ J k, subthreshold k j‖ ≤ C₁ * tail k := by
      calc
        _ ≤ ∑ j ∈ J k, ‖subthreshold k j‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ J k, C₁ * ε j := Finset.sum_le_sum (hsub k)
        _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left htailBound hC₁
    rw [hdecomp k]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add hsum le_rfl)) le_rfl)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlimit
      (fun k => norm_nonneg _) hbound)

/-- The weighted interior estimate at a future-minimum root implies the
    same exhaustion with any vanishing terminal boundary estimate. -/
theorem tendsto_rootResidual_of_prefix_with_vanishing_boundary
    {F : Type*} [NormedAddCommGroup F]
    {scale ε : ℕ → ℝ} {root : ℕ → ℕ} {η C₁ : ℝ}
    (hscale : ∀ j, 0 < scale j) (hη : 0 ≤ η) (hC₁ : 0 ≤ C₁)
    (hε : ∀ j, 0 ≤ ε j) (hεsum : Summable ε)
    (hroot : Tendsto root atTop atTop) (hminimum : ∀ k, FutureMinimum scale (root k))
    (J : ℕ → Finset ℕ) (hJ : ∀ k j, j ∈ J k → root k ≤ j)
    (residual boundary registry : ℕ → F) (subthreshold : ℕ → ℕ → F)
    (hdecomp : ∀ k, residual k = (∑ j ∈ J k, subthreshold k j) + boundary k + registry k)
    (hsub : ∀ k j, j ∈ J k →
      ‖subthreshold k j‖ ≤ C₁ * ((scale j / scale (root k)) ^ (-1 - η) * ε j))
    (hboundary : Tendsto boundary atTop (𝓝 0))
    (hregistry : Tendsto registry atTop (𝓝 0)) :
    Tendsto residual atTop (𝓝 0) := by
  refine tendsto_rootResidual_of_prefix_with_tolerance_tail hC₁ hε hεsum hroot J hJ
    residual boundary registry subthreshold hdecomp ?_ hboundary hregistry
  intro k j hj
  have hq : 1 ≤ scale j / scale (root k) :=
    (one_le_div (hscale (root k))).mpr (hminimum k j (hJ k j hj))
  exact (hsub k j hj).trans (mul_le_mul_of_nonneg_left
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (rootResidual_weight_le_one hq hη) (hε j)) hC₁)

/-- Residual exhaustion when the terminal boundary has the homogeneous
    single-power estimate from parabolic force scaling. -/
theorem tendsto_rootResidual_of_scaled_prefix
    {F : Type*} [NormedAddCommGroup F]
    {scale ε : ℕ → ℝ} {root terminal : ℕ → ℕ} {η C₁ C₂ : ℝ}
    (hscale : ∀ j, 0 < scale j) (hη : 0 ≤ η) (hC₁ : 0 ≤ C₁)
    (hε : ∀ j, 0 ≤ ε j) (hεsum : Summable ε)
    (hroot : Tendsto root atTop atTop) (hminimum : ∀ k, FutureMinimum scale (root k))
    (hterminal : Tendsto (fun k => scale (terminal k) / scale (root k)) atTop atTop)
    (J : ℕ → Finset ℕ) (hJ : ∀ k j, j ∈ J k → root k ≤ j)
    (residual boundary registry : ℕ → F) (subthreshold : ℕ → ℕ → F)
    (hdecomp : ∀ k, residual k = (∑ j ∈ J k, subthreshold k j) + boundary k + registry k)
    (hsub : ∀ k j, j ∈ J k →
      ‖subthreshold k j‖ ≤ C₁ * ((scale j / scale (root k)) ^ (-1 - η) * ε j))
    (hboundary : ∀ k, ‖boundary k‖ ≤ C₂ * (scale (terminal k) / scale (root k)) ^ (-1 - η))
    (hregistry : Tendsto registry atTop (𝓝 0)) :
    Tendsto residual atTop (𝓝 0) := by
  let ratio (k : ℕ) := scale (terminal k) / scale (root k)
  have hη' : 0 < 1 + η := by linarith
  have hratio₀ (k : ℕ) : 0 ≤ ratio k := div_nonneg (hscale _).le (hscale _).le
  have hratio : Tendsto (fun k => ratio k ^ (-1 - η)) atTop (𝓝 0) := by
    have hpow := (tendsto_rpow_atTop hη').comp hterminal
    have hinv := tendsto_inv_atTop_zero.comp hpow
    simpa only [show -1 - η = -(1 + η) by ring,
      funext (fun k => Real.rpow_neg (hratio₀ k) (1 + η))] using hinv
  have hboundaryLim : Tendsto boundary atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun k => norm_nonneg _) hboundary
    simpa only [mul_zero] using hratio.const_mul C₂
  exact tendsto_rootResidual_of_prefix_with_vanishing_boundary hscale hη hC₁ hε hεsum hroot hminimum
    J hJ residual boundary registry subthreshold hdecomp hsub hboundaryLim hregistry

end NavierStokes
