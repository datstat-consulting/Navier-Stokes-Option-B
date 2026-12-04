import RootResidualExhaustion
import RootChartDepth

open Filter
open scoped Topology

namespace NavierStokes

/-- One sequence of terminal depths works on every fixed cylinder. The
    terminal decay can be any function vanishing with the relative scale,
    and the interior only needs the summable stage tolerances. -/
theorem exists_diagonal_rootResidual_convergence_of_boundary_decay
    {F : ℕ → Type*} [∀ c, NormedAddCommGroup (F c)]
    {scale ε : ℕ → ℝ} {root : ℕ → ℕ}
    (hscale : Tendsto scale atTop atTop) (hpositive : ∀ j, 0 < scale j)
    (hε : ∀ j, 0 ≤ ε j) (hεsum : Summable ε)
    (hroot : StrictMono root)
    (J : ℕ → ℕ → Finset ℕ) (hJ : ∀ k N j, j ∈ J k N → root k ≤ j)
    (residual boundary registry : ∀ c : ℕ, ℕ → ℕ → F c)
    (subthreshold : ∀ c : ℕ, ℕ → ℕ → ℕ → F c)
    (C₁ C₃ : ℕ → ℝ) (hC₁ : ∀ c, 0 ≤ C₁ c)
    (decay : ℕ → ℝ → ℝ) (hdecay : ∀ c, Tendsto (decay c) atTop (𝓝 0))
    (hdecomp : ∀ c k N, root k ≤ N →
      residual c k N = (∑ j ∈ J k N, subthreshold c k N j) + boundary c k N + registry c k N)
    (hsub : ∀ c k N j, root k ≤ N → j ∈ J k N →
      ‖subthreshold c k N j‖ ≤ C₁ c * ε j)
    (hboundary : ∀ c k N, root k ≤ N →
      ‖boundary c k N‖ ≤ decay c (scale N / scale (root k)))
    (hregistry : ∀ c k N, root k ≤ N → c ≤ N →
      ‖registry c k N‖ ≤ C₃ c * (1 / 2 : ℝ) ^ N) :
    ∃ terminal : ℕ → ℕ, StrictMono terminal ∧
      (∀ k, root k ≤ terminal k) ∧ Tendsto (fun k => scale (terminal k) / scale (root k)) atTop atTop ∧
      ∀ c, Tendsto (fun k => residual c k (terminal k)) atTop (𝓝 0) := by
  obtain ⟨terminal, hmono, hdepth, hstage, hratio⟩ :=
    exists_root_terminal_depths hscale hpositive root id
  refine ⟨terminal, hmono, hdepth, hratio, fun c => ?_⟩
  have hbound : ∀ᶠ k in atTop, ‖registry c k (terminal k)‖ ≤ C₃ c * (1 / 2 : ℝ) ^ terminal k := by
    filter_upwards [eventually_ge_atTop c] with k hk
    exact hregistry c k (terminal k) (hdepth k) (hk.trans (hstage k))
  have hpow : Tendsto (fun k => C₃ c * (1 / 2 : ℝ) ^ terminal k) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) < 1)).comp hmono.tendsto_atTop
    simpa only [mul_zero] using h.const_mul (C₃ c)
  have hreg : Tendsto (fun k => registry c k (terminal k)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow
        (Eventually.of_forall fun _ => norm_nonneg _) hbound)
  have hbdry : Tendsto (fun k => boundary c k (terminal k)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ((hdecay c).comp hratio)
      (fun k => norm_nonneg _) (fun k => hboundary c k (terminal k) (hdepth k))
  exact tendsto_rootResidual_of_prefix_with_tolerance_tail (hC₁ c) hε hεsum
    hroot.tendsto_atTop (fun k => J k (terminal k)) (fun k => hJ k (terminal k))
    (fun k => residual c k (terminal k)) (fun k => boundary c k (terminal k))
    (fun k => registry c k (terminal k)) (fun k => subthreshold c k (terminal k))
    (fun k => hdecomp c k _ (hdepth k)) (fun k j => hsub c k _ j (hdepth k)) hbdry hreg

/-- The diagonal exhaustion with the homogeneous power bounds on both
    the interior and the terminal boundary. -/
theorem exists_diagonal_rootResidual_convergence
    {F : ℕ → Type*} [∀ c, NormedAddCommGroup (F c)]
    {scale ε : ℕ → ℝ} {root : ℕ → ℕ} {η : ℝ}
    (hscale : Tendsto scale atTop atTop) (hpositive : ∀ j, 0 < scale j) (hη : 0 ≤ η)
    (hε : ∀ j, 0 ≤ ε j) (hεsum : Summable ε)
    (hroot : StrictMono root) (hminimum : ∀ k, FutureMinimum scale (root k))
    (J : ℕ → ℕ → Finset ℕ) (hJ : ∀ k N j, j ∈ J k N → root k ≤ j)
    (residual boundary registry : ∀ c : ℕ, ℕ → ℕ → F c)
    (subthreshold : ∀ c : ℕ, ℕ → ℕ → ℕ → F c)
    (C₁ C₂ C₃ : ℕ → ℝ) (hC₁ : ∀ c, 0 ≤ C₁ c)
    (hdecomp : ∀ c k N, root k ≤ N →
      residual c k N = (∑ j ∈ J k N, subthreshold c k N j) + boundary c k N + registry c k N)
    (hsub : ∀ c k N j, root k ≤ N → j ∈ J k N →
      ‖subthreshold c k N j‖ ≤ C₁ c * ((scale j / scale (root k)) ^ (-1 - η) * ε j))
    (hboundary : ∀ c k N, root k ≤ N →
      ‖boundary c k N‖ ≤ C₂ c * (scale N / scale (root k)) ^ (-1 - η))
    (hregistry : ∀ c k N, root k ≤ N → c ≤ N →
      ‖registry c k N‖ ≤ C₃ c * (1 / 2 : ℝ) ^ N) :
    ∃ terminal : ℕ → ℕ, StrictMono terminal ∧
      (∀ k, root k ≤ terminal k) ∧ Tendsto (fun k => scale (terminal k) / scale (root k)) atTop atTop ∧
      ∀ c, Tendsto (fun k => residual c k (terminal k)) atTop (𝓝 0) := by
  have hη' : 0 < 1 + η := by linarith
  have hp : Tendsto (fun q : ℝ => q ^ (-1 - η)) atTop (𝓝 0) := by
    apply (tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop hη')).congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with q hq
    rw [show -1 - η = -(1 + η) by ring, Real.rpow_neg hq]
    rfl
  let decay (c : ℕ) (q : ℝ) := C₂ c * q ^ (-1 - η)
  have hdecay (c : ℕ) : Tendsto (decay c) atTop (𝓝 0) := by
    simpa only [decay, mul_zero] using hp.const_mul (C₂ c)
  refine exists_diagonal_rootResidual_convergence_of_boundary_decay hscale hpositive hε hεsum hroot
    J hJ residual boundary registry subthreshold C₁ C₃ hC₁ decay hdecay hdecomp ?_ hboundary hregistry
  intro c k N j hN hj
  have hq : 1 ≤ scale j / scale (root k) :=
    (one_le_div (hpositive (root k))).mpr (hminimum k j (hJ k N j hj))
  exact (hsub c k N j hN hj).trans (mul_le_mul_of_nonneg_left
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (rootResidual_weight_le_one hq hη) (hε j)) (hC₁ c))

end NavierStokes
