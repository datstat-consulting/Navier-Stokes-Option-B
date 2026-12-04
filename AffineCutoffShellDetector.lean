import PeriodicAffineHighSourceShell

open MeasureTheory Set
open scoped ContDiff Topology

namespace NavierStokes

noncomputable def affineCutoffShellDirectionalCoefficient
    (e : Space ≃L[ℝ] Space) (ν : ℝ) (χ : Space → ℝ) (low : Space → Space) :
    (Fin 3 ⊕ Fin 3) → Space → ℝ
  | Sum.inl i => fun x => -2 * ν * fderiv ℝ χ x (e.symm (basis i))
  | Sum.inr i => fun x => -(χ x * (1 - χ x) * low x i)

noncomputable def affineCutoffShellDirection (e : Space ≃L[ℝ] Space) : (Fin 3 ⊕ Fin 3) → Space
  | Sum.inl i => e.symm (basis i)
  | Sum.inr i => basis i

noncomputable def affineCutoffShellVelocityCoefficient (e : Space ≃L[ℝ] Space) (ν : ℝ)
    (χ : Space → ℝ) (low : Space → Space) (x : Space) : ℝ :=
  χ x * fderiv ℝ χ x (low x) - ν * metricCutoffLaplacian e χ x

/-- The velocity test obtained by transferring the derivatives in the
    cutoff-shell residual to the test and its compact coefficients. -/
noncomputable def affineCutoffShellVelocityDetector
    (e : Space ≃L[ℝ] Space) (ν : ℝ) (χ : Space → ℝ) (low Ψ : Space → Space) (x : Space) : Space :=
  affineCutoffShellVelocityCoefficient e ν χ low x • Ψ x -
    ∑ i : Fin 3 ⊕ Fin 3, fderiv ℝ (fun y => affineCutoffShellDirectionalCoefficient e ν χ low i y • Ψ y) x
      (affineCutoffShellDirection e i)

theorem cutoffShell_metricLaplacian_contDiff (e : Space ≃L[ℝ] Space) {χ : Space → ℝ}
    (hχ : ContDiff ℝ ∞ χ) : ContDiff ℝ ∞ (metricCutoffLaplacian e χ) := by
  unfold metricCutoffLaplacian
  apply ContDiff.sum
  intro i _
  let d := e.symm (basis i)
  have hD : ContDiff ℝ ∞ (fun y => fderiv ℝ χ y d) :=
    (hχ.fderiv_right (by simp)).clm_apply contDiff_const
  exact (hD.fderiv_right (by simp)).clm_apply contDiff_const

theorem cutoffShell_metricLaplacian_off_support (e : Space ≃L[ℝ] Space) {χ : Space → ℝ}
    {x : Space} (hx : x ∉ tsupport χ) : metricCutoffLaplacian e χ x = 0 := by
  unfold metricCutoffLaplacian
  apply Finset.sum_eq_zero
  intro i _
  let d := e.symm (basis i)
  have hnear : χ =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hderiv : (fun y => fderiv ℝ χ y d) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
    (hnear.fderiv (𝕜 := ℝ)).mono fun y hy => by simp [hy]
  rw [hderiv.fderiv_eq (𝕜 := ℝ), (hasFDerivAt_const (x := x) (c := (0 : ℝ))).fderiv,
    ContinuousLinearMap.zero_apply]

theorem cutoffShell_compactSupport_of_zero_off {χ : Space → ℝ} (hc : HasCompactSupport χ)
    {f : Space → Space} (hzero : ∀ x ∉ tsupport χ, f x = 0) : HasCompactSupport f := by
  apply hc.of_isClosed_subset (isClosed_tsupport _)
  exact closure_minimal (fun x hx => by by_contra h; exact hx (hzero x h)) (isClosed_tsupport _)

/-- The transferred velocity detector is supported on the same transition
    region. No derivative of the uncut velocity contributes there. -/
theorem affineCutoffShellVelocityDetector_zero_of_locally_constant
    (e : Space ≃L[ℝ] Space) (ν : ℝ) {χ : Space → ℝ} {low Ψ : Space → Space}
    {x : Space} {c : ℝ} (hc : c = 0 ∨ c = 1)
    (hχ : χ =ᶠ[𝓝 x] fun _ => c) :
    affineCutoffShellVelocityDetector e ν χ low Ψ x = 0 := by
  have hnear : ∀ᶠ y in 𝓝 x, fderiv ℝ χ y = 0 :=
    (hχ.fderiv (𝕜 := ℝ)).mono fun y hy =>
      hy.trans (hasFDerivAt_const (x := y) (c := c)).fderiv
  have hfirst : fderiv ℝ χ x = 0 :=
    (hχ.fderiv_eq (𝕜 := ℝ)).trans (hasFDerivAt_const (x := x) (c := c)).fderiv
  have hlap : metricCutoffLaplacian e χ x = 0 := by
    unfold metricCutoffLaplacian
    apply Finset.sum_eq_zero
    intro i _
    let d := e.symm (basis i)
    have hzero : (fun y => fderiv ℝ χ y d) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      hnear.mono fun y hy => by
        change fderiv ℝ χ y d = 0
        rw [hy, ContinuousLinearMap.zero_apply]
    rw [hzero.fderiv_eq (𝕜 := ℝ), (hasFDerivAt_const (x := x) (c := (0 : ℝ))).fderiv,
      ContinuousLinearMap.zero_apply]
  have hterm (i : Fin 3 ⊕ Fin 3) :
      fderiv ℝ (fun y => affineCutoffShellDirectionalCoefficient e ν χ low i y • Ψ y) x = 0 := by
    have hzero : (fun y => affineCutoffShellDirectionalCoefficient e ν χ low i y • Ψ y) =ᶠ[𝓝 x] fun _ => (0 : Space) := by
      filter_upwards [hχ, hnear] with y hy hy'
      rcases i with i | i
      · simp [affineCutoffShellDirectionalCoefficient, hy']
      · rcases hc with hc | hc <;> simp [affineCutoffShellDirectionalCoefficient, hy, hc]
    exact (hzero.fderiv_eq (𝕜 := ℝ)).trans (hasFDerivAt_const (x := x) (c := (0 : Space))).fderiv
  simp [affineCutoffShellVelocityDetector, affineCutoffShellVelocityCoefficient, hfirst, hlap, hterm]

set_option maxHeartbeats 2500000 in
/-- The transferred detector is continuous and supported on the cutoff. -/
theorem shellDetector_continuous_compact_support
    (e : Space ≃L[ℝ] Space) (ν : ℝ) {χ : Space → ℝ} {low Ψ : Space → Space}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hlow : ContDiff ℝ 1 low) (hΨ : ContDiff ℝ 1 Ψ) :
    let Φ := affineCutoffShellVelocityDetector e ν χ low Ψ
    Continuous Φ ∧ HasCompactSupport Φ ∧ tsupport Φ ⊆ tsupport χ := by
  intro Φ
  let a := affineCutoffShellVelocityCoefficient e ν χ low
  let b := affineCutoffShellDirectionalCoefficient e ν χ low
  have hgradSmooth : ContDiff ℝ ∞ (fderiv ℝ χ) := hχ.fderiv_right (by simp)
  have hgrad : ContDiff ℝ 1 (fderiv ℝ χ) := hgradSmooth.of_le (by simp)
  have hχ₁ : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  have ha : Continuous a :=
    (hχ.continuous.mul (hgrad.continuous.clm_apply hlow.continuous)).sub
      ((cutoffShell_metricLaplacian_contDiff e hχ).continuous.const_mul ν)
  have hb (i : Fin 3 ⊕ Fin 3) : ContDiff ℝ 1 (b i) := by
    rcases i with i | i
    · exact (contDiff_const (c := -2 * ν)).mul (hgrad.clm_apply (contDiff_const (c := e.symm (basis i))))
    · exact ((hχ₁.mul (contDiff_const.sub hχ₁)).mul ((contDiff_apply ℝ ℝ i).comp hlow)).neg
  have hΦ : Continuous Φ := (ha.smul hΨ.continuous).sub (continuous_finset_sum _ (fun i _ =>
    (((hb i).smul hΨ).continuous_fderiv one_ne_zero).clm_apply continuous_const))
  have hsup : tsupport Φ ⊆ tsupport χ := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra hn
    have hnear : χ =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hn] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    exact hx (affineCutoffShellVelocityDetector_zero_of_locally_constant e ν (Or.inl rfl) hnear)
  exact ⟨hΦ, hc.of_isClosed_subset (isClosed_tsupport _) hsup, hsup⟩

end NavierStokes

