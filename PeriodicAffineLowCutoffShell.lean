import PeriodicAffineLowCutoffMomentum

open Filter Set
open scoped ContDiff Topology

namespace NavierStokes

/-- The complete low-drift cutoff residual vanishes where the cutoff is
    locally constant at either its interior or exterior value. -/
theorem affineLowFrequencyCutoffResidual_zero_of_locally_constant
    {χ : Space → ℝ} {W : Velocity} {P : Pressure} (low : Space → Space)
    (e : Space ≃L[ℝ] Space) (ν σ : ℝ) (z : Spacetime)
    (hW : DifferentiableAt ℝ (fun y => W (y, z.2)) z.1)
    {c : ℝ} (hc : c = 0 ∨ c = 1) (hconst : χ =ᶠ[𝓝 z.1] fun _ => c) :
    affineLowFrequencyCutoffResidual e ν σ χ W P low z = 0 := by
  have hχ : DifferentiableAt ℝ χ z.1 :=
    ((hasFDerivAt_const (x := z.1) (c := c)).congr_of_eventuallyEq hconst).differentiableAt
  have hfirst : fderiv ℝ χ z.1 = 0 :=
    (hconst.fderiv_eq (𝕜 := ℝ)).trans (hasFDerivAt_const (x := z.1) (c := c)).fderiv
  have hnear : ∀ᶠ x in 𝓝 z.1, fderiv ℝ χ x = 0 :=
    (hconst.fderiv (𝕜 := ℝ)).mono fun x hx =>
      hx.trans (hasFDerivAt_const (x := x) (c := c)).fderiv
  have hsecond : metricCutoffLaplacian e χ z.1 = 0 := by
    unfold metricCutoffLaplacian
    refine Finset.sum_eq_zero fun i _ => ?_
    have hdir : (fun x => (fderiv ℝ χ x) (e.symm (basis i))) =ᶠ[𝓝 z.1] fun _ => (0 : ℝ) :=
      hnear.mono fun x hx => by simp [hx]
    rw [hdir.fderiv_eq (𝕜 := ℝ), (hasFDerivAt_const (x := z.1) (c := (0 : ℝ))).fderiv,
      ContinuousLinearMap.zero_apply]
  have hval : χ z.1 = 0 ∨ χ z.1 = 1 := hconst.eq_of_nhds.symm ▸ hc
  unfold affineLowFrequencyCutoffResidual
  dsimp only
  rw [spatialFDeriv_cutoff hχ hW]
  have hgrad : (fun i => fderiv ℝ χ z.1 (basis i)) = (0 : Space) := by
    ext i
    simp [hfirst]
  rw [hgrad]
  rcases hval with hval | hval <;>
    simp [affineDiffusionCutoffError, hfirst, hsecond, hval]

/-- For a standard radial cutoff, the low-drift residual is confined to
    the transition shell. -/
theorem affineLowFrequencyCutoffResidual_scaledCutoff_zero_off_shell
    {χ : Space → ℝ} {W : Velocity} {P : Pressure} (low : Space → Space)
    (e : Space ≃L[ℝ] Space) (ν σ : ℝ) (z : Spacetime) {R : ℝ} (hR : 0 < R)
    (hW : DifferentiableAt ℝ (fun y => W (y, z.2)) z.1)
    (hin : ∀ x, ‖x‖ < 1 → χ x = 1) (hout : ∀ x, 2 < ‖x‖ → χ x = 0)
    (hz : ‖z.1‖ < R ∨ 2 * R < ‖z.1‖) :
    affineLowFrequencyCutoffResidual e ν σ (scaledCutoff R χ) W P low z = 0 := by
  have hnorm (x : Space) : ‖R⁻¹ • x‖ = ‖x‖ / R := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), div_eq_mul_inv, mul_comm]
  rcases hz with hz | hz
  · apply affineLowFrequencyCutoffResidual_zero_of_locally_constant low e ν σ z hW (c := 1) (Or.inr rfl)
    have hnear : ∀ᶠ x in 𝓝 z.1, ‖x‖ < R := (isOpen_lt continuous_norm continuous_const).mem_nhds hz
    exact hnear.mono fun x hx => hin _ (by rw [hnorm, div_lt_iff₀ hR, one_mul]; exact hx)
  · apply affineLowFrequencyCutoffResidual_zero_of_locally_constant low e ν σ z hW (c := 0) (Or.inl rfl)
    have hnear : ∀ᶠ x in 𝓝 z.1, 2 * R < ‖x‖ := (isOpen_lt continuous_const continuous_norm).mem_nhds hz
    exact hnear.mono fun x hx => hout _ (by rw [hnorm, lt_div_iff₀ hR]; exact hx)

end NavierStokes
