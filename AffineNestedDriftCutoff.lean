import PeriodicAffineLowCutoffMomentum
import AffineCutoffShellDetector
import PeriodicLowCutoffStoppedDrift

open Filter Set
open scoped ContDiff Topology SchwartzMap

namespace NavierStokes

/-- The shell residual when the state and the Taylor drift use separate
    cutoffs. The change of drift support stays in the last term. -/
noncomputable def affineLowFrequencyCutoffResidualWithDriftCutoff
    (e : Space ≃L[ℝ] Space) (ν σ : ℝ) (χ ζ : Space → ℝ)
    (W : Velocity) (P : Pressure) (low : Space → Space) (z : Spacetime) : Space :=
  let V : Velocity := fun q => χ q.1 • W q
  fderiv ℝ χ z.1 (low z.1) • W z -
    ν • affineDiffusionCutoffError e χ W z +
    (σ * P z) • (fun i => fderiv ℝ χ z.1 (basis i)) -
    spatialFDeriv V z ((1 - ζ z.1) • low z.1)

theorem affineLowFrequencyCutoffResidualWithDriftCutoff_same
    (e : Space ≃L[ℝ] Space) (ν σ : ℝ) (χ : Space → ℝ)
    (W : Velocity) (P : Pressure) (low : Space → Space) (z : Spacetime) :
    affineLowFrequencyCutoffResidualWithDriftCutoff e ν σ χ χ W P low z =
      affineLowFrequencyCutoffResidual e ν σ χ W P low z := rfl

/-- Changing the drift cutoff subtracts the same transport from the
    generator and adds it to the shell. All other force terms agree. -/
theorem affineLowFrequencyCutoff_transport_add_shell_eq_of_driftCutoff
    (e : Space ≃L[ℝ] Space) (ν σ : ℝ) (χ ζ : Space → ℝ)
    (W : Velocity) (P : Pressure) (low : Space → Space) (z : Spacetime) :
    let V : Velocity := fun q => χ q.1 • W q
    (-spatialFDeriv V z (χ z.1 • low z.1)) + affineLowFrequencyCutoffResidual e ν σ χ W P low z =
      (-spatialFDeriv V z (ζ z.1 • low z.1)) + affineLowFrequencyCutoffResidualWithDriftCutoff e ν σ χ ζ W P low z := by
  intro V
  unfold affineLowFrequencyCutoffResidual affineLowFrequencyCutoffResidualWithDriftCutoff
  simp only [spatialFDeriv, map_smul]
  module

private theorem fderiv_cutoff_velocity_off_support
    (χ : Space → ℝ) (W : Velocity) (z : Spacetime) (hx : z.1 ∉ tsupport χ) :
    fderiv ℝ (fun x => χ x • W (x, z.2)) z.1 = 0 := by
  have hzero : (fun x => χ x • W (x, z.2)) =ᶠ[𝓝 z.1] fun _ => (0 : Space) := by
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx] with x hχ
    rw [image_eq_zero_of_notMem_tsupport hχ, zero_smul]
  exact (hzero.fderiv_eq (𝕜 := ℝ)).trans (hasFDerivAt_const (x := z.1) (c := (0 : Space))).fderiv

/-- The transport part of the shell uses only the derivative of the
    state cutoff when the drift cutoff equals one on its support. -/
theorem affineLowFrequencyCutoffResidualWithDriftCutoff_eq_of_plateau
    (e : Space ≃L[ℝ] Space) (ν σ : ℝ) (χ ζ : Space → ℝ)
    (W : Velocity) (P : Pressure) (low : Space → Space) (z : Spacetime)
    (hζ : ∀ x ∈ tsupport χ, ζ x = 1) :
    affineLowFrequencyCutoffResidualWithDriftCutoff e ν σ χ ζ W P low z =
      fderiv ℝ χ z.1 (low z.1) • W z - ν • affineDiffusionCutoffError e χ W z +
        (σ * P z) • (fun i => fderiv ℝ χ z.1 (basis i)) := by
  unfold affineLowFrequencyCutoffResidualWithDriftCutoff
  dsimp only
  suffices spatialFDeriv (fun q => χ q.1 • W q) z ((1 - ζ z.1) • low z.1) = 0 by rw [this, sub_zero]
  by_cases hx : z.1 ∈ tsupport χ
  · rw [hζ z.1 hx, sub_self, zero_smul, spatialFDeriv, map_zero]
  · rw [spatialFDeriv, fderiv_cutoff_velocity_off_support χ W z hx, ContinuousLinearMap.zero_apply]

theorem affineLowFrequencyCutoffResidualWithDriftCutoff_zero_off_support
    (e : Space ≃L[ℝ] Space) (ν σ : ℝ) (χ ζ : Space → ℝ)
    (W : Velocity) (P : Pressure) (low : Space → Space) (z : Spacetime)
    (hx : z.1 ∉ tsupport χ) :
    affineLowFrequencyCutoffResidualWithDriftCutoff e ν σ χ ζ W P low z = 0 := by
  have hχ : fderiv ℝ χ z.1 = 0 := fderiv_of_notMem_tsupport ℝ hx
  have hLap : metricCutoffLaplacian e χ z.1 = 0 := cutoffShell_metricLaplacian_off_support e hx
  simp only [affineLowFrequencyCutoffResidualWithDriftCutoff, affineDiffusionCutoffError, hLap,
    hχ, ContinuousLinearMap.zero_apply, zero_smul, Finset.sum_const_zero, smul_zero, add_zero, sub_zero,
    spatialFDeriv, fderiv_cutoff_velocity_off_support χ W z hx]
  change (0 : Space) + (σ * P z) • (0 : Space) = 0
  simp only [smul_zero, add_zero]

local notation "V" => EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxHeartbeats 2300000 in
/-- The drift divergence is exactly the derivative of its own cutoff
    applied to the uncut Taylor remainder. -/
theorem SolvesOn.periodicLowCutoffTaylorCoefficients_divergence_eq
    {T ν t M : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ht : t ∈ Ico 0 T)
    (scale : ℝˣ) (F : Space ≃L[ℝ] Space) (center : Space)
    (ζ : V → ℝ) (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ) (y : V) :
    let low := parabolicAffineRemainderDrift scale F
      (periodicLowFrequencyVelocity M (fun z => u (z, t))) center
    schwartzDriftDivergence (periodicLowCutoffTaylorCoefficients ζ hζ hζc scale M F center
      (fun z => u (z, t))) y =
        ∑ i : Fin 3, (chart.symm (low (chart y))) i *
          fderiv ℝ ζ y (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
  intro low
  let w (z : Space) := u (z, t)
  let U := periodicLowFrequencyVelocity M w
  let S := annularCutoffModes M
  let θ := periodicLowParameters S scale F center (velocityFourierCoeff w)
  let r (y : V) := affineTaylorDrift (periodicLowVelocityFromParameters S) (θ, y)
  have hrsmooth : ContDiff ℝ ∞ r :=
    (smooth_affineTaylorDrift (smooth_periodicLowVelocityFromParameters S)).comp
      (contDiff_const.prodMk contDiff_id)
  have hr : r = fun y => chart.symm (low (chart y)) := by
    funext y
    exact affineTaylorDrift_periodicLowParameters_eq scale M F center w y
  have hv : Differentiable ℝ low :=
    (contDiff_parabolicAffineRemainderDrift scale F
      ((smooth_periodicLowFrequencyVelocity M w).of_le (by simp)) center).differentiable one_ne_zero
  have hdiv (y : V) : ∑ i : Fin 3,
      fderiv ℝ (fun z => r z i) y (EuclideanSpace.basisFun (Fin 3) ℝ i) = 0 := by
    rw [hr, euclidean_chart_divergence_eq hv]
    exact spatialDivergence_parabolicAffineRemainderDrift scale F
      ((smooth_periodicLowFrequencyVelocity M w).differentiable (by simp))
      (hu.periodicLowFrequencyVelocity_divergence_zero ht) center (chart y)
  change schwartzDriftDivergence (schwartzCutoffDrift ζ hζ hζc r hrsmooth) y = _
  rw [schwartzCutoffDrift_divergence_of_divergence_free ζ hζ hζc r hrsmooth hdiv y, hr]

#print axioms affineLowFrequencyCutoff_transport_add_shell_eq_of_driftCutoff
#print axioms affineLowFrequencyCutoffResidualWithDriftCutoff_eq_of_plateau
#print axioms affineLowFrequencyCutoffResidualWithDriftCutoff_zero_off_support
#print axioms SolvesOn.periodicLowCutoffTaylorCoefficients_divergence_eq

end NavierStokes
