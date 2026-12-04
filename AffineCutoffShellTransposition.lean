import AffineCutoffShellAlgebra
import AffineDirectionalShellWork

open MeasureTheory Set
open scoped ContDiff Topology

namespace NavierStokes

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2800000 in
/-- Exact shell transposition on a fixed time slice. It leaves one linear
    test of the uncut velocity and one scalar pressure-shell pairing. -/
theorem integral_affineCutoffShell_work_eq_velocityDetector_add_pressure
    (ν σ t : ℝ) (e : Space ≃L[ℝ] Space) {χ : Space → ℝ} {low Ψ : Space → Space}
    {W : Velocity} {p : Pressure} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hlow : ContDiff ℝ 1 low) (hΨ : ContDiff ℝ 1 Ψ)
    (hW : ContDiff ℝ 1 (fun x => W (x, t))) (hp : Continuous (fun x => p (x, t))) :
    (∫ x, dotVelocity (Ψ x) (affineLowFrequencyCutoffResidual e ν σ χ W p low (x, t))) =
      (∫ x, dotVelocity (affineCutoffShellVelocityDetector e ν χ low Ψ x) (W (x, t))) +
        ∫ x, dotVelocity (Ψ x) ((σ * p (x, t)) • (fun i => fderiv ℝ χ x (basis i))) := by
  let a := affineCutoffShellVelocityCoefficient e ν χ low
  let b := affineCutoffShellDirectionalCoefficient e ν χ low
  let d := affineCutoffShellDirection e
  let w (x : Space) := W (x, t)
  let g (x : Space) : Space := fun i => fderiv ℝ χ x (basis i)
  let P (x : Space) := (σ * p (x, t)) • g x
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  have hgradSmooth : ContDiff ℝ ∞ (fderiv ℝ χ) := hχ.fderiv_right (by simp)
  have hgrad : ContDiff ℝ 1 (fderiv ℝ χ) := hgradSmooth.of_le (by simp)
  have hA : Continuous a :=
    (hχ.continuous.mul (hgrad.continuous.clm_apply hlow.continuous)).sub
      ((cutoffShell_metricLaplacian_contDiff e hχ).continuous.const_mul ν)
  have hac : HasCompactSupport (fun x => a x • Ψ x) := cutoffShell_compactSupport_of_zero_off hc (by
    intro x hx
    simp [a, affineCutoffShellVelocityCoefficient, image_eq_zero_of_notMem_tsupport hx,
      cutoffShell_metricLaplacian_off_support e hx])
  have hb (i : Fin 3 ⊕ Fin 3) : ContDiff ℝ 1 (b i) := by
    rcases i with i | i
    · exact (contDiff_const (c := -2 * ν)).mul
        (hgrad.clm_apply (contDiff_const (c := e.symm (basis i))))
    · exact ((hχ1.mul (contDiff_const.sub hχ1)).mul ((contDiff_apply ℝ ℝ i).comp hlow)).neg
  have hbc (i : Fin 3 ⊕ Fin 3) : HasCompactSupport (fun x => b i x • Ψ x) :=
    cutoffShell_compactSupport_of_zero_off hc (by
      intro x hx
      rcases i with i | i <;>
        simp [b, affineCutoffShellDirectionalCoefficient, fderiv_of_notMem_tsupport ℝ hx,
          image_eq_zero_of_notMem_tsupport hx])
  have hg : Continuous g := continuous_pi fun _ => hgrad.continuous.clm_apply continuous_const
  have hP : Integrable (fun x => dotVelocity (Ψ x) (P x)) := by
    have hPc : Continuous P := (hp.const_mul σ).smul hg
    have hwork : Continuous (fun x => dotVelocity (Ψ x) (P x)) := continuous_dotVelocity hΨ.continuous hPc
    apply hwork.integrable_of_hasCompactSupport
    apply hc.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra hx'
    have hzero : fderiv ℝ χ x = 0 := fderiv_of_notMem_tsupport ℝ hx'
    exact hx (by simp [P, g, hzero, dotVelocity])
  have hres (x : Space) : affineLowFrequencyCutoffResidual e ν σ χ W p low (x, t) =
      a x • w x + (∑ i, b i x • fderiv ℝ w x (d i)) + P x :=
    affineLowFrequencyCutoffResidual_eq_shellCoefficients ν σ t e low W p x
      (hχ.differentiable (by simp) x) (hW.differentiable one_ne_zero x)
  simp_rw [hres]
  exact integral_dotVelocity_directionalShellWork_transpose a b d hW
    (hA.smul hΨ.continuous) hac (fun i => (hb i).smul hΨ) hbc hP

end NavierStokes
