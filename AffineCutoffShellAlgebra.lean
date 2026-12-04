import AffineCutoffShellDetector

open scoped ContDiff

namespace NavierStokes

private theorem shell_sum_directional_basis (L : Space →L[ℝ] Space) (v : Space) :
    (∑ i : Fin 3, v i • L (basis i)) = L v := by
  have hb : (∑ i : Fin 3, v i • basis i) = v := by
    ext j
    simp [basis, Finset.sum_apply, Pi.single_apply]
  simp only [← map_smul, ← map_sum, hb]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- The velocity part of the cutoff residual consists of one multiplication
    term and the six directional derivatives with cutoff coefficients. -/
theorem affineLowFrequencyCutoffResidual_eq_shellCoefficients
    (ν σ t : ℝ) (e : Space ≃L[ℝ] Space) {χ : Space → ℝ} (low : Space → Space)
    (W : Velocity) (p : Pressure) (x : Space)
    (hχ : DifferentiableAt ℝ χ x) (hW : DifferentiableAt ℝ (fun y => W (y, t)) x) :
    affineLowFrequencyCutoffResidual e ν σ χ W p low (x, t) =
      affineCutoffShellVelocityCoefficient e ν χ low x • W (x, t) +
        (∑ i : Fin 3 ⊕ Fin 3, affineCutoffShellDirectionalCoefficient e ν χ low i x •
          fderiv ℝ (fun y => W (y, t)) x (affineCutoffShellDirection e i)) +
        (σ * p (x, t)) • (fun i => fderiv ℝ χ x (basis i)) := by
  let L := fderiv ℝ (fun y => W (y, t)) x
  rw [Fintype.sum_sum_type]
  have hd (i : Fin 3) :
      affineCutoffShellDirectionalCoefficient e ν χ low (Sum.inl i) x • L (affineCutoffShellDirection e (Sum.inl i)) =
        (-2 * ν) • (fderiv ℝ χ x (e.symm (basis i)) • L (e.symm (basis i))) := by
    simp only [affineCutoffShellDirectionalCoefficient, affineCutoffShellDirection, mul_smul]
  have hl (i : Fin 3) :
      affineCutoffShellDirectionalCoefficient e ν χ low (Sum.inr i) x • L (affineCutoffShellDirection e (Sum.inr i)) =
        (-(χ x * (1 - χ x))) • (low x i • L (basis i)) := by
    simp only [affineCutoffShellDirectionalCoefficient, affineCutoffShellDirection, ← neg_mul, mul_smul]
  change _ = _ + ((∑ i : Fin 3, _ • L _) + (∑ i : Fin 3, _ • L _)) + _
  simp only [hd, hl, ← Finset.smul_sum, shell_sum_directional_basis]
  unfold affineLowFrequencyCutoffResidual
  dsimp only
  rw [spatialFDeriv_cutoff (z := (x, t)) hχ hW]
  simp only [affineDiffusionCutoffError, affineCutoffShellVelocityCoefficient, spatialFDeriv,
    map_smul, smul_smul, smul_eq_mul]
  module

end NavierStokes
