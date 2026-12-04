import PeriodicAffinePointwiseSobolevEnergy
import PeriodicAffineIntegratedH1Bound

open MeasureTheory Set

namespace NavierStokes

/-- A uniform pointwise test-energy bound supplies the integrated budget
    used by the dynamic saturation stage. -/
theorem MovingAffineTestGeometry.integratedEnergy_of_pointwise
    {duration E R L K : ℝ} {e : ℝ → Space ≃L[ℝ] Space} {Ψ : ℝ → Space → Space}
    (geom : MovingAffineTestGeometry duration R L e Ψ) (hduration : 0 ≤ duration)
    (henergy : ∀ t ∈ Icc 0 duration, affineResidualTestEnergy E R (Ψ t) ≤ K ^ 2) :
    MovingAffineIntegratedEnergy duration E R (duration * K ^ 2) Ψ := by
  have hcont := (geom.continuousOn_energies (E := E)).2
  have hint : IntervalIntegrable (fun t => affineResidualTestEnergy E R (Ψ t)) volume 0 duration :=
    hcont.intervalIntegrable_of_Icc hduration
  refine ⟨hint, ?_⟩
  rw [← intervalIntegral.integral_of_le hduration]
  calc
    _ ≤ ∫ _t in (0 : ℝ)..duration, K ^ 2 :=
      intervalIntegral.integral_mono_on hduration hint intervalIntegrable_const henergy
    _ = duration * K ^ 2 := by simp [intervalIntegral.integral_const, smul_eq_mul]

/-- The same pointwise Sobolev bound supplies a single integrated
    budget for every test in the family. -/
theorem MovingAffineTestGeometry.integratedEnergy_of_pointwise_fourierSobolev
    {duration E R L s B : ℝ} {e : ℝ → Space ≃L[ℝ] Space} {Ψ : ℝ → Space → Space}
    (geom : MovingAffineTestGeometry duration R L e Ψ) (hduration : 0 ≤ duration)
    (hE : 1 ≤ E) (hR : 0 ≤ R) (hs : 1 ≤ s) (hB : 0 ≤ B)
    (hframe : ∀ t ∈ Icc 0 duration, ‖(e t).symm.toContinuousLinearMap‖ ≤ E)
    (hrep : ∀ t ∈ Icc 0 duration, ∃ u z : AffinePacketVectorL2,
      (∀ᵐ x ∂volume, u x = complexAffineVelocity (Ψ t (EuclideanSpace.equiv (Fin 3) ℝ x))) ∧
      RepresentsFourierSobolev s u z ∧ ‖z‖ ≤ B) :
    MovingAffineIntegratedEnergy duration E R
      (duration * (Real.sqrt (affineResidualSpatialEnergyConstant E R * affineH1FourierConstant) * B) ^ 2) Ψ :=
  geom.integratedEnergy_of_pointwise hduration (geom.pointwiseEnergy_of_fourierSobolev hE hR hs hB hframe hrep)

end NavierStokes
