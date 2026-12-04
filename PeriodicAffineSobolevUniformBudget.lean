import PeriodicAffineSobolevTestEnergy

open Filter MeasureTheory Set

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- A single budget can be fixed before the moving affine tests, their
    frames, and the finite family of tests are chosen. -/
theorem exists_uniform_affineSobolevTestEnergy_budget
    {duration E R B s : ℝ} (hduration : 0 ≤ duration) (hE : 1 ≤ E)
    (hR : 0 ≤ R) (hs : 1 ≤ s) :
    ∃ budget ≥ (0 : ℝ), ∀ (L : ℝ) (e : ℝ → Space ≃L[ℝ] Space)
      (Ψ : ℝ → Space → Space) (z : ℝ → AffinePacketVectorL2),
      MovingAffineTestGeometry duration R L e Ψ →
      (∀ t ∈ Icc 0 duration, ‖(e t).symm.toContinuousLinearMap‖ ≤ E) →
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioc 0 duration)), ∃ u : AffinePacketVectorL2,
        (∀ᵐ x ∂volume, u x = complexAffineVelocity (Ψ t (chart x))) ∧ RepresentsFourierSobolev s u (z t)) →
      MemLp z 4 ((volume : Measure ℝ).restrict (Ioc 0 duration)) →
      (∫ t in (0 : ℝ)..duration, ‖z t‖ ^ 4) ≤ B →
      MovingAffineIntegratedEnergy duration E R budget Ψ := by
  let budget := affineResidualSpatialEnergyConstant E R *
    Real.sqrt (duration * (affineH1FourierConstant ^ 2 * B))
  have hbudget : 0 ≤ budget := by
    dsimp only [budget, affineResidualSpatialEnergyConstant]
    positivity
  refine ⟨budget, hbudget, ?_⟩
  intro L e Ψ z geom hframe hrep hz hzfour
  exact geom.integratedEnergy_of_fourierSobolev_memLp hduration hE hR hs hframe z hrep hz hzfour

end NavierStokes
