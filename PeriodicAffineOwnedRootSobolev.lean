import PeriodicAffineOwnedRootPayment
import PeriodicAffinePointwiseSobolevEnergy

open Filter MeasureTheory Set

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- Pointwise Fourier–Sobolev control of the moving test gives the
    root-wavelength physical payment on the charged interval. -/
theorem SolvesOn.affineOwnedFourierTrace_root_dissipation_of_sobolev
    {T ν duration origin M E R L s B d : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (scale : ℝˣ) (ha : 1 ≤ (scale : ℝ))
    (hM : 1 ≤ M) (hMscale : M ≤ (scale : ℝ)) (hE : 1 ≤ E) (hR : 0 ≤ R)
    (hlarge : 2 * R < (scale : ℝ)) (hduration : 0 ≤ duration) (hs : 1 ≤ s) (hB : 0 ≤ B)
    (S : Finset WaveVector) (hS : (0 : WaveVector) ∉ S)
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : ℝ → Space → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc 0 duration) (Ico 0 T))
    (hc : ContinuousOn center (Icc 0 duration))
    (he : ContinuousOn (fun q => (e q).toContinuousLinearMap) (Icc 0 duration))
    (hframe : ∀ t ∈ Icc 0 duration, ‖(e t).toContinuousLinearMap‖ ≤ E ∧
      ‖(e t).symm.toContinuousLinearMap‖ ≤ E)
    (hdet : ∀ t ∈ Icc 0 duration, LinearMap.det (e t).toLinearEquiv.toLinearMap = 1)
    (geom : MovingAffineTestGeometry duration R L e Ψ)
    (hrep : ∀ t ∈ Icc 0 duration, ∃ v z : AffinePacketVectorL2,
      (∀ᵐ x ∂volume, v x = complexAffineVelocity (Ψ t (chart x))) ∧
      RepresentsFourierSobolev s v z ∧ ‖z‖ ≤ B)
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ Icc 0 duration) (ht₁ : t₁ ∈ Icc 0 duration) (htt : t₀ < t₁)
    (htrace : d ≤ |∫ τ in t₀..t₁, parabolicAffineMovingLowFourierTrace S scale origin M u center e Ψ τ|) :
    ν * d ≤ (scale : ℝ) *
      (Real.sqrt (affineResidualSpatialEnergyConstant E R * affineH1FourierConstant) * B) *
      (dissipationMeasure T ν 0 u (Ioc (physicalTime scale origin t₀) (physicalTime scale origin t₁))).toReal := by
  have hK : 0 ≤ Real.sqrt (affineResidualSpatialEnergyConstant E R * affineH1FourierConstant) * B :=
    mul_nonneg (Real.sqrt_nonneg _) hB
  have henergy := geom.pointwiseEnergy_of_fourierSobolev hE hR hs hB (fun t ht => (hframe t ht).2) hrep
  exact hu.affineOwnedFourierTrace_root_dissipation hν scale ha hM hMscale hE hR hlarge hduration hK
    S hS center e Ψ hclock hc he hframe hdet geom henergy ht₀ ht₁ htt htrace

end NavierStokes
