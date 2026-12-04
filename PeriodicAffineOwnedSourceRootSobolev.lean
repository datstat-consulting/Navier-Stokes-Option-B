import PeriodicAffineOwnedSourceRootPayment
import PeriodicAffinePointwiseSobolevEnergy

open Filter MeasureTheory Set

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- A pointwise Fourier–Sobolev bound on the moving test gives a
    root-wavelength physical payment for the continuum trace. -/
theorem SolvesOn.exists_uniform_affineOwnedSource_root_dissipation_of_sobolev
    {T ν r duration θ R E L B s d : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hr : r ∈ Ico 0 T) (hduration : 0 ≤ duration)
    (hθ₁ : (1 / 2 : ℝ) < θ) (hθ₂ : θ < 4 / 5)
    (hE : 1 ≤ E) (hR : 0 ≤ R) (hL : 0 ≤ L) (hB : 0 ≤ B) (hs : 1 ≤ s) (hd : 0 < d) :
    ∃ Λ ≥ (1 : ℝ), ∀ (horizon : ℝ), horizon < T →
      ∃ S : Finset WaveVector, (0 : WaveVector) ∉ S ∧
      ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) →
      let a : ℝ := scale
      let M := a ^ θ
      a * highVelocityEnergy (fun x => u (x, r)) M ≤ d / 2 ∧
      ∀ (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : ℝ → Space → Space)
        (hclock : MapsTo (physicalTime scale r) (Icc 0 duration) (Icc 0 horizon)),
        SolvesAffineChartOn (fun t => periodicLowFrequencyVelocity M
          (fun x => u (x, physicalTime scale r t))) (a⁻¹ ^ 2) center e (Icc 0 duration) →
        (∀ t ∈ Icc 0 duration, ‖(e t).toContinuousLinearMap‖ ≤ E ∧
          ‖(e t).symm.toContinuousLinearMap‖ ≤ E) →
        (∀ t ∈ Icc 0 duration, LinearMap.det (e t).toLinearEquiv.toLinearMap = 1) →
        MovingAffineTestGeometry duration R L e Ψ →
        (∀ t ∈ Icc 0 duration, ∃ v z : AffinePacketVectorL2,
          (∀ᵐ x ∂volume, v x = complexAffineVelocity (Ψ t (chart x))) ∧
          RepresentsFourierSobolev s v z ∧ ‖z‖ ≤ B) →
      ∀ t₀ ∈ Icc 0 duration, ∀ t₁ ∈ Icc 0 duration, t₀ < t₁ →
        2 * d < |∫ τ in t₀..t₁, parabolicAffineMovingLowSourceTrace scale r M u center e Ψ τ| →
      ν * d ≤ a * (Real.sqrt (affineResidualSpatialEnergyConstant E R * affineH1FourierConstant) * B) *
        (dissipationMeasure T ν 0 u (Ioc (physicalTime scale r t₀) (physicalTime scale r t₁))).toReal := by
  let K := Real.sqrt (affineResidualSpatialEnergyConstant E R * affineH1FourierConstant) * B
  have hK : 0 ≤ K := mul_nonneg (Real.sqrt_nonneg _) hB
  obtain ⟨Λ, hΛ, hsource⟩ := hu.exists_uniform_affineOwnedSource_root_dissipation
    hν hmean hr hduration hθ₁ hθ₂ hE hR hL hK hd
  refine ⟨Λ, hΛ, ?_⟩
  intro horizon hh
  obtain ⟨S, hS, hstage⟩ := hsource horizon hh
  refine ⟨S, hS, ?_⟩
  intro scale hscale a M
  obtain ⟨hreset, hwork⟩ := hstage scale hscale
  refine ⟨hreset, ?_⟩
  intro center e Ψ hclock hflow hframe hdet geom hrep t₀ ht₀ t₁ ht₁ htt hcross
  have henergy := geom.pointwiseEnergy_of_fourierSobolev hE hR hs hB (fun t ht => (hframe t ht).2) hrep
  exact hwork center e Ψ hclock hflow hframe hdet geom henergy t₀ ht₀ t₁ ht₁ htt hcross

end NavierStokes
