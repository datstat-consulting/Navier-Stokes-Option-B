import PeriodicAffineHeatPacketEnergy
import PeriodicAffineOwnedSourceRootPayment

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxHeartbeats 12000000 in
/-- A localized compact-band heat packet used as an affine moving test
    gives the root-wavelength physical payment on its charged interval. -/
theorem SolvesOn.exists_uniform_affineOwnedSource_root_dissipation_of_heatPacket
    {T ν r duration θ R E L B s d : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hr : r ∈ Ico 0 T) (hduration : 0 ≤ duration)
    (hθ₁ : (1 / 2 : ℝ) < θ) (hθ₂ : θ < 4 / 5)
    (hE : 1 ≤ E) (hR : 0 ≤ R) (hL : 0 ≤ L) (hB : 0 ≤ B) (hs : 1 ≤ s) (hd : 0 < d)
    {K : Set V} (hK : IsCompact K) (χ : 𝓢(V, ℂ)) :
    ∃ N ≥ (0 : ℝ), ∃ Λ ≥ (1 : ℝ), ∀ (horizon : ℝ), horizon < T →
      ∃ S : Finset WaveVector, (0 : WaveVector) ∉ S ∧
      ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) →
      let a : ℝ := scale
      let M := a ^ θ
      a * highVelocityEnergy (fun x => u (x, r)) M ≤ d / 2 ∧
      ∀ cutoffRadius (hcutoff : 1 ≤ cutoffRadius),
      ∀ (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : ℝ → Space → Space)
        (hclock : MapsTo (physicalTime scale r) (Icc 0 duration) (Icc 0 horizon)),
        SolvesAffineChartOn (fun t => periodicLowFrequencyVelocity M
          (fun x => u (x, physicalTime scale r t))) (a⁻¹ ^ 2) center e (Icc 0 duration) →
        (∀ t ∈ Icc 0 duration, ‖(e t).toContinuousLinearMap‖ ≤ E ∧
          ‖(e t).symm.toContinuousLinearMap‖ ≤ E) →
        (∀ t ∈ Icc 0 duration, LinearMap.det (e t).toLinearEquiv.toLinearMap = 1) →
        MovingAffineTestGeometry duration R L e Ψ →
        (∀ t ∈ Icc 0 duration, ∃ h : ℝ, ∃ v : Packet,
          ‖v‖ ≤ B ∧ (∀ᵐ ξ ∂volume, ξ ∉ K → (𝓕 v) ξ = 0) ∧
          (∀ᵐ x ∂volume,
            (schwartzCutoffL2 (dilatedSpatialCutoff χ cutoffRadius (zero_lt_one.trans_le hcutoff).ne')
              (heatVelocity h v)) x = complexAffineVelocity (Ψ t (chart x)))) →
      ∀ t₀ ∈ Icc 0 duration, ∀ t₁ ∈ Icc 0 duration, t₀ < t₁ →
        2 * d < |∫ τ in t₀..t₁, parabolicAffineMovingLowSourceTrace scale r M u center e Ψ τ| →
      ν * d ≤ a * N *
        (dissipationMeasure T ν 0 u (Ioc (physicalTime scale r t₀) (physicalTime scale r t₁))).toReal := by
  obtain ⟨N, hN, htest⟩ := exists_uniform_heatLocalizedBand_affineTestEnergy
    (duration := duration) (L := L) hK χ hE hR hs hB
  obtain ⟨Λ, hΛ, hsource⟩ := hu.exists_uniform_affineOwnedSource_root_dissipation
    hν hmean hr hduration hθ₁ hθ₂ hE hR hL hN hd
  refine ⟨N, hN, Λ, hΛ, ?_⟩
  intro horizon hh
  obtain ⟨S, hS, hstage⟩ := hsource horizon hh
  refine ⟨S, hS, ?_⟩
  intro scale hscale a M
  obtain ⟨hreset, hwork⟩ := hstage scale hscale
  refine ⟨hreset, ?_⟩
  intro cutoffRadius hcutoff center e Ψ hclock hflow hframe hdet geom hfamily t₀ ht₀ t₁ ht₁ htt hcross
  have henergy := htest cutoffRadius hcutoff e Ψ geom (fun t ht => (hframe t ht).2) hfamily
  exact hwork center e Ψ hclock hflow hframe hdet geom henergy t₀ ht₀ t₁ ht₁ htt hcross

end NavierStokes
