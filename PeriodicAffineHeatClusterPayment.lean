import PeriodicAffineSectorClusterPayment
import PeriodicAffineHeatPacketEnergy

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace Classical SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxHeartbeats 12000000 in
/-- A bounded-overlap cluster of localized compact-band heat packets,
    used as affine source tests, pays at the root wavelength. -/
theorem SolvesOn.exists_uniform_root_payment_of_heatSectorCluster
    {ι ρ : Type*} [DecidableEq ι] {T ν duration origin M E R L B s d : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hE : 1 ≤ E) (hR : 0 ≤ R) (hB : 0 ≤ B) (hs : 1 ≤ s)
    {band : Set V} (hband : IsCompact band) (χ : 𝓢(V, ℂ)) :
    ∃ K > (0 : ℝ), ∀ (scale : ℝˣ), 1 ≤ (scale : ℝ) →
    1 ≤ M → M ≤ (scale : ℝ) → 2 * R < (scale : ℝ) →
    ∀ (S : Finset WaveVector), (0 : WaveVector) ∉ S →
    ∀ (primary : Finset ι) (sectors : Finset ρ), sectors.Nonempty →
    ∀ (intervals : ι → Set ℝ) (coeff : ι → ℂ) (overlap : ℕ), 0 < overlap →
    ∀ cutoffRadius (hcutoff : 1 ≤ cutoffRadius),
    ∀ (center : ι → ρ → ℝ → Space) (frame : ι → ρ → ℝ → Space ≃L[ℝ] Space)
      (Ψ : ι → ρ → ℝ → Space → Space),
    (∀ i ∈ primary, ∀ j ∈ sectors, ∀ t ∈ Icc 0 duration,
      ‖(frame i j t).toContinuousLinearMap‖ ≤ E ∧ ‖(frame i j t).symm.toContinuousLinearMap‖ ≤ E) →
    (∀ i ∈ primary, ∀ j ∈ sectors, ∀ t ∈ Icc 0 duration,
      LinearMap.det (frame i j t).toLinearEquiv.toLinearMap = 1) →
    (∀ i ∈ primary, ∀ j ∈ sectors, MovingAffineTestGeometry duration R L (frame i j) (Ψ i j)) →
    (∀ i ∈ primary, ∀ j ∈ sectors, ∀ t ∈ Icc 0 duration, ∃ h : ℝ, ∃ v : Packet,
      ‖v‖ ≤ B ∧ (∀ᵐ ξ ∂volume, ξ ∉ band → (𝓕 v) ξ = 0) ∧
      (∀ᵐ x ∂volume,
        (schwartzCutoffL2 (dilatedSpatialCutoff χ cutoffRadius (zero_lt_one.trans_le hcutoff).ne')
          (heatVelocity h v)) x = complexAffineVelocity (Ψ i j t (chart x)))) →
    ∀ t₀ ∈ Icc 0 duration, ∀ t₁ ∈ Icc 0 duration, t₀ < t₁ →
    MapsTo (physicalTime scale origin) (Icc 0 duration) (Ico 0 T) →
    (∑ i ∈ primary, ‖coeff i‖ ^ 2) ≤ 1 →
    (∀ᵐ q ∂volume.restrict (Ioc (physicalTime scale origin t₀) (physicalTime scale origin t₁)),
      (primary.filter (fun i => q ∈ intervals i)).card ≤ overlap) →
    IntegrableOn (fun q => ⟪normalizedFourierSourceAt hu zero_lt_one 0 q,
      ownedSectorCluster primary sectors intervals coeff
        (fun i j q => (((scale : ℝ) : ℂ) ^ 2) •
          affineMovingResidualPhysicalTest scale origin M S (center i j) (frame i j) (Ψ i j) q) q⟫_ℂ)
      (Ioc (physicalTime scale origin t₀) (physicalTime scale origin t₁)) →
    d ≤ ‖∫ q in Ioc (physicalTime scale origin t₀) (physicalTime scale origin t₁),
      ⟪normalizedFourierSourceAt hu zero_lt_one 0 q,
        ownedSectorCluster primary sectors intervals coeff
          (fun i j q => (((scale : ℝ) : ℂ) ^ 2) •
            affineMovingResidualPhysicalTest scale origin M S (center i j) (frame i j) (Ψ i j) q) q⟫_ℂ‖ →
    (ν * d / ((sectors.card : ℝ) * ((scale : ℝ) * K) * Real.sqrt overlap)) ≤
      (dissipationMeasure T ν 0 u (Ioc (physicalTime scale origin t₀) (physicalTime scale origin t₁))).toReal := by
  obtain ⟨N, hN, htest⟩ := exists_uniform_heatLocalizedBand_affineTestEnergy
    (duration := duration) (L := L) hband χ hE hR hs hB
  let K := N + 1
  have hK : 0 < K := by dsimp only [K]; linarith
  have hNK : N ^ 2 ≤ K ^ 2 := by dsimp only [K]; nlinarith
  refine ⟨K, hK, ?_⟩
  intro scale ha hM hMscale hlarge S hS primary sectors hsectors intervals coeff overlap hoverlap0
    cutoffRadius hcutoff center frame Ψ hframe hdet geom hfamily t₀ ht₀ t₁ ht₁ htt hclock hcoeff hoverlap hpair hcharge
  have henergy : ∀ i ∈ primary, ∀ j ∈ sectors, ∀ t ∈ Icc 0 duration,
      affineResidualTestEnergy E R (Ψ i j t) ≤ K ^ 2 := by
    intro i hi j hj t ht
    exact (htest cutoffRadius hcutoff (frame i j) (Ψ i j) (geom i hi j hj)
      (fun t ht => (hframe i hi j hj t ht).2) (hfamily i hi j hj) t ht).trans hNK
  exact hu.root_payment_of_movingAffineSectorCluster hν scale ha hM hMscale hE hR hlarge hK S hS
    primary sectors hsectors intervals coeff overlap hoverlap0 center frame Ψ hframe hdet geom henergy
    ht₀ ht₁ htt hclock hcoeff hoverlap hpair hcharge

end NavierStokes
