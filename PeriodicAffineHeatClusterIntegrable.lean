import PeriodicAffineSectorClusterPayment
import PeriodicAffineHeatPacketEnergy
import ClusterPairingIntegrable
import PeriodicAffineHeatClusterPayment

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
theorem SolvesOn.exists_uniform_root_payment_of_heatSectorCluster_integrable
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
    (∀ i ∈ primary, ∀ j ∈ sectors, ContinuousOn (center i j) (Icc 0 duration)) →
    (∀ i ∈ primary, ∀ j ∈ sectors, ContinuousOn (fun t => (frame i j t).toContinuousLinearMap) (Icc 0 duration)) →
    (∀ i ∈ primary, MeasurableSet (intervals i)) →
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
    d ≤ ‖∫ q in Ioc (physicalTime scale origin t₀) (physicalTime scale origin t₁),
      ⟪normalizedFourierSourceAt hu zero_lt_one 0 q,
        ownedSectorCluster primary sectors intervals coeff
          (fun i j q => (((scale : ℝ) : ℂ) ^ 2) •
            affineMovingResidualPhysicalTest scale origin M S (center i j) (frame i j) (Ψ i j) q) q⟫_ℂ‖ →
    (ν * d / ((sectors.card : ℝ) * ((scale : ℝ) * K) * Real.sqrt overlap)) ≤
      (dissipationMeasure T ν 0 u (Ioc (physicalTime scale origin t₀) (physicalTime scale origin t₁))).toReal := by
  obtain ⟨K, hK, hwork⟩ := hu.exists_uniform_root_payment_of_heatSectorCluster
    (ι := ι) (ρ := ρ) (duration := duration) (origin := origin) (M := M) (L := L) (d := d)
    hν hE hR hB hs hband χ
  refine ⟨K, hK, ?_⟩
  intro scale ha hM hMscale hlarge S hS primary sectors hsectors intervals coeff overlap hoverlap0
    cutoffRadius hcutoff center frame Ψ hframe hdet hc he hinterv geom hfamily t₀ ht₀ t₁ ht₁ htt hclock hcoeff hoverlap hcharge
  let start := physicalTime scale origin t₀
  let finish := physicalTime scale origin t₁
  let G (i : ι) (j : ρ) (q : ℝ) := (((scale : ℝ) : ℂ) ^ 2) •
    affineMovingResidualPhysicalTest scale origin M S (center i j) (frame i j) (Ψ i j) q
  let F := normalizedFourierSourceAt hu zero_lt_one 0
  have ha0 : 0 < (scale : ℝ) := zero_lt_one.trans_le ha
  have hr : 0 ≤ start := (hclock ht₀).1
  have hsT : finish < T := (hclock ht₁).2
  have hnorm (t : ℝ) : normalizedTime scale origin (physicalTime scale origin t) = t := by
    dsimp only [normalizedTime, physicalTime]
    field_simp [scale.ne_zero]
    <;> ring
  have hmap : MapsTo (normalizedTime scale origin) (Icc start finish) (Icc 0 duration) := by
    intro q hq
    exact ⟨ht₀.1.trans ((hnorm t₀).symm.trans_le (normalizedTime_monotone scale origin hq.1)),
      ((normalizedTime_monotone scale origin hq.2).trans_eq (hnorm t₁)).trans ht₁.2⟩
  have hG : ∀ i ∈ primary, ∀ j ∈ sectors, MemLp (G i j) 2 (ownershipTimeMeasure start finish) := by
    intro i hi j hj
    obtain ⟨Q, hQ, _, hsupp, hΨ, hDΨ⟩ := (geom i hi j hj).support
    exact (affineMovingResidualPhysicalTest_memLp (M := M) scale S (center i j) (frame i j)
      (hc i hi j hj) (he i hi j hj) hmap (Ψ i j) Q hQ hsupp hΨ hDΨ).const_smul (((scale : ℝ) : ℂ) ^ 2)
  have hF : MemLp F 2 (ownershipTimeMeasure start finish) := hu.memLp_physicalPeriodicSource hr hsT
  have hpair := integrable_ownedSectorCluster_pairing primary sectors intervals coeff G F hinterv hG hF
  exact hwork scale ha hM hMscale hlarge S hS primary sectors hsectors intervals coeff overlap hoverlap0
    cutoffRadius hcutoff center frame Ψ hframe hdet geom hfamily t₀ ht₀ t₁ ht₁ htt hclock hcoeff hoverlap hpair hcharge

end NavierStokes
