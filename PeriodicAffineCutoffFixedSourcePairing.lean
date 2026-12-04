import PeriodicAffineCutoffFixedTimeSource
import PeriodicAffineHighSelectedSlice
import PeriodicAffineHighSourceTimeMemLp

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
/-- The continuum cutoff adjoint gives an L² physical source with exact
    high-convection pairing and high-first-input support. -/
theorem SolvesOn.exists_cutoffAdjoint_fixedSource_with_pairing
    {K : Set V} (hK : IsCompact K) {r E duration T ν M origin t lower : ℝ}
    (hr : 0 ≤ r) (hball : K ⊆ Metric.closedBall (0 : V) r) (hE : 0 ≤ E)
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (C : ℝ) (hC : 0 ≤ C) (hsourceBound : CutoffAdjointHighSourceBound K E χ C)
    (scale : ℝˣ) (hscale : 1 ≤ (scale : ℝ)) (ht : t ∈ Icc 0 duration) (hlower : lower ≤ M)
    (F : ℝ → Space ≃L[ℝ] Space)
    (hFc : ContinuousOn (fun τ => (F τ).toContinuousLinearMap) (Icc 0 duration))
    (hFic : ContinuousOn (fun τ => (F τ).symm.toContinuousLinearMap) (Icc 0 duration))
    (hframe : ∀ τ ∈ Icc 0 duration, ‖(F τ).toContinuousLinearMap‖ ≤ E ∧ ‖(F τ).symm.toContinuousLinearMap‖ ≤ E)
    (hdet : ∀ τ ∈ Icc 0 duration, LinearMap.det (F τ).toLinearEquiv.toLinearMap = 1)
    (center : ℝ → Space) (hcenter : ContinuousOn center (Icc 0 duration)) (corner : ℝ → Space)
    (hcore : ∀ τ ∈ Icc 0 duration, tsupport (fun x : Space => χ (chart.symm x)) ⊆
      affinePosition (scale : ℝ) (center τ) (F τ) ⁻¹'
        {x : Space | ∀ i, x i ∈ Ioc (corner τ i) (corner τ i + 1)})
    (htime : ∀ τ ∈ Icc 0 duration, physicalTime scale origin τ ∈ Ico 0 T)
    (hmean : ∀ τ ∈ Icc 0 duration, velocityFourierCoeff
      (fun x => u (x, physicalTime scale origin τ)) 0 = 0)
    (z : ℝ → Packet) (hz : ∀ τ ∈ Icc 0 duration, z τ ∈ packetFourierBand K)
    (Φ : V × ℝ → C³) (hΦ : ContinuousOn Φ (univ ×ˢ Icc 0 duration))
    (hrep : ∀ τ ∈ Icc 0 duration, (fun y => Φ (y, τ)) =ᵐ[vol] (z τ : V → C³))
    (hzi : IntervalIntegrable (fun τ => ‖z τ‖ ^ 2) volume 0 t) :
    ∃ g : ℝ → PhysicalPeriodicSource,
      (∀ τ ∈ Icc 0 duration, (scale : ℝ) ^ 2 * ‖g τ‖ ^ 2 ≤ C * ‖z τ‖ ^ 2) ∧
      (∀ τ ∈ Icc 0 duration, ∀ m : PeriodicSourceIndex, frequencyMagnitude m.1.1 < lower →
        physicalPeriodicSourceBasis.repr (g τ) m = 0) ∧
      MemLp (fun q => (((scale : ℝ) : ℂ) ^ 2) • g (normalizedTime scale origin q))
        2 (ownershipTimeMeasure origin (physicalTime scale origin t)) ∧
      (∀ τ ∈ Icc 0 duration,
        (∫ y : V, dotVelocity (complexPacketRealVelocity (Φ (y, τ)))
          (periodicAffineLowCutoffHighConvection M scale origin F center (fun x => χ (chart.symm x)) u (chart y, τ))) =
        (⟪g τ, normalizedFourierSourceAt hu zero_lt_one 0 (physicalTime scale origin τ)⟫_ℂ).re) := by
  let S : Set WaveVector := {n | M < frequencyMagnitude n}
  have hS : ∀ n ∈ S, lower ≤ frequencyMagnitude n := fun n hn => hlower.trans (le_of_lt hn)
  obtain ⟨g, hpoint, hsupp, hmeas, hsource⟩ :=
    exists_cutoffRealAdjoint_measurable_highSource_of_uniform_bound hK hr hball hE (ht.1.trans ht.2)
      χ hχ hc C hC hsourceBound scale hscale origin lower F hFc hFic hframe hdet center hcenter corner hcore z hz Φ hΦ hrep S hS
      (ownershipTimeMeasure origin (physicalTime scale origin t))
  have hg := memLp_physicalTime_source_of_square_budget scale hscale ht hC z g hpoint hzi hmeas
  refine ⟨g, hpoint, hsupp, hg, ?_⟩
  intro τ hτ
  have hΦslice : Continuous (fun y : V => Φ (y, τ)) := by
    apply continuousOn_univ.mp
    exact hΦ.comp (continuous_id.prodMk continuous_const).continuousOn (fun y _ => ⟨mem_univ _, hτ⟩)
  exact hu.periodicAffine_highConvection_eq_selected_source_slice hK scale hscale F center (corner τ)
    (hdet τ hτ) (htime τ hτ) (hmean τ hτ) χ hχ hc (hcore τ hτ) (z τ) (hz τ hτ)
    (fun y => Φ (y, τ)) hΦslice (hrep τ hτ) (g τ) (hsource τ hτ)

end NavierStokes
