import PeriodicAffineCutoffFixedTimeSource
import PeriodicAffineHighSelectedSlice
import PeriodicAffineHighSourceWindowMemLp

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- The canonical derivative-kernel representation of one affine
    high-convection source slice. -/
def AffineHighDerivativeSourceBundle
    (scale : ℝ) (e : Space ≃L[ℝ] Space) (center : Space)
    (θ : Space → Space) (S : Set WaveVector) (g : PhysicalPeriodicSource) : Prop :=
  ∃ hk : ∀ j i, Summable (periodicSourceKernelWeight (affineHighDerivativeKernel scale e center θ S j i)),
    g = ∑ q : Fin 3 × Fin 3, periodicSourceTest zero_lt_one
      (affineHighDerivativeKernel scale e center θ S q.1 q.2) (hk q.1 q.2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
/-- The continuum cutoff adjoint gives an L² physical source with exact
    high-convection pairing, high-first-input support, and the canonical
    kernel representation on the same interval. -/
theorem SolvesOn.exists_cutoffAdjoint_fixedSource_on_interval_with_kernel
    {K : Set V} (hK : IsCompact K) {r E left right T ν M origin s t lower : ℝ}
    (hr : 0 ≤ r) (hball : K ⊆ Metric.closedBall (0 : V) r) (hE : 0 ≤ E)
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (C : ℝ) (hC : 0 ≤ C) (hsourceBound : CutoffAdjointHighSourceBound K E χ C)
    (scale : ℝˣ) (hscale : 1 ≤ (scale : ℝ)) (hs : s ∈ Icc left right) (ht : t ∈ Icc left right) (hst : s ≤ t) (hlower : lower ≤ M)
    (F : ℝ → Space ≃L[ℝ] Space)
    (hFc : ContinuousOn (fun τ => (F τ).toContinuousLinearMap) (Icc left right))
    (hFic : ContinuousOn (fun τ => (F τ).symm.toContinuousLinearMap) (Icc left right))
    (hframe : ∀ τ ∈ Icc left right, ‖(F τ).toContinuousLinearMap‖ ≤ E ∧ ‖(F τ).symm.toContinuousLinearMap‖ ≤ E)
    (hdet : ∀ τ ∈ Icc left right, LinearMap.det (F τ).toLinearEquiv.toLinearMap = 1)
    (center : ℝ → Space) (hcenter : ContinuousOn center (Icc left right)) (corner : ℝ → Space)
    (hcore : ∀ τ ∈ Icc left right, tsupport (fun x : Space => χ (chart.symm x)) ⊆
      affinePosition (scale : ℝ) (center τ) (F τ) ⁻¹'
        {x : Space | ∀ i, x i ∈ Ioc (corner τ i) (corner τ i + 1)})
    (htime : ∀ τ ∈ Icc left right, physicalTime scale origin τ ∈ Ico 0 T)
    (hmean : ∀ τ ∈ Icc left right, velocityFourierCoeff
      (fun x => u (x, physicalTime scale origin τ)) 0 = 0)
    (z : ℝ → Packet) (hz : ∀ τ ∈ Icc left right, z τ ∈ packetFourierBand K)
    (Φ : V × ℝ → C³) (hΦ : ContinuousOn Φ (univ ×ˢ Icc left right))
    (hrep : ∀ τ ∈ Icc left right, (fun y => Φ (y, τ)) =ᵐ[vol] (z τ : V → C³))
    (hzi : IntervalIntegrable (fun τ => ‖z τ‖ ^ 2) volume s t) :
    ∃ g : ℝ → PhysicalPeriodicSource,
      (∀ τ ∈ Icc left right, (scale : ℝ) ^ 2 * ‖g τ‖ ^ 2 ≤ C * ‖z τ‖ ^ 2) ∧
      (∀ τ ∈ Icc left right, ∀ m : PeriodicSourceIndex, frequencyMagnitude m.1.1 < lower →
        physicalPeriodicSourceBasis.repr (g τ) m = 0) ∧
      MemLp (fun q => (((scale : ℝ) : ℂ) ^ 2) • g (normalizedTime scale origin q))
        2 (ownershipTimeMeasure (physicalTime scale origin s) (physicalTime scale origin t)) ∧
      (∀ τ ∈ Icc left right,
        AffineHighDerivativeSourceBundle scale (F τ) (center τ)
          (fun x => χ (chart.symm x) • complexPacketRealVelocity (Φ (chart.symm x, τ)))
          {n | M < frequencyMagnitude n} (g τ)) ∧
      (∀ τ ∈ Icc left right,
        (∫ y : V, dotVelocity (complexPacketRealVelocity (Φ (y, τ)))
          (periodicAffineLowCutoffHighConvection M scale origin F center (fun x => χ (chart.symm x)) u (chart y, τ))) =
        (⟪g τ, normalizedFourierSourceAt hu zero_lt_one 0 (physicalTime scale origin τ)⟫_ℂ).re) := by
  let S : Set WaveVector := {n | M < frequencyMagnitude n}
  have hS : ∀ n ∈ S, lower ≤ frequencyMagnitude n := fun n hn => hlower.trans (le_of_lt hn)
  obtain ⟨g, hpoint, hsupp, hmeas, hsource⟩ :=
    exists_cutoffRealAdjoint_measurable_highSource_of_uniform_bound hK hr hball hE (hs.1.trans hs.2)
      χ hχ hc C hC hsourceBound scale hscale origin lower F hFc hFic hframe hdet center hcenter corner hcore z hz Φ hΦ hrep S hS
      (ownershipTimeMeasure (physicalTime scale origin s) (physicalTime scale origin t))
  have hg := memLp_physicalTime_source_window_of_square_budget scale hscale hs ht hst hC z g hpoint hzi hmeas
  refine ⟨g, hpoint, hsupp, hg, hsource, ?_⟩
  intro τ hτ
  have hΦslice : Continuous (fun y : V => Φ (y, τ)) := by
    apply continuousOn_univ.mp
    exact hΦ.comp (continuous_id.prodMk continuous_const).continuousOn (fun y _ => ⟨mem_univ _, hτ⟩)
  exact hu.periodicAffine_highConvection_eq_selected_source_slice hK scale hscale F center (corner τ)
    (hdet τ hτ) (htime τ hτ) (hmean τ hτ) χ hχ hc (hcore τ hτ) (z τ) (hz τ hτ)
    (fun y => Φ (y, τ)) hΦslice (hrep τ hτ) (g τ) (hsource τ hτ)

set_option maxHeartbeats 7500000 in
theorem SolvesOn.exists_cutoffAdjoint_fixedSource_on_interval
    {K : Set V} (hK : IsCompact K) {r E left right T ν M origin s t lower : ℝ}
    (hr : 0 ≤ r) (hball : K ⊆ Metric.closedBall (0 : V) r) (hE : 0 ≤ E)
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (C : ℝ) (hC : 0 ≤ C) (hsourceBound : CutoffAdjointHighSourceBound K E χ C)
    (scale : ℝˣ) (hscale : 1 ≤ (scale : ℝ)) (hs : s ∈ Icc left right) (ht : t ∈ Icc left right)
    (hst : s ≤ t) (hlower : lower ≤ M)
    (F : ℝ → Space ≃L[ℝ] Space)
    (hFc : ContinuousOn (fun τ => (F τ).toContinuousLinearMap) (Icc left right))
    (hFic : ContinuousOn (fun τ => (F τ).symm.toContinuousLinearMap) (Icc left right))
    (hframe : ∀ τ ∈ Icc left right, ‖(F τ).toContinuousLinearMap‖ ≤ E ∧ ‖(F τ).symm.toContinuousLinearMap‖ ≤ E)
    (hdet : ∀ τ ∈ Icc left right, LinearMap.det (F τ).toLinearEquiv.toLinearMap = 1)
    (center : ℝ → Space) (hcenter : ContinuousOn center (Icc left right)) (corner : ℝ → Space)
    (hcore : ∀ τ ∈ Icc left right, tsupport (fun x : Space => χ (chart.symm x)) ⊆
      affinePosition (scale : ℝ) (center τ) (F τ) ⁻¹'
        {x : Space | ∀ i, x i ∈ Ioc (corner τ i) (corner τ i + 1)})
    (htime : ∀ τ ∈ Icc left right, physicalTime scale origin τ ∈ Ico 0 T)
    (hmean : ∀ τ ∈ Icc left right, velocityFourierCoeff
      (fun x => u (x, physicalTime scale origin τ)) 0 = 0)
    (z : ℝ → Packet) (hz : ∀ τ ∈ Icc left right, z τ ∈ packetFourierBand K)
    (Φ : V × ℝ → C³) (hΦ : ContinuousOn Φ (univ ×ˢ Icc left right))
    (hrep : ∀ τ ∈ Icc left right, (fun y => Φ (y, τ)) =ᵐ[vol] (z τ : V → C³))
    (hzi : IntervalIntegrable (fun τ => ‖z τ‖ ^ 2) volume s t) :
    ∃ g : ℝ → PhysicalPeriodicSource,
      (∀ τ ∈ Icc left right, (scale : ℝ) ^ 2 * ‖g τ‖ ^ 2 ≤ C * ‖z τ‖ ^ 2) ∧
      (∀ τ ∈ Icc left right, ∀ m : PeriodicSourceIndex, frequencyMagnitude m.1.1 < lower →
        physicalPeriodicSourceBasis.repr (g τ) m = 0) ∧
      MemLp (fun q => (((scale : ℝ) : ℂ) ^ 2) • g (normalizedTime scale origin q))
        2 (ownershipTimeMeasure (physicalTime scale origin s) (physicalTime scale origin t)) ∧
      (∀ τ ∈ Icc left right,
        (∫ y : V, dotVelocity (complexPacketRealVelocity (Φ (y, τ)))
          (periodicAffineLowCutoffHighConvection M scale origin F center (fun x => χ (chart.symm x)) u (chart y, τ))) =
        (⟪g τ, normalizedFourierSourceAt hu zero_lt_one 0 (physicalTime scale origin τ)⟫_ℂ).re) := by
  obtain ⟨g, hpoint, hsupp, hg, _, hPair⟩ :=
    hu.exists_cutoffAdjoint_fixedSource_on_interval_with_kernel hK hr hball hE χ hχ hc C hC hsourceBound
      scale hscale hs ht hst hlower F hFc hFic hframe hdet center hcenter corner hcore htime hmean z hz Φ hΦ hrep hzi
  exact ⟨g, hpoint, hsupp, hg, hPair⟩

#print axioms SolvesOn.exists_cutoffAdjoint_fixedSource_on_interval_with_kernel

end NavierStokes
