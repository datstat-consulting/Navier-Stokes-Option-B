import PeriodicAffineCutoffFixedIntervalSource
import PeriodicAffineHighSourceWindowBound
import PeriodicAffinePhysicalWorkIntervalTimeChange
import PeriodicHighFirstInputSourceRegistry
import PeriodicAffineHighSourceWindowSupport
import PeriodicAffineHighSelectedSlice
import PeriodicAffineHighSourceTimeMemLp
import PeriodicAffinePhysicalWorkWindowTimeChange

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology Classical

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
/-- Charged high-convection work on a first-crossing window yields a
    strict registered parent under the source and resolution hypotheses. -/
theorem SolvesOn.cutoffAdjoint_interval_highWork_has_registered_parent
    {K : Set V} (hK : IsCompact K) {r E left right T ν M origin s t reset rootScale charge level current horizon : ℝ}
    (hr : 0 ≤ r) (hball : K ⊆ Metric.closedBall (0 : V) r) (hE : 0 ≤ E)
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (C : ℝ) (hC : 0 ≤ C) (hsourceBound : CutoffAdjointHighSourceBound K E χ C)
    (scale : ℝˣ) (hscale : 1 ≤ (scale : ℝ)) (hs : s ∈ Icc left right)
    (ht : t ∈ Icc left right) (hst : s < t)
    (hfloor : 0 < RecurrentBlockBandExit.heatInputFloor rootScale)
    (hlower : 4 * RecurrentBlockBandExit.heatInputFloor rootScale ≤ M)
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
    (hzi : IntervalIntegrable (fun τ => ‖z τ‖ ^ 2) volume s t)
    (B : ℝ) (hzbound : (∫ τ in Ioc s t, ‖z τ‖ ^ 2) ≤ B)
    (hreset : 0 ≤ reset) (horigin : reset ≤ physicalTime scale origin s)
    (hcurrent : physicalTime scale origin t ≤ current) (hhorizon : physicalTime scale origin t ≤ horizon)
    (hcharge : 0 < charge)
    (hwork : charge ≤ |∫ τ in Ioc s t, ∫ y : V, dotVelocity (complexPacketRealVelocity (Φ (y, τ)))
      (periodicAffineLowCutoffHighConvection M scale origin F center (fun x => χ (chart.symm x)) u (chart y, τ))|) :
    ∀ bound : ℝ, 0 < bound → C * B ≤ bound ^ 2 →
      ∀ (J : Finset OwnershipSpatialSourceIndex) (events active : Finset FloorTaylorEvent),
      HighFirstInputPhysicalL2SourceCoverage hu horizon charge bound J →
      RegisteredHighWindowResolution (reset := reset) (scale := rootScale)
        (d := (charge / (4 * bound)) / Real.sqrt 2) (level := level) hu J events active current →
      let d := charge / (4 * bound)
      ∃ packets : Finset OwnershipInteractionPacketIndex,
        (∀ j ∈ packets, j.2 ∈ J ∧
          ownershipInputPacketAboveFloor (RecurrentBlockBandExit.heatInputFloor rootScale) j.2.1) ∧
        d ^ 2 ≤ affineBundleChargeSq hu (physicalTime scale origin s) (physicalTime scale origin t) packets ∧
        ∃ second : Bool, ∃ P ⊆ packets,
          d ^ 2 / 4 ≤ affineBundleChargeSq hu (physicalTime scale origin s) (physicalTime scale origin t) P ∧
          ∃ x ∈ events, x ∈ active ∧ x.1 = P.image (fun j => if second then j.2.2 else j.2.1) ∧
            AffineStrictParentAtLevel hu reset (physicalTime scale origin t) level x := by
  obtain ⟨g, hpoint, hsupp, hg, hworkSlice⟩ :=
    hu.exists_cutoffAdjoint_fixedSource_on_interval hK hr hball hE χ hχ hc C hC hsourceBound scale hscale hs ht hst.le hlower
      F hFc hFic hframe hdet center hcenter corner hcore htime hmean z hz Φ hΦ hrep hzi
  let W (τ : ℝ) := ∫ y : V, dotVelocity (complexPacketRealVelocity (Φ (y, τ)))
    (periodicAffineLowCutoffHighConvection M scale origin F center (fun x => χ (chart.symm x)) u (chart y, τ))
  have hnormSq := norm_sq_physicalTime_source_window_le_square_budget scale hscale hs ht hst.le hC z g hpoint hzi hzbound hg
  have hpair := integral_physicalTime_source_eq_work_on_interval scale hscale hs ht hst.le W g
    (normalizedFourierSourceAt hu zero_lt_one 0) hworkSlice
  intro bound hbound hbudget J events active hsource hresolution d
  let G (q : ℝ) := (((scale : ℝ) : ℂ) ^ 2) • g (normalizedTime scale origin q)
  have hnorm : ‖hg.toLp G‖ ≤ bound := le_of_sq_le_sq (hnormSq.trans hbudget) hbound.le
  have hinterval : physicalTime scale origin s < physicalTime scale origin t := by
    dsimp only [physicalTime]
    have ha : 0 < (scale : ℝ) := zero_lt_one.trans_le hscale
    linarith only [mul_lt_mul_of_pos_left hst (sq_pos_of_pos (inv_pos.mpr ha))]
  have hwhole := physicalTime_source_window_preserves_firstInput_support (origin := origin) scale hs ht g hsupp
  have hsupport : ∀ q ∈ Ioc (physicalTime scale origin s) (physicalTime scale origin t),
      ∀ m : PeriodicSourceIndex,
        frequencyMagnitude m.1.1 < 4 * RecurrentBlockBandExit.heatInputFloor rootScale →
        physicalPeriodicSourceBasis.repr (G q) m = 0 := by
    intro q hq m hm
    exact hwhole q hq m hm
  have hchargePhysical : charge ≤ |∫ q in Ioc (physicalTime scale origin s) (physicalTime scale origin t),
      (⟪G q, normalizedFourierSourceAt hu zero_lt_one 0 q⟫_ℂ).re| := by
    rw [hpair]
    exact hwork
  exact hu.highFirstInputPhysicalL2Source_has_active_parent hreset hfloor le_rfl hcharge hbound
    J events active hsource hresolution horigin hinterval hcurrent hhorizon G hg hnorm hsupport hchargePhysical

end NavierStokes
