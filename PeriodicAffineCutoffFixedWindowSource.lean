import PeriodicAffineCutoffFixedSourcePairing
import PeriodicAffineHighSelectedSlice
import PeriodicAffineHighSourceTimeMemLp
import PeriodicAffinePhysicalWorkWindowTimeChange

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
theorem SolvesOn.exists_cutoffAdjoint_fixedSource_on_window
    {K : Set V} (hK : IsCompact K) {r E duration T ν M origin s t lower : ℝ}
    (hr : 0 ≤ r) (hball : K ⊆ Metric.closedBall (0 : V) r) (hE : 0 ≤ E)
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (C : ℝ) (hC : 0 ≤ C) (hsourceBound : CutoffAdjointHighSourceBound K E χ C)
    (scale : ℝˣ) (hscale : 1 ≤ (scale : ℝ)) (hs : s ∈ Icc 0 duration)
    (ht : t ∈ Icc 0 duration) (hst : s ≤ t) (hlower : lower ≤ M)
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
    (hzi : IntervalIntegrable (fun τ => ‖z τ‖ ^ 2) volume 0 t)
    (B : ℝ) (hzbound : (∫ τ in Ioc 0 t, ‖z τ‖ ^ 2) ≤ B) :
    let W (τ : ℝ) := ∫ y : V, dotVelocity (complexPacketRealVelocity (Φ (y, τ)))
      (periodicAffineLowCutoffHighConvection M scale origin F center (fun x => χ (chart.symm x)) u (chart y, τ))
    ∃ g : ℝ → PhysicalPeriodicSource,
      (∀ τ ∈ Icc 0 duration, (scale : ℝ) ^ 2 * ‖g τ‖ ^ 2 ≤ C * ‖z τ‖ ^ 2) ∧
      (∀ τ ∈ Icc 0 duration, ∀ m : PeriodicSourceIndex, frequencyMagnitude m.1.1 < lower →
        physicalPeriodicSourceBasis.repr (g τ) m = 0) ∧
      ∃ hg : MemLp (fun q => (((scale : ℝ) : ℂ) ^ 2) • g (normalizedTime scale origin q))
        2 (ownershipTimeMeasure (physicalTime scale origin s) (physicalTime scale origin t)),
      ‖hg.toLp (fun q => (((scale : ℝ) : ℂ) ^ 2) • g (normalizedTime scale origin q))‖ ^ 2 ≤ C * B ∧
      (∫ q in Ioc (physicalTime scale origin s) (physicalTime scale origin t),
        (⟪(((scale : ℝ) : ℂ) ^ 2) • g (normalizedTime scale origin q),
          normalizedFourierSourceAt hu zero_lt_one 0 q⟫_ℂ).re) = ∫ τ in Ioc s t, W τ := by
  intro W
  obtain ⟨g, hpoint, hsupp, hgPrefix, hwork⟩ :=
    hu.exists_cutoffAdjoint_fixedSource_with_pairing hK hr hball hE χ hχ hc C hC hsourceBound scale hscale ht hlower
      F hFc hFic hframe hdet center hcenter corner hcore htime hmean z hz Φ hΦ hrep hzi
  let G (q : ℝ) := (((scale : ℝ) : ℂ) ^ 2) • g (normalizedTime scale origin q)
  have hstart : origin ≤ physicalTime scale origin s := by
    dsimp only [physicalTime]
    simpa only [add_comm] using le_add_of_nonneg_right (mul_nonneg (sq_nonneg ((scale : ℝ)⁻¹)) hs.1)
  have hμ : ownershipTimeMeasure (physicalTime scale origin s) (physicalTime scale origin t) ≤
      ownershipTimeMeasure origin (physicalTime scale origin t) :=
    Measure.restrict_mono (Ioc_subset_Ioc_left hstart) le_rfl
  have hg : MemLp G 2 (ownershipTimeMeasure (physicalTime scale origin s) (physicalTime scale origin t)) :=
    hgPrefix.mono_measure hμ
  have hnormle : ‖hg.toLp G‖ ≤ ‖hgPrefix.toLp G‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp]
    exact ENNReal.toReal_mono hgPrefix.eLpNorm_lt_top.ne (eLpNorm_mono_measure G hμ)
  have hprefix := norm_sq_physicalTime_source_le_square_budget scale hscale ht hC z g hpoint hzi hzbound hgPrefix
  refine ⟨g, hpoint, hsupp, hg, ?_, ?_⟩
  · exact (pow_le_pow_left₀ (norm_nonneg _) hnormle 2).trans hprefix
  · exact integral_physicalTime_source_eq_normalized_work_on_window scale hscale hs ht hst W g
      (normalizedFourierSourceAt hu zero_lt_one 0) hwork

end NavierStokes
