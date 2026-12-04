import PeriodicUnrestrictedL2SourceCoverage
import PeriodicRegisteredWindowResolution
import PeriodicAffineTailWorkSplit
import UniformIntervalSquareBudget
import PeriodicAffineCutoffFixedIntervalSource
import PeriodicAffineHighSourceWindowBound
import PeriodicAffinePhysicalWorkIntervalTimeChange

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
/-- Charged tail work against a bounded band test yields a strict registered
    parent or charged cutoff-shell work on a short parabolic window. The
    short-window budget excludes two subfloor inputs without imposing a
    relation between the drift cutoff and the heat-input floor. -/
theorem SolvesOn.cutoffAdjoint_shortWindow_tailWork_parent_or_shell
    {K : Set V} (hK : IsCompact K) {r E left right T ν M origin s t reset charge level current horizon : ℝ}
    (hr : 0 ≤ r) (hball : K ⊆ Metric.closedBall (0 : V) r) (hE : 0 ≤ E)
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (hM : 1 ≤ M)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (C : ℝ) (hC : 0 ≤ C) (hsourceBound : CutoffAdjointHighSourceBound K E χ C)
    (scale : ℝˣ) (hscale : 1 ≤ (scale : ℝ)) (hs : s ∈ Icc left right)
    (ht : t ∈ Icc left right) (hst : s < t)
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
    (hchart : SolvesAffineChartOn
      (fun τ => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin τ)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc left right))
    (hmean : ∀ τ ∈ Icc left right, velocityFourierCoeff
      (fun x => u (x, physicalTime scale origin τ)) 0 = 0)
    (z : ℝ → Packet) (hz : ∀ τ ∈ Icc left right, z τ ∈ packetFourierBand K)
    (Φ : V × ℝ → C³) (hΦ : ContinuousOn Φ (univ ×ˢ Icc left right))
    (hrep : ∀ τ ∈ Icc left right, (fun y => Φ (y, τ)) =ᵐ[vol] (z τ : V → C³))
    (hzcont : ContinuousOn z (Icc left right))
    {Z durationBound : ℝ} (hZ : 0 ≤ Z) (hDuration : 0 ≤ durationBound)
    (hwindow : right - left ≤ durationBound)
    (hzcap : ∀ τ ∈ Icc left right, ‖z τ‖ ≤ Z)
    (hreset : 0 ≤ reset) (horigin : reset ≤ physicalTime scale origin s)
    (hcurrent : physicalTime scale origin t ≤ current) (hhorizon : physicalTime scale origin t ≤ horizon)
    (hcharge : 0 < charge)
    (hwork : charge ≤ |∫ τ in Ioc s t, ∫ y : V, dotVelocity (complexPacketRealVelocity (Φ (y, τ)))
      (periodicAffineLowCutoffNonDriftTail ν M scale origin F center (fun x => χ (chart.symm x)) u p (chart y, τ))|) :
    ∀ bound : ℝ, 0 < bound → C * (Z ^ 2 * durationBound) ≤ bound ^ 2 →
      ∀ (J : Finset OwnershipSpatialSourceIndex) (events active : Finset FloorTaylorEvent),
      UnrestrictedPhysicalL2SourceCoverage hu horizon (charge / 2) bound J →
      RegisteredHighWindowResolution (reset := reset) (scale := (scale : ℝ))
        (d := ((charge / 2) / (4 * bound)) / Real.sqrt 2) (level := level) hu J events active current →
      let d := (charge / 2) / (4 * bound)
      (cellEnergy 0 u₀) ^ 2 / (4096 : ℝ) ^ 2 * durationBound < d ^ 2 / 2 →
      charge / 2 ≤ |∫ τ in Ioc s t, ∫ y : V, dotVelocity (complexPacketRealVelocity (Φ (y, τ)))
        (periodicAffineLowCutoffShellSource ν M scale origin F center (fun x => χ (chart.symm x)) u p (chart y, τ))| ∨
      ∃ packets : Finset OwnershipInteractionPacketIndex,
        (∀ j ∈ packets, j.2 ∈ J) ∧
        d ^ 2 ≤ affineBundleChargeSq hu (physicalTime scale origin s) (physicalTime scale origin t) packets ∧
        ∃ second : Bool, ∃ P ⊆ packets,
          d ^ 2 / 4 ≤ affineBundleChargeSq hu (physicalTime scale origin s) (physicalTime scale origin t) P ∧
          ∃ x ∈ events, x ∈ active ∧ x.1 = P.image (fun j => if second then j.2.2 else j.2.1) ∧
            AffineStrictParentAtLevel hu reset (physicalTime scale origin t) level x := by
  have htail : charge ≤ |∫ τ in s..t, ∫ y : V, dotVelocity (complexPacketRealVelocity (Φ (y, τ)))
      (periodicAffineLowCutoffNonDriftTail ν M scale origin F center (fun x => χ (chart.symm x)) u p (chart y, τ))| := by
    rw [intervalIntegral.integral_of_le hst.le]
    exact hwork
  have hsplit := hu.periodicAffine_nonDriftTail_work_split hν hM (hs.1.trans hs.2)
    scale F center htime hchart χ hχ hc Φ hΦ hs ⟨hst.le, ht.2⟩ htail
  intro bound hbound hbudget J events active hsource hresolution d hshort
  rcases hsplit with hhigh | hshell
  · right
    have hhigh' : charge / 2 ≤ |∫ τ in Ioc s t, ∫ y : V,
        dotVelocity (complexPacketRealVelocity (Φ (y, τ)))
          (periodicAffineLowCutoffHighConvection M scale origin F center (fun x => χ (chart.symm x)) u (chart y, τ))| := by
      simpa only [intervalIntegral.integral_of_le hst.le] using hhigh
    obtain ⟨hzi, hzbound⟩ := intervalSet_norm_square_le_uniform_budget
      (hs.1.trans hs.2) hZ hDuration hwindow z hzcont hzcap hs ⟨hst.le, ht.2⟩
    have hM₀ : 0 ≤ M := zero_le_one.trans hM
    obtain ⟨g, hpoint, _hsupp, hg, hworkSlice⟩ :=
      hu.exists_cutoffAdjoint_fixedSource_on_interval hK hr hball hE χ hχ hc C hC hsourceBound
        scale hscale hs ht hst.le hM₀ F hFc hFic hframe hdet center hcenter corner hcore
        htime hmean z hz Φ hΦ hrep hzi
    let W (τ : ℝ) := ∫ y : V, dotVelocity (complexPacketRealVelocity (Φ (y, τ)))
      (periodicAffineLowCutoffHighConvection M scale origin F center (fun x => χ (chart.symm x)) u (chart y, τ))
    have hnormSq := norm_sq_physicalTime_source_window_le_square_budget scale hscale hs ht hst.le
      hC z g hpoint hzi hzbound hg
    have hpair := integral_physicalTime_source_eq_work_on_interval scale hscale hs ht hst.le W g
      (normalizedFourierSourceAt hu zero_lt_one 0) hworkSlice
    let test (q : ℝ) := (((scale : ℝ) : ℂ) ^ 2) • g (normalizedTime scale origin q)
    have hnorm : ‖hg.toLp test‖ ≤ bound := le_of_sq_le_sq (hnormSq.trans hbudget) hbound.le
    have hscale₀ : 0 < (scale : ℝ) := zero_lt_one.trans_le hscale
    have hinterval : physicalTime scale origin s < physicalTime scale origin t := by
      dsimp only [physicalTime]
      linarith only [mul_lt_mul_of_pos_left hst (sq_pos_of_pos (inv_pos.mpr hscale₀))]
    have hchargePhysical : charge / 2 ≤
        |∫ q in Ioc (physicalTime scale origin s) (physicalTime scale origin t),
          (⟪test q, normalizedFourierSourceAt hu zero_lt_one 0 q⟫_ℂ).re| := by
      rw [hpair]
      exact hhigh'
    obtain ⟨packets, hlabels, hmass⟩ := hsource (hreset.trans horigin) hinterval hhorizon test hg hnorm hchargePhysical
    have hd : 0 < d := by dsimp only [d]; positivity
    refine ⟨packets, hlabels, hmass, ?_⟩
    rcases hu.registeredWindow_active_parent_or_twoLow hν hreset hscale₀ hd J events active hresolution
      horigin hinterval hcurrent (htime t ht).2 packets hlabels hmass with hparent | hlow
    · exact hparent
    · exfalso
      have hlen : t - s ≤ durationBound := (sub_le_sub ht.2 hs.1).trans hwindow
      have hfactor : (4 * RecurrentBlockBandExit.heatInputFloor (scale : ℝ)) ^ 2 = (scale : ℝ) / 4096 := by
        dsimp only [RecurrentBlockBandExit.heatInputFloor]
        nlinarith only [Real.sq_sqrt hscale₀.le]
      have hclockDiff : physicalTime scale origin t - physicalTime scale origin s =
          (scale : ℝ)⁻¹ ^ 2 * (t - s) := by unfold physicalTime; ring
      have hnormalize : (((scale : ℝ) / 4096) * cellEnergy 0 u₀) ^ 2 *
          ((scale : ℝ)⁻¹ ^ 2 * (t - s)) =
          (cellEnergy 0 u₀) ^ 2 / (4096 : ℝ) ^ 2 * (t - s) := by
        field_simp [scale.ne_zero]
      rw [hfactor, hclockDiff, hnormalize] at hlow
      exact (not_lt_of_ge (hlow.trans (mul_le_mul_of_nonneg_left hlen (by positivity)))) hshort
  · left
    simpa only [intervalIntegral.integral_of_le hst.le] using hshell

end NavierStokes
