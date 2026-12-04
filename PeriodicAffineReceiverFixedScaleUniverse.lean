import PeriodicAffineMovingFixedScaleParent
import PeriodicAffineFullEnergyReceiverGeometry

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

set_option maxHeartbeats 2600000 in
/-- At a fixed scale and a fixed physical restart, the same finite parent
    universe works for every retained Taylor receiver at the assigned raw
    threshold. Receiver sections, shell selectors and masks are chosen
    after the universe. -/
theorem SolvesOn.exists_affineTaylorReceiver_rawParent_universe
    {T ν r b origin duration M E₀ τ : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hr : 0 ≤ r) (hb : b < T) (horigin : r ≤ origin) (hduration : 0 ≤ duration)
    (hM : 1 ≤ M) (hE₀ : 1 ≤ E₀) (hτ : 0 < τ)
    (scale : ℝˣ) (hscale : 1 ≤ (scale : ℝ)) (hMscale : M ≤ (scale : ℝ) ^ (5 / 9 : ℝ)) :
    ∃ modes : Finset WaveVector, (0 : WaveVector) ∉ modes ∧ ∃ B > (0 : ℝ),
      ∃ J : Finset OwnershipSpatialSourceIndex, ∃ events : Finset FloorTaylorEvent, events.card ≤ 1 ∧
      ∀ {chartReset : ℝ}, 0 ≤ chartReset →
      ∀ (center : ℝ → Space) (hc : ContinuousOn center (Icc chartReset b)) (frame : ℝ → Space ≃L[ℝ] Space),
      let clock := physicalTime scale origin
      MapsTo clock (Icc 0 duration) (Icc chartReset b) →
      SolvesAffineChartOn (fun t => periodicLowFrequencyVelocity M (fun x => u (x, clock t)))
        ((scale : ℝ)⁻¹ ^ 2) (center ∘ clock) frame (Icc 0 duration) →
      (∀ t ∈ Icc 0 duration, ‖(frame t).toContinuousLinearMap‖ ≤ E₀ ∧
        ‖(frame t).symm.toContinuousLinearMap‖ ≤ E₀) →
      ∀ {N : ℕ} {K : Finset ℤ} {E : Finset WaveVector} {L : ℝ}
        (test : PeriodicRetainedTransitionTest K N E L),
      let chart := FloorTaylorChart.of_smooth_center
        (inv_pos.mpr (zero_lt_one.trans_le hscale)) center hc
      let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
      let Ψ := affinePullbackMovingTest scale origin (center ∘ clock) frame (test.movingTaylorReceiverAt chart M c)
      ∀ t ∈ Icc 0 duration,
        τ < |∫ z in (0 : ℝ)..t, parabolicAffineMovingLowSourceTrace scale origin M u (center ∘ clock) frame Ψ z| →
        ∃ P : Finset OwnershipInteractionPacketIndex, P.Nonempty ∧
          (∀ z ∈ P, z.2 ∈ J ∧
            (ownershipInputPacketModes z.2.1 ∩ annularCutoffModes M).Nonempty ∧
            (ownershipInputPacketModes z.2.2 ∩ modes).Nonempty) ∧
          (τ / (4 * B)) ^ 2 ≤
            (∑ z ∈ P, ‖∫ q in Ioc origin (clock t),
              ⟪ownershipInteractionPacketAtom (r := origin) (s := clock t) z q,
                normalizedFourierSourceAt hu zero_lt_one 0 q⟫_ℂ‖ ^ 2) ∧
          ∃ x ∈ events, x.1 = ownershipInputUniverse J ∧ AffineGlobalParent hu r (clock t) x := by
  obtain ⟨L, hL, hgeometry⟩ :=
    hu.exists_affineTaylorReceiver_geometry_of_fullEnergy hν.le scale hscale hM hMscale hE₀
  let k := (scale : ℝ)⁻¹ ^ (3 : ℕ)
  have hk : 0 < k := pow_pos (inv_pos.mpr (zero_lt_one.trans_le hscale)) _
  let d := k * (τ / 2)
  have hd : 0 < d := mul_pos hk (half_pos hτ)
  obtain ⟨modes, hmodes, B, hB, J, events, hcard, hparent⟩ :=
    hu.exists_affineMoving_parent_at_fixed_scale hν hmean hr hb horigin hduration hM
      (R := 1) zero_le_one hE₀ hL hd scale hscale
  refine ⟨modes, hmodes, B / k, div_pos hB hk, J, events, hcard, ?_⟩
  intro chartReset hchartReset center hc frame clock hclock hflow hframe N K E width test chart c Ψ t ht hbad
  let scaled (s : ℝ) (y : Space) := k • Ψ s y
  have hframeC : ContinuousOn (fun s => (frame s).toContinuousLinearMap) (Icc 0 duration) :=
    fun s hs => (hflow s hs).2.continuousWithinAt
  have hclock' : MapsTo clock (Icc 0 duration) (Icc 0 b) := fun s hs =>
    ⟨hchartReset.trans (hclock hs).1, (hclock hs).2⟩
  have hgeom : MovingAffineTestGeometry duration 1 L frame scaled :=
    hgeometry hchartReset hb center hc frame hclock hframeC hframe test
  have hbad' : 2 * d < |∫ z in (0 : ℝ)..t,
      parabolicAffineMovingLowSourceTrace scale origin M u (center ∘ clock) frame scaled z| := by
    dsimp only [scaled]
    rw [parabolicAffineMovingLowSourceWork_smul, abs_mul, abs_of_pos hk]
    have heq : 2 * d = k * τ := by dsimp only [d]; ring
    rw [heq]
    exact mul_lt_mul_of_pos_left hbad hk
  obtain ⟨P, hP, hsupport, hmass, x, hx, hcluster, hglobal⟩ :=
    hparent (center ∘ clock) frame hclock' hflow hframe scaled hgeom t ht hbad'
  refine ⟨P, hP, hsupport, ?_, x, hx, hcluster, hglobal⟩
  have heq : τ / (4 * (B / k)) = d / (2 * B) := by
    dsimp only [d]
    field_simp [hk.ne', hB.ne']
    ring
  rwa [heq]

end NavierStokes
