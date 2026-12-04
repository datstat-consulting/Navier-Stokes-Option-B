import PeriodicAffineTaylorReceiverRegular

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace NavierStokes

set_option maxHeartbeats 5000000 in
/-- Preassign one physical parent for affine residual tests built from a
    fixed finite family of retained Taylor receivers. -/
theorem SolvesOn.exists_affineTaylorReceiver_family_parent
    {ι : Type*} {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector}
    {L T ν r s radius origin M duration d : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hM : 1 ≤ M) (hr : 0 ≤ r) (hrorigin : r ≤ origin) (hs : s < T)
    (hduration : 0 ≤ duration) (hd : 0 < d)
    (scale : ℝˣ) (hscale : 0 < (scale : ℝ))
    (chart : FloorTaylorChart r s radius)
    (hχsmooth : ∀ t, ContDiff ℝ ∞ (fun x => chart.cutoff (t, x)))
    (hDχ : ContinuousOn (fun z : ℝ × Space => fderiv ℝ (fun x => chart.cutoff (z.1, x)) z.2)
      (Icc r s ×ˢ (univ : Set Space)))
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc 0 duration) (Icc 0 s))
    (hflow : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center e (Icc 0 duration))
    (labels : Finset ι) (test : ι → PeriodicRetainedTransitionTest K N E L) :
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    let Ψ (i : ι) := affinePullbackMovingTest scale origin center e ((test i).movingTaylorReceiverAt chart M c)
    ∃ S : Finset WaveVector, (0 : WaveVector) ∉ S ∧ ∃ bound > (0 : ℝ),
    ∃ J : Finset OwnershipSpatialSourceIndex, ∃ events : Finset FloorTaylorEvent,
      events.card ≤ 1 ∧ ∀ i ∈ labels, ∀ t ∈ Icc 0 duration,
      2 * d < |∫ τ in (0 : ℝ)..t, parabolicAffineMovingLowSourceTrace scale origin M u center e (Ψ i) τ| →
      ∃ P : Finset OwnershipInteractionPacketIndex, P.Nonempty ∧
        (∀ z ∈ P, z.2 ∈ J ∧
          (ownershipInputPacketModes z.2.1 ∩ annularCutoffModes M).Nonempty ∧
          (ownershipInputPacketModes z.2.2 ∩ S).Nonempty) ∧
        (d / (2 * bound)) ^ 2 ≤
          (∑ z ∈ P, ‖∫ q in Ioc origin (physicalTime scale origin t),
            ⟪ownershipInteractionPacketAtom (r := origin) (s := physicalTime scale origin t) z q,
              normalizedFourierSourceAt hu zero_lt_one 0 q⟫_ℂ‖ ^ 2) ∧
        ∃ x ∈ events, x.1 = ownershipInputUniverse J ∧
          AffineGlobalParent hu origin (physicalTime scale origin t) x := by
  classical
  intro c Ψ
  have hclock' : MapsTo (physicalTime scale origin) (Icc 0 duration) (Icc r s) := by
    intro t ht
    have hzero : physicalTime scale origin 0 = origin := by simp [physicalTime]
    exact ⟨hrorigin.trans (hzero.symm.trans_le (physicalTime_monotone scale origin ht.1)), (hclock ht).2⟩
  have hclockT : MapsTo (physicalTime scale origin) (Icc 0 duration) (Ico 0 T) :=
    fun t ht => ⟨(hclock ht).1, (hclock ht).2.trans_lt hs⟩
  have hcenter : ContinuousOn center (Icc 0 duration) := fun t ht => (hflow t ht).1.continuousWithinAt
  have he : ContinuousOn (fun t => (e t).toContinuousLinearMap) (Icc 0 duration) :=
    fun t ht => (hflow t ht).2.continuousWithinAt
  have hc (n : WaveVector) : ContinuousOn (fun t => c t n) (Icc r s) :=
    (hu.continuousOn_velocityFourierCoeff hs n).mono (Icc_subset_Icc_left hr)
  have hreg (i : ι) (hi : i ∈ labels) : ∃ C : Set Space, IsCompact C ∧
      (∀ t ∈ Icc 0 duration, ContDiff ℝ 1 (Ψ i t)) ∧
      (∀ t ∈ Icc 0 duration, tsupport (Ψ i t) ⊆ C) ∧
      ContinuousOn (fun z : ℝ × Space => Ψ i z.1 z.2) (Icc 0 duration ×ˢ (univ : Set Space)) ∧
      ContinuousOn (fun z : ℝ × Space => fderiv ℝ (Ψ i z.1) z.2) (Icc 0 duration ×ˢ (univ : Set Space)) :=
    (test i).affinePullbackTaylorReceiver_regular chart hχsmooth hDχ c hc scale center e hcenter he hclock'
  let C (i : ι) : Set Space := if hi : i ∈ labels then Classical.choose (hreg i hi) else ∅
  have hC (i : ι) (hi : i ∈ labels) : IsCompact (C i) ∧
      (∀ t ∈ Icc 0 duration, ContDiff ℝ 1 (Ψ i t)) ∧
      (∀ t ∈ Icc 0 duration, tsupport (Ψ i t) ⊆ C i) ∧
      ContinuousOn (fun z : ℝ × Space => Ψ i z.1 z.2) (Icc 0 duration ×ˢ (univ : Set Space)) ∧
      ContinuousOn (fun z : ℝ × Space => fderiv ℝ (Ψ i z.1) z.2) (Icc 0 duration ×ˢ (univ : Set Space)) := by
    simpa only [C, dif_pos hi] using Classical.choose_spec (hreg i hi)
  let CAll := ⋃ i ∈ labels, C i
  have hCAll : IsCompact CAll := labels.isCompact_biUnion (fun i hi => (hC i hi).1)
  have hsupp (i : ι) (hi : i ∈ labels) (t : ℝ) (ht : t ∈ Icc 0 duration) : tsupport (Ψ i t) ⊆ CAll := by
    intro x hx
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, (hC i hi).2.2.1 t ht hx⟩⟩
  exact hu.exists_affineMoving_finiteFamily_source_parent hν hmean hM (hr.trans hrorigin) hduration hd
    scale hscale center e hclockT hflow labels Ψ CAll hCAll
    (fun i hi => (hC i hi).2.1) hsupp (fun i hi => (hC i hi).2.2.2.1) (fun i hi => (hC i hi).2.2.2.2)

end NavierStokes
