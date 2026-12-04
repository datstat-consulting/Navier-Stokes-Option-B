import PeriodicAffineTaylorGlobalCore

open MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

set_option maxHeartbeats 3000000 in
/-- A continuous normalized center determines a globally localized physical
    chart whose pulled-back retained receivers share the prescribed core. -/
theorem exists_smoothTaylorChart_with_canonical_affine_cores
    {r s R duration origin : ℝ} (hR : 0 < R) (hduration : 0 ≤ duration)
    (scale : ℝˣ) (ha : 0 < (scale : ℝ))
    (center : ℝ → Space) (hc : ContinuousOn center (Icc 0 duration))
    (frame : ℝ → Space ≃L[ℝ] Space) :
    ∃ chart : FloorTaylorChart r s ((scale : ℝ)⁻¹ * R),
      (∀ t, ContDiff ℝ ∞ (fun x => chart.cutoff (t, x))) ∧
      ContinuousOn (fun z : ℝ × Space => fderiv ℝ (fun x => chart.cutoff (z.1, x)) z.2)
        (Icc r s ×ˢ (univ : Set Space)) ∧
      (∀ t ∈ Icc 0 duration, chart.cutoff (physicalTime scale origin t, center t) = 1) ∧
      ∀ t ∈ Icc 0 duration, ∀ (K : Finset ℤ) (N : ℕ) (E : Finset WaveVector) (L M : ℝ)
        (test : PeriodicRetainedTransitionTest K N E L) (c : ℝ → WaveVector → ComplexVelocity),
        ∀ y ∈ tsupport (affinePullbackMovingTest scale origin center frame
          (test.movingTaylorReceiverAt chart M c) t), ‖frame t y‖ ≤ R := by
  let τ (q : ℝ) := max 0 (min duration (normalizedTime scale origin q))
  let physicalCenter (q : ℝ) := center (τ q)
  have hτ : Continuous τ := by
    dsimp only [τ, normalizedTime]
    fun_prop
  have hτrange (q : ℝ) : τ q ∈ Icc 0 duration := by
    constructor
    · exact le_max_left _ _
    · exact max_le hduration (min_le_left _ _)
  have hphysical : ContinuousOn physicalCenter (Icc r s) :=
    hc.comp hτ.continuousOn (fun q _ => hτrange q)
  have hnormalized (t : ℝ) : normalizedTime scale origin (physicalTime scale origin t) = t := by
    have hs : (scale : ℝ) ≠ 0 := scale.ne_zero
    unfold normalizedTime physicalTime
    field_simp [hs]
    <;> ring
  have hcenter (t : ℝ) (ht : t ∈ Icc 0 duration) :
      physicalCenter (physicalTime scale origin t) = center t := by
    dsimp only [physicalCenter, τ]
    rw [hnormalized, min_eq_right ht.2, max_eq_right ht.1]
  obtain ⟨chart, _, hsmooth, hD, hone, hcore⟩ :=
    exists_smoothTaylorChart_with_affine_cores hR scale ha physicalCenter hphysical center frame hcenter
  refine ⟨chart, hsmooth, hD, ?_, hcore⟩
  intro t ht
  rw [← hcenter t ht]
  exact hone _

end NavierStokes
