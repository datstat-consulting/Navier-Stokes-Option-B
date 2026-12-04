import PeriodicAffineMovingUniformNorm

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

set_option maxHeartbeats 4000000 in
/-- Fix the packet list and its first-hit parent before choosing any test
    or physical subinterval from a finite moving family. -/
theorem SolvesOn.exists_affineMoving_finiteFamily_parent
    {ι : Type*} {T ν a b origin M d : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M)
    (ha : 0 ≤ a) (hb : b < T) (hd : 0 < d)
    (scale : ℝˣ) (hscale : 0 < (scale : ℝ)) (S : Finset WaveVector) (hS : (0 : WaveVector) ∉ S)
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space)
    (hc : ContinuousOn center (Icc (normalizedTime scale origin a) (normalizedTime scale origin b)))
    (he : ContinuousOn (fun t => (e t).toContinuousLinearMap)
      (Icc (normalizedTime scale origin a) (normalizedTime scale origin b)))
    (labels : Finset ι) (Ψ : ι → ℝ → Space → Space) (K : Set Space) (hK : IsCompact K)
    (hΨsmooth : ∀ i ∈ labels, ∀ t ∈ Icc (normalizedTime scale origin a) (normalizedTime scale origin b), ContDiff ℝ 1 (Ψ i t))
    (hΨsupport : ∀ i ∈ labels, ∀ t ∈ Icc (normalizedTime scale origin a) (normalizedTime scale origin b), tsupport (Ψ i t) ⊆ K)
    (hΨ : ∀ i ∈ labels, ContinuousOn (fun z : ℝ × Space => Ψ i z.1 z.2)
      ((Icc (normalizedTime scale origin a) (normalizedTime scale origin b)) ×ˢ (univ : Set Space)))
    (hDΨ : ∀ i ∈ labels, ContinuousOn (fun z : ℝ × Space => fderiv ℝ (Ψ i z.1) z.2)
      ((Icc (normalizedTime scale origin a) (normalizedTime scale origin b)) ×ˢ (univ : Set Space))) :
    ∃ bound > (0 : ℝ), ∃ J : Finset OwnershipSpatialSourceIndex, ∃ events : Finset FloorTaylorEvent,
      events.card ≤ 1 ∧ ∀ i ∈ labels, ∀ {a' b' : ℝ}, a ≤ a' → a' < b' → b' ≤ b →
      d ≤ |(∫ τ in Ioc (normalizedTime scale origin a') (normalizedTime scale origin b'),
        (parabolicAffineMovingLowFourierTrace S scale origin M u center e (Ψ i) τ : ℂ)).re| →
      ∃ P : Finset OwnershipInteractionPacketIndex, P.Nonempty ∧
        (∀ z ∈ P, z.2 ∈ J ∧
          (ownershipInputPacketModes z.2.1 ∩ annularCutoffModes M).Nonempty ∧
          (ownershipInputPacketModes z.2.2 ∩ S).Nonempty) ∧
        (d / (2 * bound)) ^ 2 ≤
          (∑ z ∈ P, ‖∫ t in Ioc a' b', ⟪ownershipInteractionPacketAtom (r := a') (s := b') z t,
            normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2) ∧
        ∃ x ∈ events, x.1 = ownershipInputUniverse J ∧ AffineGlobalParent hu a b' x := by
  classical
  let I := Icc (normalizedTime scale origin a) (normalizedTime scale origin b)
  have hclock : MapsTo (normalizedTime scale origin) (Icc a b) I := fun t ht =>
    ⟨normalizedTime_monotone scale origin ht.1, normalizedTime_monotone scale origin ht.2⟩
  obtain ⟨bound, hbound, hnorm⟩ := exists_affineMoving_uniform_sourceNorm scale S center e hc he hclock
    labels Ψ K hK hΨsupport hΨ hDΨ
  obtain ⟨J, events, hcard, hparent⟩ :=
    hu.exists_affineMoving_uniform_input_parent_of_regular_prefix hν hM ha hb hd hbound S hS
  refine ⟨bound, hbound, J, events, hcard, ?_⟩
  intro i hi a' b' haa hab hbb hwork
  have hsub : Icc (normalizedTime scale origin a') (normalizedTime scale origin b') ⊆ I :=
    Icc_subset_Icc (normalizedTime_monotone scale origin haa) (normalizedTime_monotone scale origin hbb)
  have hsubProd := Set.prod_mono hsub (Subset.rfl : (univ : Set Space) ⊆ univ)
  exact hparent haa hab hbb scale hscale center e (Ψ i) K hK (hc.mono hsub) (he.mono hsub)
    (fun t ht => hΨsmooth i hi t (hsub ht)) (fun t ht => hΨsupport i hi t (hsub ht))
    ((hΨ i hi).mono hsubProd) ((hDΨ i hi).mono hsubProd) (hnorm i hi haa hab hbb) hwork

end NavierStokes
