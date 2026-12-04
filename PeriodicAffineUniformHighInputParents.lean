import PeriodicAffineUniformHighInputRecorded
import PeriodicAffineHighInputParentRegistry

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

set_option maxHeartbeats 7000000 in
/-- A root-uniform crossing has a preassigned above-floor parent and a
    charged subbundle of the fixed spatial packet registry. -/
theorem SolvesOn.exists_uniform_affineHighInput_recordedParents
    {T ν duration E R L budget δ : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν)
    (hduration : 0 ≤ duration) (hE : 1 ≤ E) (hR : 0 ≤ R)
    (hbudget : 0 ≤ budget) (hδ : 0 < δ) :
    ∃ Λ ≥ (1 : ℝ), ∀ horizon < T, ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) →
      let floor := RecurrentBlockBandExit.heatInputFloor (scale : ℝ)
      let bound := 1 + 2 * Real.sqrt budget
      ∀ (M : ℝ), 1 ≤ M → M ≤ (scale : ℝ) → 4 * floor ≤ M →
      ∀ (S : Finset WaveVector), (0 : WaveVector) ∉ S →
      ∃ J : Finset OwnershipSpatialSourceIndex,
      ∀ origin : ℝ, 0 ≤ origin →
      ∃ events : Finset FloorTaylorEvent,
        (∀ x ∈ events, ∀ n ∈ ownershipInputClusterModes x.1, floor ≤ frequencyMagnitude n) ∧
      ∀ (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : ℝ → Space → Space),
        MapsTo (physicalTime scale origin) (Icc 0 duration) (Icc 0 horizon) →
        ContinuousOn center (Icc 0 duration) →
        ContinuousOn (fun q => (e q).toContinuousLinearMap) (Icc 0 duration) →
        (∀ t ∈ Icc 0 duration, ‖(e t).toContinuousLinearMap‖ ≤ E ∧
          ‖(e t).symm.toContinuousLinearMap‖ ≤ E) →
        (∀ t ∈ Icc 0 duration, LinearMap.det (e t).toLinearEquiv.toLinearMap = 1) →
        MovingAffineTestGeometry duration R L e Ψ →
        MovingAffineIntegratedEnergy duration E R budget Ψ →
      ∀ t ∈ Icc 0 duration,
        2 * δ < |∫ τ in (0 : ℝ)..t, parabolicAffineMovingLowFourierTrace S scale origin M u center e Ψ τ| →
      ∃ P : Finset OwnershipInteractionPacketIndex,
        (∀ z ∈ P, z.2 ∈ J ∧
          (ownershipInputPacketModes z.2.1 ∩ annularCutoffModes M).Nonempty ∧
          (ownershipInputPacketModes z.2.2 ∩ S).Nonempty ∧
          (ownershipInputPacketAboveFloor floor z.2.1 ∨ ownershipInputPacketAboveFloor floor z.2.2)) ∧
        (δ / (2 * bound)) ^ 2 ≤ affineBundleChargeSq hu origin (physicalTime scale origin t) P ∧
      ∃ second : Bool, ∃ Q ⊆ P,
        (δ / (2 * bound)) ^ 2 / 4 ≤ affineBundleChargeSq hu origin (physicalTime scale origin t) Q ∧
        ∃ x ∈ events, x.1 = Q.image (fun z => if second then z.2.2 else z.2.1) ∧
          AffineGlobalParent hu origin (physicalTime scale origin t) x := by
  obtain ⟨Λ, hΛ, hrecord⟩ := hu.exists_uniform_affineHighInput_recordedBundle
    (L := L) hν.le hduration hE hR hbudget hδ
  refine ⟨Λ, hΛ, ?_⟩
  intro horizon hh scale hscale floor bound M hM hMscale hcut S hS
  have hbound : 0 < bound := by dsimp only [bound]; positivity
  have hcharge : 0 < δ / (2 * bound) := div_pos hδ (mul_pos (by norm_num) hbound)
  obtain ⟨J, hJ⟩ := hrecord horizon hh scale hscale M hM hMscale hcut S hS
  refine ⟨J, ?_⟩
  intro origin horigin
  obtain ⟨events, hevents, hparents⟩ := hu.exists_energyBounded_highParent_of_highPairs
    (floor := floor) hν horigin hh hcharge (ownershipInputUniverse J)
  refine ⟨events, hevents, ?_⟩
  intro center e Ψ hclock hc he hframe hdet geom energy t ht hcross
  obtain ⟨P, hP, hmass⟩ := hJ origin center e Ψ horigin hclock hc he hframe hdet geom energy t ht hcross
  have hscale0 : 0 < (scale : ℝ) := zero_lt_one.trans_le (hΛ.trans hscale)
  have ht0 : 0 < t := by
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst t
      simp only [intervalIntegral.integral_same, abs_zero] at hcross
      linarith
    · exact h
  have hhit : origin < physicalTime scale origin t := by
    dsimp only [physicalTime]
    have h := mul_pos (sq_pos_of_pos (inv_pos.mpr hscale0)) ht0
    linarith
  have hU (z : OwnershipInteractionPacketIndex) (hz : z ∈ P) :
      z.2.1 ∈ ownershipInputUniverse J ∧ z.2.2 ∈ ownershipInputUniverse J :=
    ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst (hP z hz).1),
      Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd (hP z hz).1)⟩
  have hhigh (z : OwnershipInteractionPacketIndex) (hz : z ∈ P) :
      ownershipInputPacketAboveFloor floor z.2.1 ∨ ownershipInputPacketAboveFloor floor z.2.2 :=
    (hP z hz).2.2.2
  obtain ⟨second, Q, hQP, hQmass, x, hx, hcluster, hparent⟩ :=
    hparents (physicalTime scale origin t) ⟨hhit, (hclock ht).2⟩ P hU hhigh hmass
  exact ⟨P, hP, hmass, second, Q, hQP, hQmass, x, hx, hcluster, hparent⟩

end NavierStokes
