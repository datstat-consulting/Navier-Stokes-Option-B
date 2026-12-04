import PeriodicUniformInputParent
import AnnularRecurrentWindow

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

/-- The input universe of the spatial pairs actually used by a charge is
    exactly the input cluster of that charge. -/
theorem ownershipInputUniverse_image_eq_recurrentOwnershipInputs
    (K : Finset OwnershipInteractionPacketIndex) :
    ownershipInputUniverse (K.image fun z => z.2) = recurrentOwnershipInputs K := by
  classical
  simp only [ownershipInputUniverse, recurrentOwnershipInputs, Finset.image_image, Function.comp_def]

set_option maxHeartbeats 4000000 in
/-- Preassign one first-hit parent per possible finite spatial subfamily.
    A charged bundle then has a parent for its own input cluster, rather
    than for the union of all packets in the ambient source list. -/
theorem SolvesOn.exists_uniform_ownership_subset_parents
    {T ν r horizon d E : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p)
    (hr : 0 ≤ r) (hh : horizon < T) (hd : 0 < d) (hE : 0 < E)
    (J : Finset OwnershipSpatialSourceIndex)
    (hcap : ∀ t ∈ Icc r horizon, cellIntegral 0 (gradientSquared (fun x => u (x, t))) ≤ E) :
    ∃ events : Finset FloorTaylorEvent,
      ∀ {a q : ℝ}, r ≤ a → a < q → q ≤ horizon →
      ∀ K : Finset OwnershipInteractionPacketIndex,
      (∀ z ∈ K, z.2 ∈ J) →
      d ^ 2 ≤ ∑ z ∈ K, ‖∫ t in Ioc a q,
        ⟪ownershipInteractionPacketAtom (r := a) (s := q) z t,
          normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2 →
      ∃ x ∈ events, x.1 = recurrentOwnershipInputs K ∧ AffineGlobalParent hu r q x := by
  classical
  let parents (I : Finset OwnershipSpatialSourceIndex) :=
    Classical.choose (hu.exists_uniform_ownership_input_parent hr hh hd hE I hcap)
  have hparents (I : Finset OwnershipSpatialSourceIndex) :=
    Classical.choose_spec (hu.exists_uniform_ownership_input_parent hr hh hd hE I hcap)
  let events := J.powerset.biUnion parents
  refine ⟨events, ?_⟩
  intro a q hra haq hqh K hK hmass
  let I := K.image fun z => z.2
  have hIJ : I ⊆ J := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    exact hK w hw
  have hKI (z : OwnershipInteractionPacketIndex) (hz : z ∈ K) : z.2 ∈ I :=
    Finset.mem_image.mpr ⟨z, hz, rfl⟩
  obtain ⟨x, hx, hcluster, hparent⟩ := (hparents I).2 hra haq hqh K hKI hmass
  refine ⟨x, Finset.mem_biUnion.mpr ⟨I, Finset.mem_powerset.mpr hIJ, hx⟩, ?_, hparent⟩
  exact hcluster.trans (ownershipInputUniverse_image_eq_recurrentOwnershipInputs K)

end NavierStokes
