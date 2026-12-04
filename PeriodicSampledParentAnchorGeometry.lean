import PeriodicAffineCollarWitnessedSaturation
import PeriodicAffineSmoothConvectionRootCollars

open Set

namespace NavierStokes

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize

set_option maxHeartbeats 1200000 in
/-- The registered parent keeps the input labels of its actual interaction.
    Their corresponding output anchors lie in the same receiver chart. -/
theorem AffineSampledCollarChart.ParentAt.exists_centered_inputCollar
    {T ν scale reset level R cInput cOutput : ℝ} {u₀ : Space → Space}
    {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {d : AffineSampledCollarChart} {E : AffineSampledCollarSection}
    {events : Finset FloorTaylorEvent} {x : FloorTaylorEvent}
    (hParent : d.ParentAt E hu events scale reset level R x)
    (hScale : 0 < scale) (hInput : 0 < cInput) (hOutput : 0 < cOutput) (hPhase : 0 ≤ E.phaseRadius)
    (hInputScale : ∀ second : Bool, ∀ a ∈ periodicConvectionActiveGridLabels
      (E.symbols (if second then 1 else 0)) E.samples, cInput * scale ≤ periodicDyadicScale a.1)
    (hOutputScale : ∀ t ∈ Ioo d.left d.right, ∀ z ∈ E.outputAnchors d scale t,
      cOutput * scale ≤ periodicDyadicScale z.1) :
    ∃ t ∈ Ioo d.left d.right, ∃ second : Bool,
      let H := E.inputCollar d scale second t
      let J := if second then periodicConvectionActiveGridLabels (E.symbols 1) E.samples
        else periodicConvectionActiveGridLabels (E.symbols 0) E.samples
      x.1 = periodicConvectionGridOwnershipInputs H ∧ x.2 ∈ Ioc reset (d.clock scale t) ∧ H.Nonempty ∧
        ∀ a ∈ H, (∃ z ∈ E.outputAnchors d scale t, a ∈ periodicDiscreteConvectionInputCollar E.phaseRadius z J) ∧
          scale * ‖periodicPacketGridPoint a.2.1 - torusPoint (d.center t)‖ ≤
            E.receiverReach + (E.anchorRadius + E.phaseRadius * (cInput⁻¹ + cOutput⁻¹)) := by
  classical
  obtain ⟨_, t, ht, second, hCluster, hTime, hStrict, _⟩ := hParent
  let H := E.inputCollar d scale second t
  let J := if second then periodicConvectionActiveGridLabels (E.symbols 1) E.samples
    else periodicConvectionActiveGridLabels (E.symbols 0) E.samples
  let A := periodicConvectionActiveGridLabels (E.symbols 2) E.samples
  have hH : H.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have hx : x.1.Nonempty := hStrict.1
    change x.1 = periodicConvectionGridOwnershipInputs H at hCluster
    rw [hCluster, he] at hx
    simp [periodicConvectionGridOwnershipInputs] at hx
  refine ⟨t, ht, second, hCluster, hTime, hH, ?_⟩
  intro a ha
  change a ∈ (E.outputAnchors d scale t).biUnion
    (fun z => periodicDiscreteConvectionInputCollar E.phaseRadius z J) at ha
  obtain ⟨z, hz, haz⟩ := Finset.mem_biUnion.mp ha
  refine ⟨⟨z, hz, haz⟩, ?_⟩
  have hJ : ∀ a ∈ J, cInput * scale ≤ periodicDyadicScale a.1 := by
    cases second with
    | false => exact hInputScale false
    | true => exact hInputScale true
  have hNear := periodicDiscreteConvectionInputCollar_subset_rootNear hScale hInput hOutput hPhase
    (d.center t) A J hz (hOutputScale t ht z hz) hJ haz
  exact le_of_not_gt fun h =>
    (Finset.mem_sdiff.mp hNear).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hNear).1, h.le⟩)

#print axioms AffineSampledCollarChart.ParentAt.exists_centered_inputCollar

end NavierStokes
