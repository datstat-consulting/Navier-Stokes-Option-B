import PeriodicSignedTransition
import PeriodicFloorTaylorQueue

/-!
# Saturation of the signed transition registry

The stage fixes the shell cutoff and cell labels. At each insertion the
current static hull determines the actual signed cell tests. The queue
keeps the first-crossing certificate and the earlier event it inserts.
-/

open MeasureTheory Set

namespace NavierStokes

local notation "Phase" => PeriodicFramePhase
local notation "PacketPoint" => PacketTorus × WaveVector
local notation "CellLabel" => Bool × (WaveVector × WaveVector × WaveVector)
local notation "Register" => Finset FloorTaylorEvent

private noncomputable instance : DecidableEq FloorTaylorEvent := Classical.decEq _

/-- The mask and retained section for one state of the signed registry.
    The shell cutoff applies to every state of the stage. -/
structure PeriodicSignedTransitionStage (K : Finset ℤ) (N : ℕ) (E : Finset WaveVector) where
  shells : Finset ℕ
  shellsBelow : ∀ k ∈ shells, k < N
  shellsCovered : ∀ k ∈ shells, periodicDyadicBandModes (k : ℤ) ⊆ E
  mask : Phase → ℝ
  maskMeasurable : Measurable mask
  maskBound : ∀ z, |mask z| ≤ 1
  maskSupported : ∀ k ∉ K, ∀ z : PacketPoint, mask (k, z) = 0
  core : Set Phase
  exterior : Set Phase
  coreMeasurable : MeasurableSet core
  exteriorMeasurable : MeasurableSet exterior

noncomputable def PeriodicSignedTransitionStage.run {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector}
    (stage : PeriodicSignedTransitionStage K N E) (hE₀ : (0 : WaveVector) ∉ E)
    (u : Velocity) (r L : ℝ) : CellLabel → ℝ → ℝ :=
  let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
  let f (t : ℝ) := periodicSolenoidalSectionSignal E hE₀ (c t)
  let v (t : ℝ) := periodicLerayLocalizedSectionSignal E hE₀ stage.mask stage.maskMeasurable stage.maskBound (c t)
  periodicTransitionCellRun r L stage.shells f v stage.core stage.exterior stage.coreMeasurable stage.exteriorMeasurable

/-- A first-crossing alternative on a fixed event universe gives a finite
    queue. Each inserted input event remains active through termination. -/
theorem exists_signedCellQueue_of_crossings {ι : Type*} {r s frontier : ℝ}
    (labels : Finset OwnershipInputPacketIndex) (records : Register) (power : Finset OwnershipInputPacketIndex → ℝ)
    (inputModes : Finset WaveVector) (cells : Finset ι) (charge : Register → ι → ℝ → ℝ) (τ : ι → ℝ)
    (hreset : ∀ active i, i ∈ cells → charge active i r < τ i) (pays : ι → ℝ → Prop) :
    let events := floorTaylorQueueEvents labels records r frontier power
    let first (active : Register) (i : ι) (q : ℝ) :=
      ∃ stop ∈ Ioc r s, q ∈ Ioo r stop ∧ (∃ j ∈ cells, τ j < charge active j stop) ∧
        charge active i q = τ i ∧ ∀ j ∈ cells, ∀ t ∈ Ico r q, charge active j t < τ j
    let step (active next : Register) :=
      ∃ i ∈ cells, ∃ q, first active i q ∧ ∃ e ∈ events, e.1.Nonempty ∧
        (∀ j ∈ e.1, j ∉ floorTaylorQueueMarks active ∧ (ownershipInputPacketModes j ∩ inputModes).Nonempty) ∧
        (e.2 = r ∨ e.2 ∈ Ioo r q) ∧ next = insert e active
    (∀ active ⊆ events, ∀ stop ∈ Ioc r s, (∃ j ∈ cells, τ j < charge active j stop) →
      ∃ i ∈ cells, ∃ q ∈ Ioo r stop, charge active i q = τ i ∧
        (∀ j ∈ cells, ∀ t ∈ Ico r q, charge active j t < τ j) ∧
        (pays i q ∨ ∃ P ⊆ labels, P.Nonempty ∧
          (∀ j ∈ P, j ∉ floorTaylorQueueMarks active ∧ (ownershipInputPacketModes j ∩ inputModes).Nonempty) ∧
          (frontier ≤ power P ∨ ∃ t ∈ Ioo r q, (P, t) ∈ records))) →
    ∀ initial ⊆ events, ∃ history : List Register,
      let final := (initial :: history).getLast (by simp)
      (initial :: history).IsChain step ∧ (∀ active ∈ initial :: history, active ⊆ events) ∧
      (∀ active ∈ initial :: history, active ⊆ final) ∧ history.length ≤ events.card - initial.card ∧
      ((∀ i ∈ cells, ∀ q ∈ Icc r s, charge final i q ≤ τ i) ∨ ∃ i ∈ cells, ∃ q, first final i q ∧ pays i q) := by
  classical
  intro events first step hcross initial hinit
  let valid (active : Register) := active ⊆ events
  let terminal (active : Register) := (∀ i ∈ cells, ∀ q ∈ Icc r s, charge active i q ≤ τ i) ∨
    ∃ i ∈ cells, ∃ q, first active i q ∧ pays i q
  have advance (active : Register) (hactive : valid active) :
      terminal active ∨ ∃ next, step active next ∧ valid next ∧ active.card < next.card := by
    by_cases hbad : ∃ stop ∈ Icc r s, ∃ j ∈ cells, τ j < charge active j stop
    · obtain ⟨stop, hstop, j, hj, hbad⟩ := hbad
      have hstop' : stop ∈ Ioc r s := ⟨lt_of_le_of_ne hstop.1 (fun he =>
        (hreset active j hj).not_gt (he.symm ▸ hbad)), hstop.2⟩
      obtain ⟨i, hi, q, hq, hhit, hfirst, hresult⟩ := hcross active hactive stop hstop' ⟨j, hj, hbad⟩
      have hfirst' : first active i q := ⟨stop, hstop', hq, ⟨j, hj, hbad⟩, hhit, hfirst⟩
      rcases hresult with hpay | ⟨P, hP, hne, hnew, hrecord⟩
      · exact Or.inl (Or.inr ⟨i, hi, q, hfirst', hpay⟩)
      · have htime : ∃ t : ℝ, (P, t) ∈ events ∧ (t = r ∨ t ∈ Ioo r q) := by
          rcases hrecord with hreset' | ⟨t, ht, hrec⟩
          · exact ⟨r, Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hP, hreset'⟩, rfl⟩), Or.inl rfl⟩
          · exact ⟨t, Finset.mem_union_left _ hrec, Or.inr ht⟩
        obtain ⟨t, ht, htime⟩ := htime
        have hfresh : (P, t) ∉ active := by
          intro h
          obtain ⟨j, hj⟩ := hne
          exact (hnew j hj).1 (Finset.mem_biUnion.mpr ⟨(P, t), h, hj⟩)
        refine Or.inr ⟨insert (P, t) active, ⟨i, hi, q, hfirst', (P, t), ht, hne, hnew, htime, rfl⟩,
          Finset.insert_subset ht hactive, ?_⟩
        rw [Finset.card_insert_of_notMem hfresh]
        exact Nat.lt_succ_self _
    · exact Or.inl (Or.inl (fun i hi q hq => le_of_not_gt (fun h => hbad ⟨q, hq, i, hi, h⟩)))
  obtain ⟨history, hchain, hvalid, hterminal, hlength⟩ := exists_finite_saturation_chain Finset.card events.card
    valid terminal step (fun _ ha => Finset.card_le_card ha) advance initial hinit
  have hmono : (initial :: history).IsChain (fun a b => a ⊆ b) := by
    apply hchain.imp
    rintro a b ⟨i, hi, q, hfirst, e, he, hne, hnew, htime, rfl⟩
    exact Finset.subset_insert _ _
  have hcontains (a : Register) (rest : List Register) (hc : (a :: rest).IsChain (fun a b => a ⊆ b)) :
      ∀ b ∈ a :: rest, b ⊆ (a :: rest).getLast (by simp) := by
    induction rest generalizing a with
    | nil => rintro b hb; obtain rfl := List.mem_singleton.mp hb; exact fun _ h => h
    | cons b rest ih =>
      obtain ⟨hab, hb⟩ := List.isChain_cons_cons.mp hc
      intro x hx
      rw [List.getLast_cons_cons]
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hab.trans (ih b hb b (by simp))
      · exact ih b hb x hx
  exact ⟨history, hchain, hvalid, hcontains initial history hmono, hlength, hterminal⟩

set_option maxHeartbeats 2300000 in
/-- The signed transition queue terminates with all its cells within
    tolerance on the block, or with a physical payment at its final
    first crossing. Every strict insertion uses the same finite event
    universe selected before the stage masks. -/
theorem SolvesOn.exists_saturated_signedTransitionQueue {T ν r s minimumCharge : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hr : 0 ≤ r) (hrs : r < s) (hs : s < T) (hmin : 0 < minimumCharge) (N : ℕ) :
    ∃ B > (0 : ℝ), ∃ frontier > (0 : ℝ), ∃ J : Finset OwnershipSpatialSourceIndex,
      let labels := ownershipRegistryInputLabels J
      ∃ records : Register, records.card ≤ 2 ^ labels.card ∧
        (∀ x ∈ records, x.1 ⊆ labels ∧ x.2 ∈ Ioc r s ∧ hu.ownershipInputClusterPower x.1 x.2 = frontier ∧
          ∀ t ∈ Ico r x.2, hu.ownershipInputClusterPower x.1 t < frontier) ∧
        let events := floorTaylorQueueEvents labels records r frontier (fun P => hu.ownershipInputClusterPower P r)
        ∀ (K : Finset ℤ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E),
        (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) → ∀ L : ℝ,
        ∀ (stage : Register → PeriodicSignedTransitionStage K N E),
        let cells := periodicTransitionLabels L N
        let run (active : Register) := (stage active).run hE₀ u r L
        ∀ (τ : CellLabel → ℝ), (∀ i ∈ cells, minimumCharge ≤ τ i) →
        let first (active : Register) (i : CellLabel) (q : ℝ) :=
          ∃ stop ∈ Ioc r s, q ∈ Ioo r stop ∧ (∃ j ∈ cells, τ j < |run active j stop|) ∧
            |run active i q| = τ i ∧ ∀ j ∈ cells, ∀ t ∈ Ico r q, |run active j t| < τ j
        let step (active next : Register) :=
          ∃ i ∈ cells, ∃ q, first active i q ∧ ∃ e ∈ events, e.1.Nonempty ∧
            (∀ j ∈ e.1, j ∉ floorTaylorQueueMarks active ∧
              (ownershipInputPacketModes j ∩ retainedRegistryInputModes N E).Nonempty) ∧
            (e.2 = r ∨ e.2 ∈ Ioo r q) ∧ next = insert e active
        ∀ (initial : Register), initial ⊆ events →
          ∃ history : List Register,
            let final := (initial :: history).getLast (by simp)
            (initial :: history).IsChain step ∧ (∀ active ∈ initial :: history, active ⊆ events) ∧
            history.length ≤ events.card - initial.card ∧
            ((∀ i ∈ cells, ∀ q ∈ Icc r s, |run final i q| ≤ τ i) ∨
              ∃ i ∈ cells, ∃ q, first final i q ∧
                ν * (τ i / 2) / B ≤ (dissipationMeasure T ν 0 u (Ioc r q)).toReal) := by
  classical
  obtain ⟨B, hB, frontier, hfrontier, J, records, hcard, hrec, hfind⟩ :=
    hu.exists_signedTransition_crossing_registry hν hr hrs hs hmin N
  refine ⟨B, hB, frontier, hfrontier, J, records, hcard, hrec, ?_⟩
  intro events K E hE₀ hK L stage cells run τ hτ first step initial hinit
  let pays (i : CellLabel) (q : ℝ) := ν * (τ i / 2) / B ≤ (dissipationMeasure T ν 0 u (Ioc r q)).toReal
  have hreset (active : Register) (j : CellLabel) (hj : j ∈ cells) : |run active j r| < τ j := by
    rw [show run active j r = 0 from intervalIntegral.integral_same, abs_zero]
    exact hmin.trans_le (hτ j hj)
  obtain ⟨history, hchain, hvalid, _, hlength, hterminal⟩ :=
    exists_signedCellQueue_of_crossings (s := s) (frontier := frontier) (ownershipRegistryInputLabels J) records
      (fun P => hu.ownershipInputClusterPower P r) (retainedRegistryInputModes N E) cells
      (fun active i q => |run active i q|) τ hreset pays (fun active _ _ hstop hbad =>
        let C := stage active
        hfind K C.shells C.shellsBelow E hE₀ hK C.shellsCovered C.mask C.maskMeasurable C.maskBound C.maskSupported
          L C.core C.exterior C.coreMeasurable C.exteriorMeasurable τ hτ (floorTaylorQueueMarks active) hstop hbad) initial hinit
  exact ⟨history, hchain, hvalid, hlength, hterminal⟩

end NavierStokes
