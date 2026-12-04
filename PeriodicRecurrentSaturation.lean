import PeriodicSignedTransitionQueue
import PeriodicRecurrentBlockBudget

/-!
# Signed saturation for a static recurrent trace mask

For each hull the finite-block energy estimate selects its retained shell
sum. The signed queue tests those same cells. Its tolerance alternative
therefore yields the block energy bound for the final hull.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

local notation "PacketPoint" => PacketTorus × WaveVector
local notation "Register" => Finset FloorTaylorEvent
local notation "CellLabel" => Bool × (WaveVector × WaveVector × WaveVector)

set_option maxHeartbeats 2600000 in
/-- A fixed recurrent block with assigned traces has a finite signed
    saturation that either pays dissipation after reset or gives the
    energy estimate on the final static hull. -/
theorem SolvesOn.exists_signedTraceQueue_energy_or_payment {γ : Type*} {T ν r s ε : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀) (hmean : spatialMean u₀ = 0)
    (hr : 0 ≤ r) (hrs : r < s) (hs : s < T) (hε : 0 < ε) (m : ℕ) :
    ∃ L₀ : ℝ, ∃ hL₀ : 1 ≤ L₀, ∃ Cdiff ≥ (0 : ℝ), ∃ Cᵢ ≥ (0 : ℝ), ∃ Cₒ ≥ (0 : ℝ), ∃ Cₗ ≥ (0 : ℝ),
      ∃ N : ℕ, ∀ minimumCharge > (0 : ℝ),
      ∃ B > (0 : ℝ), ∃ frontier > (0 : ℝ), ∃ J : Finset OwnershipSpatialSourceIndex,
      let labels := ownershipRegistryInputLabels J
      ∃ records : Register, records.card ≤ 2 ^ labels.card ∧
        (∀ x ∈ records, x.1 ⊆ labels ∧ x.2 ∈ Ioc r s ∧ hu.ownershipInputClusterPower x.1 x.2 = frontier ∧
          ∀ t ∈ Ico r x.2, hu.ownershipInputClusterPower x.1 t < frontier) ∧
      let events := floorTaylorQueueEvents labels records r frontier (fun P => hu.ownershipInputClusterPower P r)
      ∀ (K : Finset ℤ) (E : Finset WaveVector), (0 : WaveVector) ∉ E →
      (∀ n, -n ∈ E ↔ n ∈ E) → (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) →
      ∀ (base : ℤ → Finset γ) (traces : FloorTaylorEvent → ℤ → Finset γ) (Ω : ℤ → γ → Set PacketPoint),
      let H := floorTaylorQueueHull base traces events
      ∀ (hΩ : ∀ active, ∀ k ∈ K, ∀ j ∈ H active k, (Ω k j).Nonempty),
      ∀ (A L : ℝ) (hA : 0 ≤ A) (hL : L₀ ≤ L) (x₀ : Space),
      let cells := periodicTransitionLabels L N
      ∀ (τ : CellLabel → ℝ), (∀ i ∈ cells, minimumCharge ≤ τ i) →
      ∀ initial : Register, initial ⊆ events →
      let ρ := periodicDyadicTraceCollar (zero_lt_one.trans_le (hL₀.trans hL)) Ω
      let a (active : Register) := periodicPairedSoftUnionMask K (H active) ρ A L
      let ha (active : Register) := periodicPairedSoftUnionMask_measurable K (H active) ρ A L
        (fun k hk j hj => periodicTraceCollar_measurable (periodicDyadicScale_pos k)
          (zero_lt_one.trans_le (hL₀.trans hL)) (hΩ active k hk j hj))
      let ha₁ (active : Register) := periodicPairedSoftUnionMask_abs_le_one K (H active) ρ (L := L) hA
      let Q (active : Register) := periodicDyadicAmbientAntiWick (a active) (ha active) (ha₁ active)
      let F (i : Fin 3) (t : ℝ) := periodicModeSynthesis E (fun n => velocityFourierCoeff (fun x => u (x, t)) n i)
      let D := periodicSpectralDerivative E
      let energy (active : Register) (t : ℝ) := ∑ i : Fin 3, (⟪Q active (F i t), F i t⟫_ℂ).re
      let dissipation (active : Register) := ∫ t in r..s, ∑ i : Fin 3, ∑ j : Fin 3,
        (⟪Q active (D j (F i t)), D j (F i t)⟫_ℂ).re
      let error := ((108 * Cdiff ^ 2) / L ^ m) * (cellEnergy x₀ u₀ / 2) +
        (s - r) * (Cᵢ * Real.exp (-(A * Real.exp (-3))) + Cₒ * Real.exp (-A) + Cₗ / L ^ m) + ε
      (∃ q ∈ Ioo r s, ν * (minimumCharge / 2) / B ≤ (dissipationMeasure T ν 0 u (Ioc r q)).toReal) ∨
        ∃ final ⊆ events, initial ⊆ final ∧ ∀ scale : ℝ, 0 ≤ scale →
          scale * (sSup (energy final '' Icc r s) + ν * dissipation final) ≤
            2 * (scale * (energy final r + 2 * (error + ∑ i ∈ cells, τ i))) := by
  classical
  obtain ⟨L₀, hL₀, Cdiff, hCdiff, Cᵢ, hCᵢ, Cₒ, hCₒ, Cₗ, hCₗ, hbudget⟩ :=
    hu.periodicTraceBlock_energy_le_tolerances (ι := γ) hν hu₀ hmean hr hrs.le hs m
  obtain ⟨N, hbudget⟩ := hbudget ε hε
  refine ⟨L₀, hL₀, Cdiff, hCdiff, Cᵢ, hCᵢ, Cₒ, hCₒ, Cₗ, hCₗ, N, ?_⟩
  intro minimumCharge hmin
  obtain ⟨B, hB, frontier, hfrontier, J, records, hcard, hrec, hqueue⟩ :=
    hu.exists_saturated_signedTransitionQueue hν hr hrs hs hmin N
  refine ⟨B, hB, frontier, hfrontier, J, records, hcard, hrec, ?_⟩
  intro events K E hE₀ hER hKE base traces Ω H hΩ A L hA hL x₀ cells τ hτ initial hinit
    ρ a ha ha₁ Q F D energy dissipation error
  let outer (count : ℕ) := (A + Real.log (2 + A * (count : ℝ)) + 4) * L
  let count := K.sup fun k => ((H events k).product (Finset.univ : Finset Bool)).card
  let Ereg := E ∪ (Finset.range N).biUnion (fun k => periodicDyadicBandModes (k : ℤ))
  have hEreg₀ : (0 : WaveVector) ∉ Ereg := by
    intro h
    rcases Finset.mem_union.mp h with hE | hull
    · exact hE₀ hE
    · obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hull
      exact periodicDyadicBandModes_zero_notMem (k : ℤ) hk
  have hcount (active : Register) (k : ℤ) (hk : k ∈ K) : ((H active k).product (Finset.univ : Finset Bool)).card ≤ count :=
    floorTaylorQueueHull_card_le K base traces events active k hk
  have hstate (active : Register) := hbudget K E hE₀ hER hKE (H active) Ω (hΩ active) count (hcount active)
    A L hA hL x₀ hEreg₀
  choose shells hS henergy using hstate
  let stage (active : Register) : PeriodicSignedTransitionStage K N Ereg :=
    { shells := shells active
      shellsBelow := fun k hk => Finset.mem_range.mp (hS active hk)
      shellsCovered := fun k hk n hn => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, hS active hk, hn⟩)
      mask := a active
      maskMeasurable := ha active
      maskBound := ha₁ active
      maskSupported := fun k hk z => if_neg hk
      core := periodicTraceCore K (H active) Ω L
      exterior := periodicTraceExterior K (H active) Ω (outer count)
      coreMeasurable := measurableSet_periodicTraceCore (hΩ active) L
      exteriorMeasurable := measurableSet_periodicTraceExterior (hΩ active) (outer count) }
  obtain ⟨history, hchain, hvalid, _, houtcome⟩ :=
    hqueue K Ereg hEreg₀ (fun k hk => (hKE k hk).trans Finset.subset_union_left)
      L stage τ hτ initial hinit
  let final := (initial :: history).getLast (by simp)
  rcases houtcome with hpass | ⟨i, hi, q, ⟨stop, hstop, hq, _, _, _⟩, hpay⟩
  · have hfinal : final ⊆ events := hvalid _ (List.getLast_mem _)
    have hchainMono : (initial :: history).IsChain (fun a b => a ⊆ b) := by
      apply hchain.imp
      rintro a b ⟨i, hi, q, hfirst, e, he, hne, hnew, htime, rfl⟩
      exact Finset.subset_insert _ _
    have hcontains (a : Register) (rest : List Register)
        (hc : (a :: rest).IsChain (fun a b => a ⊆ b)) : a ⊆ (a :: rest).getLast (by simp) := by
      induction rest generalizing a with
      | nil => exact fun _ h => h
      | cons b rest ih =>
        rw [List.getLast_cons_cons]
        obtain ⟨hab, hb⟩ := List.isChain_cons_cons.mp hc
        exact hab.trans (ih b hb)
    exact Or.inr ⟨final, hfinal, hcontains initial history hchainMono, fun scale hscale =>
      ((henergy final τ).2 hpass scale hscale).2⟩
  · have hbound := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hτ i hi) (by norm_num : (0 : ℝ) ≤ 2)) hν.le) hB.le
    exact Or.inl ⟨q, ⟨hq.1, hq.2.trans_le hstop.2⟩, hbound.trans hpay⟩

end NavierStokes
