import PeriodicScaleReducedSaturation
import PeriodicAggregateSaturation
import PeriodicFloorHullRetention
import PeriodicCanonicalTrace

/-!
# Payment from a retained terminal detector

The terminal Fourier visit determines the gap above the reset energy.
Choose the collar parameters and tolerances within that gap, then rule
out a final static hull whose signed work remains within tolerance.
-/

open MeasureTheory Set

namespace NavierStokes

local notation "PacketPoint" => PacketTorus × WaveVector
local notation "Register" => Finset FloorTaylorEvent
local notation "CellLabel" => Bool × (WaveVector × WaveVector × WaveVector)

set_option maxHeartbeats 3600000 in
/-- A retained terminal visit above the reset energy forces a payment after
    reset. The width, cutoff and common charge are fixed before the trace
    hull. Choose the amplitude after its seed collars are available. -/
theorem SolvesOn.exists_rootScale_signedTraceQueue_payment_at_terminal_visit
    {γ : Type*} {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀)
    (hmean : spatialMean u₀ = 0) :
    ∃ C > (0 : ℝ), ∀ {basePoint : Space} (w : FourierFrontierInterval (T := T) (ν := ν) u basePoint),
      ∀ {r scale R floor reset : ℝ}, 0 ≤ r → r < w.paid.right → 1 ≤ scale → 0 < R →
      w.paid.scale ≤ R * scale → 4 * floor ≤ w.parameter ^ 3 →
      scale * highVelocityEnergy (fun x => u (x, r)) floor ≤ reset →
      ∀ m : ℕ, 0 < m →
      let detector := fourierFrontierEnergy ν / R / 4
      let B := 3072 * R
      reset < detector →
      ∃ cover : Finset ℤ,
        (∀ k ∈ cover, floor ≤ periodicDyadicScale k ∧ 4 * periodicDyadicScale k ≤ B * scale) ∧
        (∀ n ∈ w.output, ∀ k, n ∈ periodicDyadicBandModes k → k ∈ cover) ∧
      ∃ L ≥ (1 : ℝ), ∃ charge > (0 : ℝ), ∃ M > (0 : ℝ), ∃ cut : ℕ,
        4 * periodicDyadicScale ((cut + 3 : ℕ) : ℤ) ≤ 64 * max 1 B * (scale * Real.sqrt scale) ∧
      ∃ frontier > (0 : ℝ), ∃ J : Finset OwnershipSpatialSourceIndex,
        let labels := ownershipRegistryInputLabels J
        ∃ records : Register, records.card ≤ 2 ^ labels.card ∧
        (∀ x ∈ records, x.1 ⊆ labels ∧ x.2 ∈ Ioc r w.paid.right ∧ hu.ownershipInputClusterPower x.1 x.2 = frontier ∧
          ∀ t ∈ Ico r x.2, hu.ownershipInputClusterPower x.1 t < frontier) ∧
        let events := floorTaylorQueueEvents labels records r frontier (fun P => hu.ownershipInputClusterPower P r)
        ∀ (K : Finset ℤ), cover ⊆ K → (∀ k ∈ K, floor ≤ periodicDyadicScale k) →
        (∀ k ∈ K, 4 * periodicDyadicScale k ≤ B * scale) →
        ∀ (E : Finset WaveVector), w.output ⊆ E → (0 : WaveVector) ∉ E →
        (∀ n, -n ∈ E ↔ n ∈ E) → (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) →
        ∀ (base : ℤ → Finset γ), (∀ k ∈ cover, (base k).Nonempty) →
        ∀ (traces : FloorTaylorEvent → ℤ → Finset γ) (Ω : ℤ → γ → Set PacketPoint),
        let H := floorTaylorQueueHull base traces events
        (∀ active, ∀ k ∈ K, ∀ j ∈ H active k, (Ω k j).Nonempty) →
        ∃ A₀ ≥ (0 : ℝ), ∀ A ≥ A₀, ∀ initial ⊆ events,
          ∃ q ∈ Ioo r w.paid.right,
            ν * (charge / 2) / (C * (B ^ 2 * Real.sqrt B) * Real.sqrt detector) ≤
              (dissipationMeasure T ν 0 u (Ioc r q)).toReal ∨
            ν * ((charge / (2 * scale)) / 2) / M ≤ (dissipationMeasure T ν 0 u (Ioc r q)).toReal := by
  classical
  obtain ⟨C, hC, hqueue⟩ := hu.exists_scaleReduced_signedTraceQueue_energy_or_payment (γ := γ) hν hu₀ hmean
  refine ⟨C, hC, ?_⟩
  intro basePoint w r scale R floor reset hr hrs hscale hR hband hfloor hreset m hm detector B hgap
  let s := w.paid.right
  let gap := (detector - reset) / 2
  let ε := gap / (2 * scale)
  have hscale₀ : 0 < scale := zero_lt_one.trans_le hscale
  have hdetector : 0 < detector := div_pos (div_pos (fourierFrontierEnergy_pos hν) hR) (by norm_num)
  have hgap₀ : 0 < gap := div_pos (sub_pos.mpr hgap) (by norm_num)
  have hε : 0 < ε := div_pos hgap₀ (by positivity)
  have hεgap : scale * ε < gap := by
    rw [show scale * ε = gap / 2 by dsimp only [ε]; field_simp [hscale₀.ne']]
    exact half_lt_self hgap₀
  obtain ⟨cover, hcoverBounds, hcover, hseed⟩ := w.exists_rootScale_terminal_seed hu hν hR hscale₀ hband hfloor
  obtain ⟨L₀, hL₀, Cdiff, hCdiff, Cᵢ, hCᵢ, Cₒ, hCₒ, Cₗ, hCₗ, N, hstage⟩ :=
    hqueue hr hrs w.paid.rightLtTerminal hε m hscale (show 0 < B by dsimp only [B]; positivity)
      (Real.sqrt_pos.mpr hdetector) hreset
  obtain ⟨L, hL, hL₀L, hbudget⟩ := exists_pairedSoftUnion_registry_budget hm
    (length := s - r) (energy := cellEnergy 0 u₀) (B := 1) (Cdiff := Cdiff) (Cᵢ := Cᵢ)
    (Cₒ := Cₒ) (Cₗ := Cₗ) (cIn := 3) (cOut := 1) (absorb := L₀)
    (sub_nonneg.mpr hrs.le) (cellEnergy_nonneg 0 u₀) zero_le_one hCₗ zero_lt_one hscale₀ hεgap
  obtain ⟨τphys, hτphys, Aenergy, hAenergy, hbudget⟩ := hbudget N
  let charge := scale * τphys
  have hcharge : 0 < charge := mul_pos hscale₀ hτphys
  obtain ⟨M, hM, cut, hcut, frontier, hfrontier, J, records, hcard, hrec, hrun⟩ := hstage charge hcharge
  refine ⟨cover, hcoverBounds, hcover, L, hL, charge, hcharge, M, hM, cut, hcut,
    frontier, hfrontier, J, records, hcard, hrec, ?_⟩
  intro events K hK hKM hKB E hDE hE₀ hER hKE base hbase traces Ω H hΩ
  obtain ⟨Aseed, hAseed, hterminal⟩ := hseed K hK base hbase traces events Ω hΩ L (zero_lt_one.trans_le hL)
  refine ⟨max Aseed Aenergy, hAseed.trans (le_max_left _ _), ?_⟩
  intro A hA initial hinit
  have hAA := (le_max_left Aseed Aenergy).trans hA
  have hAAenergy := (le_max_right Aseed Aenergy).trans hA
  have hsmall := hbudget A hAAenergy
  let cells := periodicTransitionLabels L N
  let error := ((108 * Cdiff ^ 2) / L ^ m) * (cellEnergy 0 u₀ / 2) +
    (s - r) * (Cᵢ * Real.exp (-(A * Real.exp (-3))) + Cₒ * Real.exp (-A) + Cₗ / L ^ m) + ε
  have hsmall' : scale * (error + ∑ _ ∈ cells, τphys) < gap := by
    simpa only [error, cells, mul_one, one_mul] using hsmall
  have htotal : reset + 2 * (scale * error + ∑ _ ∈ cells, charge) < detector := by
    dsimp only [charge]
    rw [← Finset.mul_sum, ← mul_add]
    linarith only [hsmall', show 2 * gap = detector - reset by dsimp only [gap]; ring]
  have hcap : reset + 2 * (scale * error + ∑ _ ∈ cells, charge) ≤ (Real.sqrt detector) ^ 2 := by
    rw [Real.sq_sqrt hdetector.le]
    exact htotal.le
  rcases hrun K hKM hKB E hE₀ hER hKE base traces Ω hΩ A L (hAseed.trans hAA) hL₀L 0
    (fun _ => charge) (fun _ _ => le_rfl) hcap initial hinit with hpay | ⟨final, _, _, hfinal, _, _⟩
  · exact hpay
  · exact ((hterminal A hAA E hDE hE₀ final).not_gt (hfinal.trans_lt htotal)).elim

/-- A common total-work frontier forces a payment at a retained terminal
    visit when the marked input bands are covered at every queue state.
    The resulting amount is independent of the registry size, interval
    length, and root scale. -/
theorem SolvesOn.exists_rootScale_totalWork_payment_at_terminal_visit
    {γ : Type*} {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀)
    (hmean : spatialMean u₀ = 0) :
    ∃ C > (0 : ℝ), ∀ {basePoint : Space} (w : FourierFrontierInterval (T := T) (ν := ν) u basePoint),
      ∀ {r scale R floor reset charge : ℝ}, 0 ≤ r → r < w.paid.right → 1 ≤ scale → 0 < R → 0 < charge →
      w.paid.scale ≤ R * scale → 4 * floor ≤ w.parameter ^ 3 →
      scale * highVelocityEnergy (fun x => u (x, r)) floor ≤ reset →
      ∀ m : ℕ, 0 < m →
      let detector := fourierFrontierEnergy ν / R / 4
      let B := 3072 * R
      reset + 2 * charge < detector →
      ∃ cover : Finset ℤ,
        (∀ k ∈ cover, floor ≤ periodicDyadicScale k ∧ 4 * periodicDyadicScale k ≤ B * scale) ∧
        (∀ n ∈ w.output, ∀ k, n ∈ periodicDyadicBandModes k → k ∈ cover) ∧
      ∃ L ≥ (1 : ℝ), ∃ N : ℕ, ∃ cut : ℕ,
        4 * periodicDyadicScale ((cut + 3 : ℕ) : ℤ) ≤ 64 * max 1 B * (scale * Real.sqrt scale) ∧
      ∃ frontier > (0 : ℝ), ∃ J : Finset OwnershipSpatialSourceIndex,
        let labels := ownershipRegistryInputLabels J
        ∃ records : Register, records.card ≤ 2 ^ labels.card ∧
        (∀ x ∈ records, x.1 ⊆ labels ∧ x.2 ∈ Ioc r w.paid.right ∧ hu.ownershipInputClusterPower x.1 x.2 = frontier ∧
          ∀ t ∈ Ico r x.2, hu.ownershipInputClusterPower x.1 t < frontier) ∧
        let events := floorTaylorQueueEvents labels records r frontier (fun P => hu.ownershipInputClusterPower P r)
        ∀ (K : Finset ℤ), cover ⊆ K → (∀ k ∈ K, floor ≤ periodicDyadicScale k) →
        (∀ k ∈ K, 4 * periodicDyadicScale k ≤ B * scale) →
        ∀ (E : Finset WaveVector), w.output ⊆ E → (0 : WaveVector) ∉ E →
        (∀ n, -n ∈ E ↔ n ∈ E) → (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) →
        let Ereg := E ∪ (Finset.range N).biUnion (fun k => periodicDyadicBandModes (k : ℤ))
        let inputModes := retainedRegistryInputModes (cut + 3) Ereg
        ∀ (base : ℤ → Finset γ), (∀ k ∈ cover, (base k).Nonempty) →
        ∀ (traces : FloorTaylorEvent → ℤ → Finset γ) (Ω : ℤ → γ → Set PacketPoint),
        let H := floorTaylorQueueHull base traces events
        (∀ active, ∀ k ∈ K, ∀ j ∈ H active k, (Ω k j).Nonempty) →
        (∀ active ⊆ events, ∀ j ∈ floorTaylorQueueMarks active, j ∈ labels →
          ∀ n ∈ inputModes ∩ ownershipInputPacketModes j, ∀ k,
          n ∈ periodicDyadicBandModes k → k ∈ K ∧ (H active k).Nonempty) →
        ∃ A₀ ≥ (0 : ℝ), ∀ A ≥ A₀, ∀ initial ⊆ events,
          ∃ q ∈ Ioo r w.paid.right, ν * (charge / 4) / (C * (B ^ 2 * Real.sqrt B) * Real.sqrt detector) ≤
            (dissipationMeasure T ν 0 u (Ioc r q)).toReal := by
  classical
  obtain ⟨C, hC, hqueue⟩ := hu.exists_totalWork_signedTraceQueue_energy_or_payment (γ := γ) hν hu₀ hmean
  refine ⟨C, hC, ?_⟩
  intro basePoint w r scale R floor reset charge hr hrs hscale hR hcharge hband hfloor hreset m hm detector B hgap
  let s := w.paid.right
  let gap := (detector - (reset + 2 * charge)) / 2
  let ε := gap / (2 * scale)
  have hscale₀ : 0 < scale := zero_lt_one.trans_le hscale
  have hdetector : 0 < detector := div_pos (div_pos (fourierFrontierEnergy_pos hν) hR) (by norm_num)
  have hgap₀ : 0 < gap := div_pos (sub_pos.mpr hgap) (by norm_num)
  have hε : 0 < ε := div_pos hgap₀ (by positivity)
  have hεgap : scale * ε < gap := by
    rw [show scale * ε = gap / 2 by dsimp only [ε]; field_simp [hscale₀.ne']]
    exact half_lt_self hgap₀
  obtain ⟨cover, hcoverBounds, hcover, hseed⟩ := w.exists_rootScale_terminal_seed hu hν hR hscale₀ hband hfloor
  obtain ⟨L₀, hL₀, Cdiff, hCdiff, Cᵢ, hCᵢ, Cₒ, hCₒ, Cₗ, hCₗ, N, cut, hcut, deficit, hdeficit,
    frontier, hfrontier, J, records, hcard, hrec, hrun⟩ :=
    hqueue hr hrs w.paid.rightLtTerminal hε m hscale (show 0 < B by dsimp only [B]; positivity)
      (Real.sqrt_pos.mpr hdetector) hcharge hreset
  obtain ⟨L, hL, hL₀L, hbudget⟩ := exists_pairedSoftUnion_registry_budget hm
    (length := s - r) (energy := cellEnergy 0 u₀) (B := 1) (Cdiff := Cdiff) (Cᵢ := Cᵢ)
    (Cₒ := Cₒ) (Cₗ := Cₗ) (cIn := 3) (cOut := 1) (absorb := L₀)
    (sub_nonneg.mpr hrs.le) (cellEnergy_nonneg 0 u₀) zero_le_one hCₗ zero_lt_one hscale₀ hεgap
  obtain ⟨τ, hτ, Aenergy, hAenergy, hbudget⟩ := hbudget 0
  refine ⟨cover, hcoverBounds, hcover, L, hL, N, cut, hcut, frontier, hfrontier, J, records, hcard, hrec, ?_⟩
  intro events K hK hKM hKB E hDE hE₀ hER hKE Ereg inputModes base hbase traces Ω H hΩ hpacketCover
  have hEreg₀ : (0 : WaveVector) ∉ Ereg := by
    intro h
    rcases Finset.mem_union.mp h with hE | hull
    · exact hE₀ hE
    · obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hull
      exact periodicDyadicBandModes_zero_notMem (k : ℤ) hk
  let ρ := periodicDyadicTraceCollar (zero_lt_one.trans_le hL) Ω
  let P (active : Register) := floorTaylorQueueMarks active ∩ ownershipRegistryInputLabels J
  have hρ (active : Register) (_ : active ∈ events.powerset) (k : ℤ) (hk : k ∈ K) (j : γ) (hj : j ∈ H active k) :
      Measurable (ρ k j) := periodicTraceCollar_measurable (periodicDyadicScale_pos k) (zero_lt_one.trans_le hL) (hΩ active k hk j hj)
  have hpacket (active : Register) (hactive : active ∈ events.powerset) (j : OwnershipInputPacketIndex)
      (hj : j ∈ P active) (n : WaveVector) (hn : n ∈ inputModes ∩ ownershipInputPacketModes j)
      (k : ℤ) (hk : n ∈ periodicDyadicBandModes k) : k ∈ K ∧ (H active k).Nonempty :=
    hpacketCover active (Finset.mem_powerset.mp hactive) j (Finset.mem_inter.mp hj).1 (Finset.mem_inter.mp hj).2 n hn k hk
  obtain ⟨Apacket, hApacket, hretain⟩ := exists_pairedSoftUnion_amplitude_retains_supported_packets events.powerset
    K Ereg inputModes hEreg₀ (Finset.filter_subset _ _) H P ρ L hρ hpacket hdeficit
  obtain ⟨Aseed, hAseed, hterminal⟩ := hseed K hK base hbase traces events Ω hΩ L (zero_lt_one.trans_le hL)
  refine ⟨max Aseed (max Aenergy Apacket), hAseed.trans (le_max_left _ _), ?_⟩
  intro A hA initial hinit
  have hAA := (le_max_left Aseed (max Aenergy Apacket)).trans hA
  have hAAenergy := ((le_max_left Aenergy Apacket).trans (le_max_right Aseed (max Aenergy Apacket))).trans hA
  have hAApacket := ((le_max_right Aenergy Apacket).trans (le_max_right Aseed (max Aenergy Apacket))).trans hA
  let error := ((108 * Cdiff ^ 2) / L ^ m) * (cellEnergy 0 u₀ / 2) +
    (s - r) * (Cᵢ * Real.exp (-(A * Real.exp (-3))) + Cₒ * Real.exp (-A) + Cₗ / L ^ m) + ε
  have hsmall : scale * (error + ∑ _ ∈ periodicTransitionLabels L 0, τ) < gap := by
    simpa only [error, mul_one, one_mul] using hbudget A hAAenergy
  have herr : scale * error < gap := (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => hτ.le)) hscale₀.le).trans_lt hsmall
  have htotal : reset + 2 * (scale * error + charge) < detector := by
    linarith only [herr, show 2 * gap = detector - (reset + 2 * charge) by dsimp only [gap]; ring]
  have hcap : reset + 2 * (scale * error + charge) ≤ (Real.sqrt detector) ^ 2 := by
    rw [Real.sq_sqrt hdetector.le]
    exact htotal.le
  rcases hrun K hKM hKB E hE₀ hER hKE base traces Ω hΩ A L (hAseed.trans hAA) hL₀L 0 hEreg₀
    (fun active hactive j hj hlabel => hretain A hAApacket active (Finset.mem_powerset.mpr hactive)
      j (Finset.mem_inter.mpr ⟨hj, hlabel⟩)) hcap initial hinit with hpay | ⟨final, _, _, hfinal, _, _⟩
  · exact hpay
  · exact ((hterminal A hAA E hDE hE₀ final).not_gt (hfinal.trans_lt htotal)).elim

/-- Canonical event traces give the same fixed-frontier payment when the
    retained Fourier supports of the event universe lie in the admissible
    shells. The traces and their marked-packet shoulders are constructed
    from the packet labels. -/
theorem SolvesOn.exists_rootScale_canonicalTotalWork_payment_at_terminal_visit
    {γ : Type*} {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀)
    (hmean : spatialMean u₀ = 0) :
    ∃ C > (0 : ℝ), ∀ {basePoint : Space} (w : FourierFrontierInterval (T := T) (ν := ν) u basePoint),
      ∀ {r scale R floor reset charge : ℝ}, 0 ≤ r → r < w.paid.right → 1 ≤ scale → 0 < R → 0 < charge →
      w.paid.scale ≤ R * scale → 4 * floor ≤ w.parameter ^ 3 →
      scale * highVelocityEnergy (fun x => u (x, r)) floor ≤ reset →
      ∀ m : ℕ, 0 < m →
      let detector := fourierFrontierEnergy ν / R / 4
      let B := 3072 * R
      reset + 2 * charge < detector →
      ∃ cover : Finset ℤ,
        (∀ k ∈ cover, floor ≤ periodicDyadicScale k ∧ 4 * periodicDyadicScale k ≤ B * scale) ∧
        (∀ n ∈ w.output, ∀ k, n ∈ periodicDyadicBandModes k → k ∈ cover) ∧
      ∃ L ≥ (1 : ℝ), ∃ N : ℕ, ∃ cut : ℕ,
        4 * periodicDyadicScale ((cut + 3 : ℕ) : ℤ) ≤ 64 * max 1 B * (scale * Real.sqrt scale) ∧
      ∃ frontier > (0 : ℝ), ∃ J : Finset OwnershipSpatialSourceIndex,
        let labels := ownershipRegistryInputLabels J
        ∃ records : Register, records.card ≤ 2 ^ labels.card ∧
        (∀ x ∈ records, x.1 ⊆ labels ∧ x.2 ∈ Ioc r w.paid.right ∧ hu.ownershipInputClusterPower x.1 x.2 = frontier ∧
          ∀ t ∈ Ico r x.2, hu.ownershipInputClusterPower x.1 t < frontier) ∧
        let events := floorTaylorQueueEvents labels records r frontier (fun P => hu.ownershipInputClusterPower P r)
        ∀ (K : Finset ℤ), cover ⊆ K → (∀ k ∈ K, floor ≤ periodicDyadicScale k) →
        (∀ k ∈ K, 4 * periodicDyadicScale k ≤ B * scale) →
        ∀ (E : Finset WaveVector), w.output ⊆ E → (0 : WaveVector) ∉ E →
        (∀ n, -n ∈ E ↔ n ∈ E) → (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) →
        let Ereg := E ∪ (Finset.range N).biUnion (fun k => periodicDyadicBandModes (k : ℤ))
        let inputModes := retainedRegistryInputModes (cut + 3) Ereg
        (∀ j ∈ floorTaylorQueueMarks events, ∀ n ∈ inputModes ∩ ownershipInputPacketModes j,
          ∀ k, n ∈ periodicDyadicBandModes k → k ∈ K) →
        ∀ (base : ℤ → Finset γ), (∀ k ∈ cover, (base k).Nonempty) →
        ∀ (Ω : ℤ → γ → Set PacketPoint), (∀ k ∈ K, ∀ j ∈ base k, (Ω k j).Nonempty) →
        ∃ A₀ ≥ (0 : ℝ), ∀ A ≥ A₀, ∀ initial ⊆ events,
          ∃ q ∈ Ioo r w.paid.right, ν * (charge / 4) / (C * (B ^ 2 * Real.sqrt B) * Real.sqrt detector) ≤
            (dissipationMeasure T ν 0 u (Ioc r q)).toReal := by
  classical
  obtain ⟨C, hC, hqueue⟩ := hu.exists_rootScale_totalWork_payment_at_terminal_visit (γ := γ ⊕ FloorTaylorEvent) hν hu₀ hmean
  refine ⟨C, hC, ?_⟩
  intro basePoint w r scale R floor reset charge hr hrs hscale hR hcharge hband hfloor hreset m hm detector B hgap
  obtain ⟨cover, hcoverBounds, hcover, L, hL, N, cut, hcut, frontier, hfrontier, J, records, hcard, hrec, hrun⟩ :=
    hqueue w hr hrs hscale hR hcharge hband hfloor hreset m hm hgap
  refine ⟨cover, hcoverBounds, hcover, L, hL, N, cut, hcut, frontier, hfrontier, J, records, hcard, hrec, ?_⟩
  intro events K hK hKM hKB E hDE hE₀ hER hKE Ereg inputModes hbands base hbase Ω hΩ
  have hinput₀ : (0 : WaveVector) ∉ inputModes := by
    intro h
    rcases Finset.mem_union.mp (Finset.mem_filter.mp h).1 with hE | hbands
    · exact hE₀ hE
    · obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hbands
      exact periodicDyadicBandModes_zero_notMem (k : ℤ) hk
  let S := K.image Int.toNat
  let seedBase (k : ℤ) := (base k).map (⟨Sum.inl, Sum.inl_injective⟩ : γ ↪ γ ⊕ FloorTaylorEvent)
  let traces := floorTaylorCanonicalTraceTags (γ := γ) S L floorTaylorEventPacketSeed
  let Ω' := floorTaylorCanonicalTraceSets S L Ω floorTaylorEventPacketSeed
  have hseedBase (k : ℤ) (hk : k ∈ cover) : (seedBase k).Nonempty := by
    obtain ⟨i, hi⟩ := hbase k hk
    exact ⟨Sum.inl i, Finset.mem_map.mpr ⟨i, hi, rfl⟩⟩
  have hΩ' (active : Register) (k : ℤ) (hk : k ∈ K) (j : γ ⊕ FloorTaylorEvent)
      (hj : j ∈ floorTaylorQueueHull seedBase traces events active k) : (Ω' k j).Nonempty :=
    floorTaylorCanonicalTraceSets_nonempty K S L base Ω hΩ floorTaylorEventPacketSeed events active k hk j hj
  have hpacket (active : Register) (hactive : active ⊆ events) (j : OwnershipInputPacketIndex)
      (hj : j ∈ floorTaylorQueueMarks active) (_ : j ∈ ownershipRegistryInputLabels J)
      (n : WaveVector) (hn : n ∈ inputModes ∩ ownershipInputPacketModes j) (k : ℤ)
      (hk : n ∈ periodicDyadicBandModes k) : k ∈ K ∧ (floorTaylorQueueHull seedBase traces events active k).Nonempty := by
    have hstate (j : OwnershipInputPacketIndex) (hj : j ∈ floorTaylorQueueMarks active)
        (n : WaveVector) (hn : n ∈ inputModes ∩ ownershipInputPacketModes j) (k : ℤ)
        (hk : n ∈ periodicDyadicBandModes k) : k ∈ K := by
      obtain ⟨e, he, hje⟩ := Finset.mem_biUnion.mp hj
      exact hbands j (Finset.mem_biUnion.mpr ⟨e, hactive he, hje⟩) n hn k hk
    exact floorTaylorCanonicalHull_covers_marked_input_bands K L base events active hactive inputModes hinput₀ hstate j hj n hn k hk
  exact hrun K hK hKM hKB E hDE hE₀ hER hKE seedBase hseedBase traces Ω' hΩ' hpacket

end NavierStokes
