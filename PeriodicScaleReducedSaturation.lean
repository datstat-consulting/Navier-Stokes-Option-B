import PeriodicRecurrentBlockBudget
import PeriodicScaleReducedRegistry
import PeriodicSignedTransitionQueue

/-!
# Scale reduction in the recurrent trace queue

The reset tail and the signed tolerance budget bound the energy through
the first crossing of each static hull. The same finite universe handles
every earlier input event obtained from the scale-reduced cell.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

local notation "PacketPoint" => PacketTorus × WaveVector
local notation "Register" => Finset FloorTaylorEvent
local notation "CellLabel" => Bool × (WaveVector × WaveVector × WaveVector)

set_option maxHeartbeats 4200000 in
/-- Saturate the actual signed cells of a root-scale hull. The cap follows
    from the physical reset tail, the block error, and the assigned signed
    tolerances. The high-input and marked-pair payments keep their own
    constants. A final hull within tolerance has the full block bound. -/
theorem SolvesOn.exists_scaleReduced_signedTraceQueue_energy_or_payment
    {γ : Type*} {T ν : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀) (hmean : spatialMean u₀ = 0) :
    ∃ C > (0 : ℝ), ∀ {r s ε scale B cap floor reset : ℝ},
      0 ≤ r → r < s → s < T → 0 < ε → ∀ m : ℕ,
      1 ≤ scale → 0 < B → 0 < cap → scale * highVelocityEnergy (fun x => u (x, r)) floor ≤ reset →
    ∃ L₀ : ℝ, ∃ hL₀ : 1 ≤ L₀, ∃ Cdiff ≥ (0 : ℝ), ∃ Cᵢ ≥ (0 : ℝ), ∃ Cₒ ≥ (0 : ℝ), ∃ Cₗ ≥ (0 : ℝ),
      ∃ N : ℕ, ∀ minimumCharge > (0 : ℝ),
      ∃ M > (0 : ℝ), ∃ cut : ℕ,
        4 * periodicDyadicScale ((cut + 3 : ℕ) : ℤ) ≤ 64 * max 1 B * (scale * Real.sqrt scale) ∧
      ∃ frontier > (0 : ℝ), ∃ J : Finset OwnershipSpatialSourceIndex,
      let labels := ownershipRegistryInputLabels J
      ∃ records : Register, records.card ≤ 2 ^ labels.card ∧
        (∀ x ∈ records, x.1 ⊆ labels ∧ x.2 ∈ Ioc r s ∧ hu.ownershipInputClusterPower x.1 x.2 = frontier ∧
          ∀ t ∈ Ico r x.2, hu.ownershipInputClusterPower x.1 t < frontier) ∧
        let events := floorTaylorQueueEvents labels records r frontier (fun P => hu.ownershipInputClusterPower P r)
        ∀ (K : Finset ℤ), (∀ k ∈ K, floor ≤ periodicDyadicScale k) →
        (∀ k ∈ K, 4 * periodicDyadicScale k ≤ B * scale) →
        ∀ (E : Finset WaveVector), (0 : WaveVector) ∉ E →
        (∀ n, -n ∈ E ↔ n ∈ E) → (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) →
        ∀ (base : ℤ → Finset γ) (traces : FloorTaylorEvent → ℤ → Finset γ) (Ω : ℤ → γ → Set PacketPoint),
        let H := floorTaylorQueueHull base traces events
        ∀ (hΩ : ∀ active, ∀ k ∈ K, ∀ j ∈ H active k, (Ω k j).Nonempty),
        ∀ (A L : ℝ) (hA : 0 ≤ A) (hL : L₀ ≤ L) (x₀ : Space),
        let cells := periodicTransitionLabels L N
        ∀ (τ : CellLabel → ℝ), (∀ i ∈ cells, minimumCharge ≤ τ i) →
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
        let dissipation (active : Register) (q : ℝ) := ∫ t in r..q, ∑ i : Fin 3, ∑ j : Fin 3,
          (⟪Q active (D j (F i t)), D j (F i t)⟫_ℂ).re
        let error := ((108 * Cdiff ^ 2) / L ^ m) * (cellEnergy x₀ u₀ / 2) +
          (s - r) * (Cᵢ * Real.exp (-(A * Real.exp (-3))) + Cₒ * Real.exp (-A) + Cₗ / L ^ m) + ε
        let budget := reset + 2 * (scale * error + ∑ i ∈ cells, τ i)
        budget ≤ cap ^ 2 →
        ∀ initial ⊆ events,
          (∃ q ∈ Ioo r s,
            ν * (minimumCharge / 2) / (C * (B ^ 2 * Real.sqrt B) * cap) ≤ (dissipationMeasure T ν 0 u (Ioc r q)).toReal ∨
            ν * ((minimumCharge / (2 * scale)) / 2) / M ≤ (dissipationMeasure T ν 0 u (Ioc r q)).toReal) ∨
          ∃ final ⊆ events, initial ⊆ final ∧
            scale * energy final s ≤ budget ∧
            (∀ q ∈ Icc r s, scale * (energy final q + ν * dissipation final q) ≤ budget) ∧
            scale * (sSup (energy final '' Icc r s) + ν * dissipation final s) ≤ 2 * budget := by
  classical
  obtain ⟨C, hC, hcross⟩ := hu.exists_scaleReduced_signedTransition_crossing_registry hν
  refine ⟨C, hC, ?_⟩
  intro r s ε scale B cap floor reset hr hrs hs hε m hscale hB hcap hreset
  have hscale₀ : 0 < scale := zero_lt_one.trans_le hscale
  obtain ⟨L₀, hL₀, Cdiff, hCdiff, Cᵢ, hCᵢ, Cₒ, hCₒ, Cₗ, hCₗ, hbudget⟩ :=
    hu.periodicTraceBlock_energy_le_tolerances (ι := γ) hν hu₀ hmean hr hrs.le hs m
  obtain ⟨N, hbudget⟩ := hbudget ε hε
  refine ⟨L₀, hL₀, Cdiff, hCdiff, Cᵢ, hCᵢ, Cₒ, hCₒ, Cₗ, hCₗ, N, ?_⟩
  intro minimumCharge hmin
  obtain ⟨M, hM, cut, hcut, frontier, hfrontier, J, records, hcard, hrec, hfind⟩ :=
    hcross hr hrs hs hscale hB hcap hmin
  refine ⟨M, hM, cut, hcut, frontier, hfrontier, J, records, hcard, hrec, ?_⟩
  intro events K hfloor hKB E hE₀ hER hKE base traces Ω H hΩ A L hA hL x₀ cells τ hτ
    ρ a ha ha₁ Q F D energy dissipation error budget hcapBudget initial hinit
  let count := K.sup fun k => ((H events k).product (Finset.univ : Finset Bool)).card
  let outer := (A + Real.log (2 + A * (count : ℝ)) + 4) * L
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
  have ha₀ (active : Register) (z : PeriodicFramePhase) : 0 ≤ a active z :=
    (periodicPairedSoftUnionMask_bounds K (H active) ρ (L := L) hA z).1
  have haK (active : Register) (k : ℤ) (hk : k ∉ K) (z : PacketPoint) : a active (k, z) = 0 := if_neg hk
  let stage (active : Register) : PeriodicSignedTransitionStage K N Ereg :=
    { shells := shells active
      shellsBelow := fun k hk => Finset.mem_range.mp (hS active hk)
      shellsCovered := fun k hk n hn => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, hS active hk, hn⟩)
      mask := a active
      maskMeasurable := ha active
      maskBound := ha₁ active
      maskSupported := haK active
      core := periodicTraceCore K (H active) Ω L
      exterior := periodicTraceExterior K (H active) Ω outer
      coreMeasurable := measurableSet_periodicTraceCore (hΩ active) L
      exteriorMeasurable := measurableSet_periodicTraceExterior (hΩ active) outer }
  let run (active : Register) := (stage active).run hEreg₀ u r L
  let τphys (i : CellLabel) := τ i / scale
  let pays (i : CellLabel) (q : ℝ) :=
    ν * (τ i / 2) / (C * (B ^ 2 * Real.sqrt B) * cap) ≤ (dissipationMeasure T ν 0 u (Ioc r q)).toReal ∨
    ν * ((τ i / (2 * scale)) / 2) / M ≤ (dissipationMeasure T ν 0 u (Ioc r q)).toReal
  have hw := hu.smoothPeriodicSolenoidal_slice (show r ∈ Ico 0 T from ⟨hr, hrs.trans hs⟩)
  have hresetEnergy (active : Register) : scale * energy active r ≤ reset :=
    (mul_le_mul_of_nonneg_left (sum_periodicDyadicAmbientAntiWick_le_highVelocityEnergy_of_floor hw.1.continuous hw.2.1
      floor E hE₀ K hfloor (a active) (ha active) (ha₀ active) (ha₁ active) (haK active)) hscale₀.le).trans hreset
  have hnormalizedBudget (active : Register) : scale * (energy active r + 2 * (error + ∑ i ∈ cells, τphys i)) ≤ budget := by
    have hτsum : scale * (∑ i ∈ cells, τphys i) = ∑ i ∈ cells, τ i := by
      dsimp only [τphys]
      rw [← Finset.sum_div, mul_comm, div_mul_cancel₀ _ hscale₀.ne']
    calc
      _ = scale * energy active r + 2 * (scale * error + ∑ i ∈ cells, τ i) := by
        rw [mul_add, mul_left_comm scale 2, mul_add, hτsum]
      _ ≤ _ := add_le_add (hresetEnergy active) le_rfl
  have hrunReset (active : Register) (i : CellLabel) (hi : i ∈ cells) : scale * |run active i r| < τ i := by
    rw [show run active i r = 0 from intervalIntegral.integral_same, abs_zero, mul_zero]
    exact hmin.trans_le (hτ i hi)
  have hphys {x : ℝ} {i : CellLabel} (hx : scale * x ≤ τ i) : x ≤ τphys i :=
    (le_div_iff₀ hscale₀).mpr (by rw [mul_comm]; exact hx)
  obtain ⟨history, hchain, hvalid, hcontains, hlength, houtcome⟩ :=
    exists_signedCellQueue_of_crossings (s := s) (frontier := frontier) (ownershipRegistryInputLabels J) records
      (fun P => hu.ownershipInputClusterPower P r) (retainedRegistryInputModes (cut + 3) Ereg) cells
      (fun active i t => scale * |run active i t|) τ hrunReset pays (by
        intro active _ stop hstop hbad
        let st := stage active
        have hKEreg (k : ℤ) (hk : k ∈ K) : periodicDyadicBandModes k ⊆ Ereg :=
          (hKE k hk).trans Finset.subset_union_left
        obtain ⟨i, hi, q, hq, hhit, hfirst, hresult⟩ :=
          hfind K st.shells N st.shellsBelow hKB Ereg hEreg₀ hKEreg st.shellsCovered st.mask st.maskMeasurable
            st.maskBound (ha₀ active) st.maskSupported L st.core st.exterior st.coreMeasurable st.exteriorMeasurable
            τ hτ (floorTaylorQueueMarks active) hstop (fun q hq hwithin t ht =>
              (mul_le_mul_of_nonneg_left ((henergy active τphys).1 t ⟨ht.1, ht.2.trans (hq.2.le.trans hstop.2)⟩
                (fun i hi => hphys (hwithin i hi t ht))).1 hscale₀.le).trans ((hnormalizedBudget active).trans hcapBudget))
            hbad
        refine ⟨i, hi, q, hq, hhit, hfirst, ?_⟩
        rcases hresult with hhigh | hlow | hinput
        · exact Or.inl (Or.inl hhigh)
        · exact Or.inl (Or.inr hlow)
        · exact Or.inr hinput) initial hinit
  let final := (initial :: history).getLast (by simp)
  rcases houtcome with hpass | ⟨i, hi, q, ⟨stop, hstop, hq, _, _, _⟩, hpay⟩
  · have hfinal : final ⊆ events := hvalid _ (List.getLast_mem _)
    have hinitFinal : initial ⊆ final := hcontains initial (by simp)
    obtain ⟨hpoint, hsup⟩ := (henergy final τphys).2 (fun i hi q hq => hphys (hpass i hi q hq)) scale hscale₀.le
    have hdiss : 0 ≤ dissipation final s := intervalIntegral.integral_nonneg_of_forall hrs.le (fun t =>
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        periodicDyadicAmbientAntiWick_derivative_quadratic_nonneg (a final) (ha final) (ha₁ final) (ha₀ final) E j (F i t))
    have hend : scale * energy final s ≤ budget :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hν.le hdiss)) hscale₀.le).trans
        ((hpoint s (right_mem_Icc.mpr hrs.le)).trans (hnormalizedBudget final))
    exact Or.inr ⟨final, hfinal, hinitFinal, hend, fun q hq => (hpoint q hq).trans (hnormalizedBudget final),
      hsup.trans (mul_le_mul_of_nonneg_left (hnormalizedBudget final) (by norm_num))⟩
  · have hτ₂ : minimumCharge / 2 ≤ τ i / 2 := div_le_div_of_nonneg_right (hτ i hi) (by norm_num)
    have hτscale : (minimumCharge / (2 * scale)) / 2 ≤ (τ i / (2 * scale)) / 2 :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (hτ i hi) (by positivity)) (by norm_num)
    refine Or.inl ⟨q, ⟨hq.1, hq.2.trans_le hstop.2⟩, ?_⟩
    rcases hpay with hhigh | hlow
    · exact Or.inl ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hτ₂ hν.le) (by positivity)).trans hhigh)
    · exact Or.inr ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hτscale hν.le) hM.le).trans hlow)

/-- A terminal Fourier visit has a seed cover inside the recurrent output
    range. Its terminal energy persists through every insertion in the
    trace queue and through padding of the Fourier section. -/
theorem FourierFrontierInterval.exists_rootScale_terminal_seed {T ν : ℝ} {u : Velocity} {x₀ : Space}
    (w : FourierFrontierInterval (T := T) (ν := ν) u x₀)
    {u₀ : Space → Space} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) {floor R scale : ℝ} (hR : 0 < R) (hscale : 0 < scale)
    (hband : w.paid.scale ≤ R * scale) (hfloor : 4 * floor ≤ w.parameter ^ 3) :
    ∃ cover : Finset ℤ, (∀ k ∈ cover, floor ≤ periodicDyadicScale k ∧ 4 * periodicDyadicScale k ≤ (3072 * R) * scale) ∧
      (∀ n ∈ w.output, ∀ k, n ∈ periodicDyadicBandModes k → k ∈ cover) ∧
      ∀ {γ : Type*} (K : Finset ℤ), cover ⊆ K →
      ∀ (base : ℤ → Finset γ), (∀ k ∈ cover, (base k).Nonempty) →
      ∀ (traces : FloorTaylorEvent → ℤ → Finset γ) (events : Register) (Ω : ℤ → γ → Set PacketPoint),
      let H := floorTaylorQueueHull base traces events
      ∀ (hΩ : ∀ active, ∀ k ∈ K, ∀ j ∈ H active k, (Ω k j).Nonempty),
      ∀ (L : ℝ) (hL : 0 < L),
      let ρ := periodicDyadicTraceCollar hL Ω
      ∃ A₀ : ℝ, ∃ hA₀ : 0 ≤ A₀,
      ∀ (A : ℝ) (hAA : A₀ ≤ A) (E : Finset WaveVector), w.output ⊆ E → (0 : WaveVector) ∉ E →
      ∀ active : Register,
      let a := periodicPairedSoftUnionMask K (H active) ρ A L
      let ha := periodicPairedSoftUnionMask_measurable K (H active) ρ A L
        (fun k hk j hj => periodicTraceCollar_measurable (periodicDyadicScale_pos k) hL (hΩ active k hk j hj))
      let ha₁ := periodicPairedSoftUnionMask_abs_le_one K (H active) ρ (L := L) (hA₀.trans hAA)
      let f (i : Fin 3) := periodicModeSynthesis E (fun n => velocityFourierCoeff (fun x => u (x, w.paid.right)) n i)
      fourierFrontierEnergy ν / R / 4 ≤ scale * ∑ i : Fin 3, (⟪periodicDyadicAmbientAntiWick a ha ha₁ (f i), f i⟫_ℂ).re := by
  classical
  let v (x : Space) := u (x, w.paid.right)
  have hv := hu.smoothPeriodicSolenoidal_slice
    (show w.paid.right ∈ Ico 0 T from ⟨w.paid.leftNonneg.trans w.paid.leftLtRight.le, w.paid.rightLtTerminal⟩)
  have hzero : (0 : WaveVector) ∉ w.output := by
    intro h
    have habove := w.aboveResetCutoff 0 h
    simp only [frequencyMagnitude, waveLengthSq_zero, Real.sqrt_zero, mul_zero] at habove
    exact (not_lt_of_ge (pow_nonneg (zero_le_one.trans w.parameterGeOne) _)) habove
  have hD (n : WaveVector) (hn : n ∈ w.output) : 4 * floor ≤ frequencyMagnitude n :=
    hfloor.trans (w.aboveResetCutoff n hn).le
  obtain ⟨K₀, hK₀, hcover₀⟩ := exists_periodicDyadicScaleCover_above_floor w.output floor hD
  let cover := K₀.filter (fun k => 4 * periodicDyadicScale k ≤ (3072 * R) * scale)
  have hcover (n : WaveVector) (hn : n ∈ w.output) (k : ℤ) (hk : n ∈ periodicDyadicBandModes k) : k ∈ cover := by
    refine Finset.mem_filter.mpr ⟨hcover₀ n hn k hk, ?_⟩
    have hupper : periodicDyadicScale k ≤ 768 * (R * scale) :=
      ((mem_periodicDyadicBandModes.mp hk).1.trans (w.belowOutputCutoff n hn)).le.trans
        (mul_le_mul_of_nonneg_left hband (by norm_num))
    rw [show (3072 * R) * scale = 4 * (768 * (R * scale)) by ring]
    exact mul_le_mul_of_nonneg_left hupper (by norm_num)
  refine ⟨cover, fun k hk => ⟨hK₀ k (Finset.mem_filter.mp hk).1, (Finset.mem_filter.mp hk).2⟩, hcover, ?_⟩
  have hcharge : fourierFrontierEnergy ν / R ≤ scale * ∑ n ∈ w.output, velocityModeEnergy v n := by
    apply (div_le_iff₀ hR).mpr
    exact w.terminalEnergy.trans ((mul_le_mul_of_nonneg_right hband
      (Finset.sum_nonneg fun _ _ => velocityModeEnergy_nonneg _ _)).trans_eq (by ring))
  intro γ K hK base hbase traces events Ω H hΩ L hL ρ
  have hbaseH (active : Register) (k : ℤ) : base k ⊆ H active k := Finset.subset_union_left
  have hρ (active : Register) (k : ℤ) (hk : k ∈ K) (j : γ) (hj : j ∈ H active k) : Measurable (ρ k j) :=
    periodicTraceCollar_measurable (periodicDyadicScale_pos k) hL (hΩ active k hk j hj)
  have hseed (k : ℤ) (hk : k ∈ cover) (j : γ) (hj : j ∈ base k) : Measurable (ρ k j) :=
    hρ ∅ k (hK hk) j (hbaseH ∅ k hj)
  obtain ⟨A₀, hA₀, hretain⟩ := exists_pairedSoftUnion_retains_terminal_fourier_support_on_cover hv.1.continuous
    hv.2.1 w.output hzero hscale (div_pos (fourierFrontierEnergy_pos hν) hR) hcharge cover hcover base ρ L hseed hbase
  exact ⟨A₀, hA₀, fun A hAA E hDE hE₀ active =>
    hretain K hK (H active) (fun k _ => hbaseH active k) (hρ active) A hAA E hDE hE₀⟩

end NavierStokes
