import PeriodicHighInputRegistry
import PeriodicRecurrentBlockBudget
import PeriodicSignedTransitionQueue

/-!
# Recurrent saturation at a total-work frontier

The normalized sum of the absolute signed cell pairings supplies the
frontier of the queue. At each time the energy balance uses the actual
sum at that endpoint, so its cap does not require per-cell tolerances.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

local notation "PacketPoint" => PacketTorus × WaveVector
local notation "Register" => Finset FloorTaylorEvent

/-- Keep the crossing records whose input packets are all admitted. -/
noncomputable def admittedQueueRecords (records : Register) (admitted : Finset OwnershipInputPacketIndex) : Register := by
  classical
  exact records.filter fun e => e.1 ⊆ admitted

/-- An input cluster made entirely of unadmitted packets has a reset or
    earlier crossing at the queue's charge frontier. -/
def EarlierUnadmittedInputEvent (labels admitted : Finset OwnershipInputPacketIndex) (records : Register)
    (power : Finset OwnershipInputPacketIndex → ℝ) (inputModes : Finset WaveVector) (r frontier q : ℝ) : Prop :=
  ∃ P ⊆ labels, P.Nonempty ∧ (∀ j ∈ P, (ownershipInputPacketModes j ∩ inputModes).Nonempty) ∧
    (frontier ≤ power P ∨ ∃ t ∈ Ioo r q, (P, t) ∈ records) ∧ ∀ j ∈ P, j ∉ admitted

/-- The velocity energy of the retained test's fixed mask. -/
noncomputable def PeriodicRetainedTransitionTest.maskEnergy
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) (u : Velocity) (t : ℝ) : ℝ :=
  let Q := periodicDyadicAmbientAntiWick test.mask test.maskMeasurable test.maskBound
  let F (i : Fin 3) := periodicModeSynthesis E (fun n => velocityFourierCoeff (fun x => u (x, t)) n i)
  ∑ i : Fin 3, (⟪Q (F i), F i⟫_ℂ).re

/-- The integrated masked gradient form from the same energy identity. -/
noncomputable def PeriodicRetainedTransitionTest.maskDissipation
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) (u : Velocity) (r q : ℝ) : ℝ :=
  let Q := periodicDyadicAmbientAntiWick test.mask test.maskMeasurable test.maskBound
  let F (i : Fin 3) (t : ℝ) := periodicModeSynthesis E (fun n => velocityFourierCoeff (fun x => u (x, t)) n i)
  ∫ t in r..q, ∑ i : Fin 3, ∑ j : Fin 3,
    (⟪Q (periodicSpectralDerivative E j (F i t)), periodicSpectralDerivative E j (F i t)⟫_ℂ).re

theorem PeriodicRetainedTransitionTest.maskDissipation_nonneg
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) (u : Velocity) {r q : ℝ} (hrq : r ≤ q) :
    0 ≤ test.maskDissipation u r q := by
  apply intervalIntegral.integral_nonneg_of_forall hrq
  intro t
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    periodicDyadicAmbientAntiWick_derivative_quadratic_nonneg test.mask test.maskMeasurable test.maskBound
      test.maskNonneg E j _

set_option maxHeartbeats 4600000 in
/-- Saturate on a prescribed subset of input labels. Split the power of an
    earlier cluster between admitted and unadmitted inputs. One part has
    at least half the power, so it supplies an insertion or an exit. -/
theorem SolvesOn.exists_totalWork_signedTraceQueue_energy_payment_or_event
    {γ : Type*} {T ν : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀) (hmean : spatialMean u₀ = 0) :
    ∃ C > (0 : ℝ), ∃ testConstant > (0 : ℝ), ∀ {r s ε scale B cap floor reset charge : ℝ},
      0 ≤ r → r < s → s < T → 0 < ε → ∀ m : ℕ, 1 ≤ scale → 0 < B → 0 < cap → 0 < charge →
      scale * highVelocityEnergy (fun x => u (x, r)) floor ≤ reset →
      ∃ L₀ : ℝ, ∃ hL₀ : 1 ≤ L₀, ∃ Cdiff ≥ (0 : ℝ), ∃ Cᵢ ≥ (0 : ℝ), ∃ Cₒ ≥ (0 : ℝ), ∃ Cₗ ≥ (0 : ℝ),
      ∃ N : ℕ, ∃ cut : ℕ,
        B * scale ≤ 4 * periodicDyadicScale ((cut + 3 : ℕ) : ℤ) ∧
        4 * periodicDyadicScale ((cut + 3 : ℕ) : ℤ) ≤ 64 * max 1 B * (scale * Real.sqrt scale) ∧
      let testBound := testConstant * periodicDyadicScale ((cut + 3 : ℕ) : ℤ) ^ 5
      ∃ deficit > (0 : ℝ), ∃ frontier > (0 : ℝ),
      frontier = recurrentInputRegistryFrontier u r s (charge / 4 / scale) testBound / 2 ∧
      ∃ J : Finset OwnershipSpatialSourceIndex,
      let labels := ownershipRegistryInputLabels J
      ∃ records : Register, records.card ≤ 2 ^ labels.card ∧
        (∀ x ∈ records, x.1 ⊆ labels ∧ x.2 ∈ Ioc r s ∧ hu.ownershipInputClusterPower x.1 x.2 = frontier ∧
          ∀ t ∈ Ico r x.2, hu.ownershipInputClusterPower x.1 t < frontier) ∧
        ∀ admitted ⊆ labels,
        ∀ extraEvents : Register,
        let inputEvents := floorTaylorQueueEvents admitted (admittedQueueRecords records admitted) r frontier
          (fun P => hu.ownershipInputClusterPower P r)
        let events := inputEvents ∪ extraEvents
        ∀ (K : Finset ℤ), (∀ k ∈ K, floor ≤ periodicDyadicScale k) →
        (∀ k ∈ K, 4 * periodicDyadicScale k ≤ B * scale) →
        ∀ (E : Finset WaveVector), (0 : WaveVector) ∉ E →
        (∀ n, -n ∈ E ↔ n ∈ E) → (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) →
        ∀ (base : ℤ → Finset γ) (traces : FloorTaylorEvent → ℤ → Finset γ) (Ω : ℤ → γ → Set PacketPoint),
        let H := floorTaylorQueueHull base traces events
        ∀ (hΩ : ∀ active, ∀ k ∈ K, ∀ j ∈ H active k, (Ω k j).Nonempty),
        ∀ (A L : ℝ) (hA : 0 ≤ A) (hL : L₀ ≤ L) (x₀ : Space),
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
        let budget := reset + 2 * (scale * error + charge)
        let Ereg := E ∪ (Finset.range N).biUnion (fun k => periodicDyadicBandModes (k : ℤ))
        ∀ hEreg₀ : (0 : WaveVector) ∉ Ereg,
        let inputModes := retainedRegistryInputModes (cut + 3) Ereg
        (∀ active ⊆ events, ∀ j ∈ floorTaylorQueueMarks active, j ∈ admitted →
          let packet := periodicSolenoidalSectionSignal Ereg hEreg₀ (ownershipInverseGradientPacket inputModes j)
          16 * (∑ i : Fin 3, ∫ z, (1 - a active z) ^ 2 * ‖periodicDyadicGaussianIsometry (packet i) z‖ ^ 2
            ∂periodicMultiscaleMeasure) ≤ deficit ^ 2) →
        ∀ keep : PeriodicRetainedTransitionTest K (cut + 3) Ereg L → ℝ → Prop,
        (∀ active ⊆ events, ∀ test q, q ∈ Ioo r s → test.mask = a active →
          charge / 4 / scale ≤ test.runningWork u r q →
          EarlierUnadmittedInputEvent labels admitted records (fun P => hu.ownershipInputClusterPower P r)
            inputModes r frontier q →
          keep test q ∨ ∃ e ∈ extraEvents, e ∉ active ∧ (e.2 = r ∨ e.2 ∈ Ioo r q)) →
        budget ≤ cap ^ 2 →
        ∀ initial ⊆ events,
          (∃ q ∈ Ioo r s,
            ν * (charge / 4) / (C * (B ^ 2 * Real.sqrt B) * cap) ≤ (dissipationMeasure T ν 0 u (Ioc r q)).toReal ∨
            ∃ test : PeriodicRetainedTransitionTest K (cut + 3) Ereg L,
              charge / 4 / scale ≤ test.runningWork u r q ∧
              test.CoreDeficitAt (Real.exp (-(A * Real.exp (-3)))) ∧
              (∀ t ∈ Icc r q, scale * (test.maskEnergy u t + ν * test.maskDissipation u r t) ≤ budget) ∧
              keep test q ∧
            EarlierUnadmittedInputEvent labels admitted records (fun P => hu.ownershipInputClusterPower P r) inputModes r frontier q) ∨
          ∃ final ⊆ events, initial ⊆ final ∧
            scale * energy final s ≤ budget ∧
            (∀ q ∈ Icc r s, scale * (energy final q + ν * dissipation final q) ≤ budget) ∧
            scale * (sSup (energy final '' Icc r s) + ν * dissipation final s) ≤ 2 * budget := by
  classical
  obtain ⟨C, hC, testConstant, htest, hcross⟩ := hu.exists_transitionRegistry_total_crossing_unmarked_input hν
  refine ⟨C, hC, testConstant, htest, ?_⟩
  intro r s ε scale B cap floor reset charge hr hrs hs hε m hscale hB hcap hcharge hreset
  have hscale₀ : 0 < scale := zero_lt_one.trans_le hscale
  obtain ⟨L₀, hL₀, Cdiff, hCdiff, Cᵢ, hCᵢ, Cₒ, hCₒ, Cₗ, hCₗ, hbudget⟩ :=
    hu.periodicTraceBlock_energy_le_tolerances (ι := γ) hν hu₀ hmean hr hrs.le hs m
  obtain ⟨N, hbudget⟩ := hbudget ε hε
  obtain ⟨cut, hretainCut, hcut, deficit, hdeficit, sourceFrontier, hsource, hsourceEq, J, sourceRecords, _, hsourceRec, hfind⟩ :=
    hcross hr hrs hs hscale hB hcap hcharge
  let frontier := sourceFrontier / 2
  have hfrontier : 0 < frontier := half_pos hsource
  obtain ⟨records, hcard, hrec, hrecordOf⟩ := hu.exists_finite_input_cluster_crossing_registry (frontier := frontier)
    hr hs (ownershipRegistryInputLabels J)
  refine ⟨L₀, hL₀, Cdiff, hCdiff, Cᵢ, hCᵢ, Cₒ, hCₒ, Cₗ, hCₗ, N, cut, hretainCut, hcut,
    deficit, hdeficit, frontier, hfrontier, congrArg (· / 2) hsourceEq, J, records, hcard, hrec, ?_⟩
  intro admitted hAdmitted extraEvents inputEvents events K hfloor hKB E hE₀ hER hKE base traces Ω H hΩ A L hA hL x₀
    ρ a ha ha₁ Q F D energy dissipation error budget Ereg hEreg₀ inputModes hretain keep hextra hcapBudget initial hinit
  let count := K.sup fun k => ((H events k).product (Finset.univ : Finset Bool)).card
  let outer := (A + Real.log (2 + A * (count : ℝ)) + 4) * L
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
  let W := waveBox ⌈L * periodicDyadicScale (N : ℤ)⌉₊
  let cells := W.product (W.product W)
  let total (active : Register) (t : ℝ) := scale * ∑ b : Bool, ∑ i ∈ cells, |run active (b, i) t|
  let f (t : ℝ) := periodicSolenoidalSectionSignal Ereg hEreg₀ (velocityFourierCoeff (fun x => u (x, t)))
  let pays (q : ℝ) := ν * (charge / 4) / (C * (B ^ 2 * Real.sqrt B) * cap) ≤ (dissipationMeasure T ν 0 u (Ioc r q)).toReal
  let outside (q : ℝ) := ∃ test : PeriodicRetainedTransitionTest K (cut + 3) Ereg L,
    charge / 4 / scale ≤ test.runningWork u r q ∧
    test.CoreDeficitAt (Real.exp (-(A * Real.exp (-3)))) ∧
    (∀ t ∈ Icc r q, scale * (test.maskEnergy u t + ν * test.maskDissipation u r t) ≤ budget) ∧
    keep test q ∧
    EarlierUnadmittedInputEvent (ownershipRegistryInputLabels J) admitted records
      (fun P => hu.ownershipInputClusterPower P r) inputModes r frontier q
  have hw := hu.smoothPeriodicSolenoidal_slice (show r ∈ Ico 0 T from ⟨hr, hrs.trans hs⟩)
  have hresetEnergy (active : Register) : scale * energy active r ≤ reset :=
    (mul_le_mul_of_nonneg_left (sum_periodicDyadicAmbientAntiWick_le_highVelocityEnergy_of_floor hw.1.continuous hw.2.1
      floor E hE₀ K hfloor (a active) (ha active) (ha₀ active) (ha₁ active) (haK active)) hscale₀.le).trans hreset
  have hsum (active : Register) (t : ℝ) : (∑ i ∈ periodicTransitionLabels L N, |run active i t|) =
      ∑ b : Bool, ∑ i ∈ cells, |run active (b, i) t| := by
    exact Finset.sum_product Finset.univ cells (fun i => |run active i t|)
  have hprefix (active : Register) (t : ℝ) (ht : t ∈ Icc r s) (hwork : total active t ≤ charge) :
      (scale * (∑ i : Fin 3, (⟪Q active (f t i), (f t i : PeriodicSignalL2)⟫_ℂ).re) ≤ budget) ∧
      scale * (energy active t + ν * dissipation active t) ≤ budget := by
    let τ := fun i => |run active i t|
    have hpre := (henergy active τ).1 t ht (fun _ _ => le_rfl)
    have hnormalized : scale * (energy active r + 2 * (error + ∑ i ∈ periodicTransitionLabels L N, τ i)) ≤ budget := by
      calc
        _ = scale * energy active r + 2 * (scale * error + total active t) := by
          dsimp only [τ, total]
          rw [hsum, mul_add, mul_left_comm scale 2, mul_add]
        _ ≤ _ := add_le_add (hresetEnergy active) (mul_le_mul_of_nonneg_left (add_le_add le_rfl hwork) (by norm_num))
    exact ⟨(mul_le_mul_of_nonneg_left hpre.1 hscale₀.le).trans hnormalized,
      (mul_le_mul_of_nonneg_left hpre.2 hscale₀.le).trans hnormalized⟩
  have hrunReset (active : Register) : total active r = 0 := by
    have heq (i : Bool × (WaveVector × WaveVector × WaveVector)) : run active i r = 0 := intervalIntegral.integral_same
    simp [total, heq]
  have resolve (active : Register) (hactive : active ⊆ events) (stop : ℝ) (hstop : stop ∈ Ioc r s)
      (hbad' : charge < total active stop) :
      ∃ q ∈ Ioo r stop, total active q = charge ∧ (∀ t ∈ Ico r q, total active t < charge) ∧
        (pays q ∨ outside q ∨ ∃ e ∈ events, e ∉ active ∧ (e.2 = r ∨ e.2 ∈ Ioo r q)) := by
        let st := stage active
        let marked := floorTaylorQueueMarks active ∩ admitted
        have hKEreg (k : ℤ) (hk : k ∈ K) : periodicDyadicBandModes k ⊆ Ereg :=
          (hKE k hk).trans Finset.subset_union_left
        obtain ⟨q, hq, hhit, hprior, hresult⟩ := hfind K st.shells hKB Ereg hEreg₀ hKEreg st.shellsCovered
          st.mask st.maskMeasurable st.maskBound (ha₀ active) st.maskSupported L st.core st.exterior
          st.coreMeasurable st.exteriorMeasurable cells 0 marked
          (fun j hj _ => hretain active hactive j (Finset.mem_inter.mp hj).1 (Finset.mem_inter.mp hj).2) hstop
          (fun t ht hwork => ((hprefix active t ⟨ht.1, ht.2.trans hstop.2⟩ hwork).1.trans hcapBudget)) hbad'
        refine ⟨q, hq, hhit, hprior, ?_⟩
        rcases hresult with hpay | ⟨test, hmask, hcoreTest, hwork, P, hP, _, hnew, hrecord⟩
        · exact Or.inl hpay
        · have htime : ∃ t ∈ Icc r s, t < q ∧ sourceFrontier ≤ hu.ownershipInputClusterPower P t := by
            rcases hrecord with hR | ⟨t, ht, he⟩
            · exact ⟨r, ⟨le_rfl, hrs.le⟩, hq.1, hR⟩
            · exact ⟨t, ⟨ht.1.le, ht.2.le.trans (hq.2.le.trans hstop.2)⟩, ht.2, (hsourceRec _ he).2.2.1.ge⟩
          obtain ⟨t, ht, htq, hpow⟩ := htime
          have hearlier (R : Finset OwnershipInputPacketIndex) (hR : R ⊆ ownershipRegistryInputLabels J)
              (hpower : frontier ≤ hu.ownershipInputClusterPower R t) :
              frontier ≤ hu.ownershipInputClusterPower R r ∨ ∃ t' ∈ Ioo r q, (R, t') ∈ records := by
            by_cases hRreset : frontier ≤ hu.ownershipInputClusterPower R r
            · exact Or.inl hRreset
            · have hrt : r < t := lt_of_le_of_ne ht.1 fun he => hRreset (he.symm ▸ hpower)
              obtain ⟨t', ht', he⟩ := hrecordOf R hR t ⟨hrt, ht.2⟩ (lt_of_not_ge hRreset) hpower
              exact Or.inr ⟨t', ⟨ht'.1, ht'.2.trans_lt htq⟩, he⟩
          have hne (R : Finset OwnershipInputPacketIndex) (hpower : frontier ≤ hu.ownershipInputClusterPower R t) :
              R.Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty.mp hemp, SolvesOn.ownershipInputClusterPower, Finset.sum_empty] at hpower
            exact hfrontier.not_ge hpower
          let inside := P ∩ admitted
          let exteriorInputs := P \ admitted
          have hInP : inside ⊆ P := Finset.inter_subset_left
          have hExP : exteriorInputs ⊆ P := Finset.sdiff_subset
          by_cases hinside : frontier ≤ hu.ownershipInputClusterPower inside t
          · have hinsideAdmitted : inside ⊆ admitted := Finset.inter_subset_right
            have hfresh (v : ℝ) : (inside, v) ∉ active := by
              intro he
              obtain ⟨j, hj⟩ := hne inside hinside
              exact (hnew j (hInP hj)).1 (Finset.mem_inter.mpr
                ⟨Finset.mem_biUnion.mpr ⟨(inside, v), he, hj⟩, hinsideAdmitted hj⟩)
            right
            right
            rcases hearlier inside (hInP.trans hP) hinside with hR | ⟨t', ht', he⟩
            · have he : (inside, r) ∈ inputEvents := Finset.mem_union_right _ (Finset.mem_image.mpr
                ⟨inside, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hinsideAdmitted, hR⟩, rfl⟩)
              exact ⟨(inside, r), Finset.mem_union_left _ he, hfresh r, Or.inl rfl⟩
            · have he' : (inside, t') ∈ inputEvents := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, hinsideAdmitted⟩)
              exact ⟨(inside, t'), Finset.mem_union_left _ he', hfresh t', Or.inr ht'⟩
          · have hdiff : P \ inside = exteriorInputs := by
              ext j
              simp only [inside, exteriorInputs, Finset.mem_sdiff, Finset.mem_inter]
              tauto
            have hsum : hu.ownershipInputClusterPower exteriorInputs t + hu.ownershipInputClusterPower inside t =
                hu.ownershipInputClusterPower P t := by
              unfold SolvesOn.ownershipInputClusterPower
              rw [← hdiff, Finset.sum_sdiff hInP]
            have hout : frontier ≤ hu.ownershipInputClusterPower exteriorInputs t := by
              linarith only [hsum, hpow, lt_of_not_ge hinside, show 2 * frontier = sourceFrontier by dsimp only [frontier]; ring]
            have hearly : EarlierUnadmittedInputEvent (ownershipRegistryInputLabels J) admitted records
                (fun P => hu.ownershipInputClusterPower P r) inputModes r frontier q :=
              ⟨exteriorInputs, hExP.trans hP, hne exteriorInputs hout,
                (fun j hj => (hnew j (hExP hj)).2), hearlier exteriorInputs (hExP.trans hP) hout,
                fun j hj => (Finset.mem_sdiff.mp hj).2⟩
            rcases (hextra active hactive test q ⟨hq.1, hq.2.trans_le hstop.2⟩ hmask hwork hearly).symm with
              ⟨e, he, hnew, htime⟩ | hkeep
            · exact Or.inr (Or.inr ⟨e, Finset.mem_union_right _ he, hnew, htime⟩)
            have hdeficitTest : test.CoreDeficitAt (Real.exp (-(A * Real.exp (-3)))) := by
              intro z hz w hzw hwz hnear
              have hLpos : 0 < L := zero_lt_one.trans_le (hL₀.trans hL)
              have hz' : z ∈ periodicTraceCore K (H active) Ω ((1 : ℝ) * L) := by
                rw [one_mul]
                change z ∈ st.core
                rwa [← hcoreTest]
              obtain ⟨hk, j, hj, b, hρw⟩ := periodicDyadicTraceCollar_core_buffer
                (hΩ active) hLpos hz' hzw hwz hnear
              refine ⟨hk, ?_⟩
              rw [hmask]
              exact one_sub_periodicPairedSoftUnionMask_le_core K (H active) ρ hA hLpos w hk hj b
                (by simpa only [show (1 : ℝ) + 2 = 3 by norm_num] using hρw)
            have hQtest : periodicDyadicAmbientAntiWick test.mask test.maskMeasurable test.maskBound = Q active := by
              change periodicDyadicAmbientAntiWick test.mask _ _ = periodicDyadicAmbientAntiWick (a active) _ _
              congr
            have henergyTest (t : ℝ) : test.maskEnergy u t = energy active t := by
              unfold PeriodicRetainedTransitionTest.maskEnergy
              rw [hQtest]
              apply Finset.sum_congr rfl
              intro i _
              exact congrArg Complex.re (periodicDyadicAmbientAntiWick_quadratic_synthesis_padding
                K E Ereg Finset.subset_union_left hE₀ hEreg₀ hKE (a active) (ha active) (ha₁ active) (haK active) _).symm
            have hdissTest (t : ℝ) : test.maskDissipation u r t = dissipation active t := by
              unfold PeriodicRetainedTransitionTest.maskDissipation
              rw [hQtest]
              apply intervalIntegral.integral_congr
              intro τ _
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              dsimp only [D, F]
              rw [periodicSpectralDerivative_synthesis, periodicSpectralDerivative_synthesis]
              exact congrArg Complex.re (periodicDyadicAmbientAntiWick_quadratic_synthesis_padding
                K E Ereg Finset.subset_union_left hE₀ hEreg₀ hKE (a active) (ha active) (ha₁ active) (haK active) _).symm
            have hprefixTest (t : ℝ) (ht : t ∈ Icc r q) :
                scale * (test.maskEnergy u t + ν * test.maskDissipation u r t) ≤ budget := by
              rw [henergyTest, hdissTest]
              apply (hprefix active t ⟨ht.1, ht.2.trans (hq.2.le.trans hstop.2)⟩ ?_).2
              rcases ht.2.eq_or_lt with rfl | htq
              · exact hhit.le
              · exact (hprior t ⟨ht.1, htq⟩).le
            exact Or.inr (Or.inl ⟨test, hwork, hdeficitTest, hprefixTest, hkeep, hearly⟩)
  let valid (active : Register) := initial ⊆ active ∧ active ⊆ events
  let terminal (active : Register) := (∀ q ∈ Icc r s, total active q ≤ charge) ∨
    ∃ q ∈ Ioo r s, pays q ∨ outside q
  let step (active next : Register) := ∃ stop ∈ Ioc r s, ∃ q ∈ Ioo r stop, total active q = charge ∧
    (∀ t ∈ Ico r q, total active t < charge) ∧
    ∃ e ∈ events, (e.2 = r ∨ e.2 ∈ Ioo r q) ∧ next = insert e active
  have advance (active : Register) (ha : valid active) :
      terminal active ∨ ∃ next, step active next ∧ valid next ∧ active.card < next.card := by
    by_cases hbad : ∃ stop ∈ Icc r s, charge < total active stop
    · obtain ⟨stop, hstop, hbad⟩ := hbad
      have hstop' : stop ∈ Ioc r s := ⟨hstop.1.lt_of_ne (fun h => hcharge.not_ge (by
        simpa only [h.symm, hrunReset] using hbad.le)), hstop.2⟩
      obtain ⟨q, hq, hhit, hfirst, hpay | hexit | ⟨e, he, hfresh, htime⟩⟩ := resolve active ha.2 stop hstop' hbad
      · exact Or.inl (Or.inr ⟨q, ⟨hq.1, hq.2.trans_le hstop.2⟩, Or.inl hpay⟩)
      · exact Or.inl (Or.inr ⟨q, ⟨hq.1, hq.2.trans_le hstop.2⟩, Or.inr hexit⟩)
      · refine Or.inr ⟨insert e active, ⟨stop, hstop', q, hq, hhit, hfirst, e, he, htime, rfl⟩,
          ⟨ha.1.trans (Finset.subset_insert _ _), Finset.insert_subset he ha.2⟩, ?_⟩
        rw [Finset.card_insert_of_notMem hfresh]
        exact Nat.lt_succ_self _
    · exact Or.inl (Or.inl (fun q hq => le_of_not_gt (fun h => hbad ⟨q, hq, h⟩)))
  obtain ⟨history, _, hvalid, houtcome, _⟩ := exists_finite_saturation_chain Finset.card events.card valid terminal step
    (fun _ ha => Finset.card_le_card ha.2) advance initial ⟨Finset.Subset.rfl, hinit⟩
  let final := (initial :: history).getLast (by simp)
  rcases houtcome with hpass | hpay
  · obtain ⟨hinitFinal, hfinal⟩ := hvalid final (List.getLast_mem _)
    have hpoint (q : ℝ) (hq : q ∈ Icc r s) : scale * (energy final q + ν * dissipation final q) ≤ budget :=
      (hprefix final q hq (hpass q hq)).2
    have hdiff (q : ℝ) (hq : r ≤ q) : 0 ≤ dissipation final q := intervalIntegral.integral_nonneg_of_forall hq (fun t =>
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        periodicDyadicAmbientAntiWick_derivative_quadratic_nonneg (a final) (ha final) (ha₁ final) (ha₀ final) E j (F i t))
    have henergyBound (q : ℝ) (hq : q ∈ Icc r s) : scale * energy final q ≤ budget :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hν.le (hdiff q hq.1))) hscale₀.le).trans (hpoint q hq)
    have hsup : scale * sSup (energy final '' Icc r s) ≤ budget := by
      rw [mul_comm]
      apply (le_div_iff₀ hscale₀).mp
      apply csSup_le
      · exact ⟨energy final s, s, ⟨hrs.le, le_rfl⟩, rfl⟩
      · rintro _ ⟨q, hq, rfl⟩
        exact (le_div_iff₀ hscale₀).mpr (by rw [mul_comm]; exact henergyBound q hq)
    have henergy₀ : 0 ≤ energy final s := by
      apply Finset.sum_nonneg
      intro i _
      have hF₀ : UnitAddTorus.mFourierCoeff (F i s) 0 = 0 := by
        dsimp only [F]
        rw [mFourierCoeff_periodicModeSynthesis, if_neg hE₀]
      exact periodicAmbientAntiWick_quadratic_nonneg (fun k => periodicGaussianWindow (periodicDyadicScale k))
        periodicDyadicBandModes periodicDyadicBand (fun k => lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k))
        (fun _ hn => tsum_periodicDyadicBandWeight_eq_one hn) (a final) (ha final) (ha₁ final) (ha₀ final)
        ⟨F i s, (mem_periodicMeanZero _).mpr hF₀⟩
    have htotalDiff : scale * (ν * dissipation final s) ≤ budget :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left henergy₀) hscale₀.le).trans (hpoint s ⟨hrs.le, le_rfl⟩)
    exact Or.inr ⟨final, hfinal, hinitFinal, henergyBound s ⟨hrs.le, le_rfl⟩, hpoint, by
      rw [mul_add, two_mul]
      exact add_le_add hsup htotalDiff⟩
  · exact Or.inl hpay

set_option maxHeartbeats 4600000 in
/-- Saturate the trace queue using one normalized total-work frontier. A
    retained marked set permits strict insertions until the final hull
    stays below the frontier or the block pays at the high-input rate. -/
theorem SolvesOn.exists_totalWork_signedTraceQueue_energy_or_payment
    {γ : Type*} {T ν : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀) (hmean : spatialMean u₀ = 0) :
    ∃ C > (0 : ℝ), ∀ {r s ε scale B cap floor reset charge : ℝ},
      0 ≤ r → r < s → s < T → 0 < ε → ∀ m : ℕ, 1 ≤ scale → 0 < B → 0 < cap → 0 < charge →
      scale * highVelocityEnergy (fun x => u (x, r)) floor ≤ reset →
      ∃ L₀ : ℝ, ∃ hL₀ : 1 ≤ L₀, ∃ Cdiff ≥ (0 : ℝ), ∃ Cᵢ ≥ (0 : ℝ), ∃ Cₒ ≥ (0 : ℝ), ∃ Cₗ ≥ (0 : ℝ),
      ∃ N : ℕ, ∃ cut : ℕ,
        4 * periodicDyadicScale ((cut + 3 : ℕ) : ℤ) ≤ 64 * max 1 B * (scale * Real.sqrt scale) ∧
      ∃ deficit > (0 : ℝ), ∃ frontier > (0 : ℝ), ∃ J : Finset OwnershipSpatialSourceIndex,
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
        let budget := reset + 2 * (scale * error + charge)
        let Ereg := E ∪ (Finset.range N).biUnion (fun k => periodicDyadicBandModes (k : ℤ))
        ∀ hEreg₀ : (0 : WaveVector) ∉ Ereg,
        let inputModes := retainedRegistryInputModes (cut + 3) Ereg
        (∀ active ⊆ events, ∀ j ∈ floorTaylorQueueMarks active, j ∈ labels →
          let packet := periodicSolenoidalSectionSignal Ereg hEreg₀ (ownershipInverseGradientPacket inputModes j)
          16 * (∑ i : Fin 3, ∫ z, (1 - a active z) ^ 2 * ‖periodicDyadicGaussianIsometry (packet i) z‖ ^ 2
            ∂periodicMultiscaleMeasure) ≤ deficit ^ 2) →
        budget ≤ cap ^ 2 →
        ∀ initial ⊆ events,
          (∃ q ∈ Ioo r s, ν * (charge / 4) / (C * (B ^ 2 * Real.sqrt B) * cap) ≤
            (dissipationMeasure T ν 0 u (Ioc r q)).toReal) ∨
          ∃ final ⊆ events, initial ⊆ final ∧
            scale * energy final s ≤ budget ∧
            (∀ q ∈ Icc r s, scale * (energy final q + ν * dissipation final q) ≤ budget) ∧
            scale * (sSup (energy final '' Icc r s) + ν * dissipation final s) ≤ 2 * budget := by
  classical
  obtain ⟨C, hC, _, _, hqueue⟩ := hu.exists_totalWork_signedTraceQueue_energy_payment_or_event (γ := γ) hν hu₀ hmean
  refine ⟨C, hC, ?_⟩
  intro r s ε scale B cap floor reset charge hr hrs hs hε m hscale hB hcap hcharge hreset
  obtain ⟨L₀, hL₀, Cdiff, hCdiff, Cᵢ, hCᵢ, Cₒ, hCₒ, Cₗ, hCₗ, N, cut, _, hcut, deficit, hdeficit,
    frontier, hfrontier, _, J, records, hcard, hrec, hrun⟩ :=
    hqueue hr hrs hs hε m hscale hB hcap hcharge hreset
  refine ⟨L₀, hL₀, Cdiff, hCdiff, Cᵢ, hCᵢ, Cₒ, hCₒ, Cₗ, hCₗ, N, cut, hcut, deficit, hdeficit,
    frontier, hfrontier, J, records, hcard, hrec, ?_⟩
  intro events K hfloor hKB E hE₀ hER hKE base traces Ω H hΩ A L hA hL x₀
    ρ a ha ha₁ Q F D energy dissipation error budget Ereg hEreg₀ inputModes hretain hcapBudget initial hinit
  have hfilter : admittedQueueRecords records (ownershipRegistryInputLabels J) = records := by
    unfold admittedQueueRecords
    exact Finset.filter_eq_self.mpr fun e he => (hrec e he).1
  have hfull := hrun (ownershipRegistryInputLabels J) Finset.Subset.rfl ∅
  simp only [hfilter, Finset.union_empty] at hfull
  rcases hfull K hfloor hKB E hE₀ hER hKE base traces Ω hΩ A L hA hL x₀ hEreg₀ hretain (fun _ _ => True)
    (fun _ _ _ _ _ _ _ _ => Or.inl trivial) hcapBudget initial hinit with
    ⟨q, hq, hpay | ⟨_, _, _, _, _, P, hP, hPne, _, _, hnot⟩⟩ | hfinal
  · exact Or.inl ⟨q, hq, hpay⟩
  · obtain ⟨j, hj⟩ := hPne
    exact (hnot j hj (hP hj)).elim
  · exact Or.inr hfinal

end NavierStokes
