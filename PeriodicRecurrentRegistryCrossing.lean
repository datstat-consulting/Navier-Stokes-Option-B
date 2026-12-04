import PeriodicRecurrentRegistryEnergy
import AnnularRecurrentParent

/-!
# Earlier crossings of the actual static-mask transition cells

The two placements of the residual velocity use a common finite modulation
registry. The signed energy term is the sum of its running pairings, so
failure of the total tolerance produces a strict interior first crossing.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace NavierStokes

local notation "Phase" => PeriodicFramePhase
local notation "PacketTriple" => (PacketTorus × WaveVector) × (PacketTorus × WaveVector) × (PacketTorus × WaveVector)
local notation "CellLabel" => Bool × (WaveVector × WaveVector × WaveVector)

private theorem norm_indicator_one_le {X : Type*} (U : Set X) (z : X) : ‖U.indicator (fun _ => (1 : ℂ)) z‖ ≤ 1 := by
  classical
  rw [Set.indicator_apply]
  split <;> simp

/-- The time-integrated signed convection work of one transition cell. -/
noncomputable def periodicTransitionCellRun (r L : ℝ) (S : Finset ℕ) (f v : ℝ → Fin 3 → PeriodicMeanZeroL2)
    (core exterior : Set Phase) (hcore : MeasurableSet core) (hexterior : MeasurableSet exterior)
    (i : CellLabel) (q : ℝ) : ℝ :=
  ∫ t in r..q, (periodicDyadicConvectionAnalysisSum S (periodicMixedConvectionSignals (f t) (v t) i.1)
    (fun a b c => (periodicTransitionCell L core exterior hcore hexterior i a b c).indicator (fun _ => 1))).re

theorem continuousOn_periodicTransitionCellRun {r s L : ℝ} (hrs : r ≤ s) (S : Finset ℕ)
    (f v : ℝ → Fin 3 → PeriodicMeanZeroL2)
    (hf : ∀ j, ContinuousOn (fun t => f t j) (Icc r s)) (hv : ∀ j, ContinuousOn (fun t => v t j) (Icc r s))
    (core exterior : Set Phase) (hcore : MeasurableSet core) (hexterior : MeasurableSet exterior) (i : CellLabel) :
    ContinuousOn (periodicTransitionCellRun r L S f v core exterior hcore hexterior i) (Icc r s) :=
  continuousOn_integral_periodicDyadicConvectionAnalysisSum hrs S _
    (continuousOn_periodicMixedConvectionSignals f v hf hv i.1) _
    (fun a b c => measurable_const.indicator (measurableSet_periodicTransitionCell L core exterior hcore hexterior i a b c))
    (fun a b c => norm_indicator_one_le (periodicTransitionCell L core exterior hcore hexterior i a b c))

/-- The two signed transition forms integrate to the sum of the finite
    modulation registry, with the original core and exterior selectors. -/
theorem integral_periodicMixedTransitionSum_eq_sum_cells {r s L : ℝ} (hrs : r ≤ s) (hL : 0 ≤ L)
    (S : Finset ℕ) (N : ℕ) (hN : ∀ k ∈ S, k ≤ N)
    (f v : ℝ → Fin 3 → PeriodicMeanZeroL2)
    (hf : ∀ j, ContinuousOn (fun t => f t j) (Icc r s)) (hv : ∀ j, ContinuousOn (fun t => v t j) (Icc r s))
    (core exterior : Set Phase) (hcore : MeasurableSet core) (hexterior : MeasurableSet exterior) :
    (∫ t in r..s, periodicMixedTransitionSum (L := L) S (f t) (v t) core exterior hcore hexterior) =
      ∑ i ∈ periodicTransitionLabels L N, periodicTransitionCellRun r L S f v core exterior hcore hexterior i s := by
  classical
  let W := waveBox ⌈L * periodicDyadicScale (N : ℤ)⌉₊
  let J := W.product (W.product W)
  let R (b : Bool) := PeriodicConvectionCollarRegions.ofCoreExterior L b core exterior hcore hexterior
  let mixed (b : Bool) (t : ℝ) := periodicMixedConvectionSignals (f t) (v t) b
  let side (b : Bool) (t : ℝ) := ((R b).transitionSum S (mixed b t)).re
  let work (i : CellLabel) (t : ℝ) := (periodicDyadicConvectionAnalysisSum S (mixed i.1 t)
    (fun a b c => (periodicTransitionCell L core exterior hcore hexterior i a b c).indicator (fun _ => 1))).re
  have hworkI (i : CellLabel) : IntervalIntegrable (work i) volume r s :=
    (Complex.continuous_re.comp_continuousOn
      (continuousOn_periodicDyadicConvectionAnalysisSum S (mixed i.1) (continuousOn_periodicMixedConvectionSignals f v hf hv i.1) _
        (fun a b c => measurable_const.indicator (measurableSet_periodicTransitionCell L core exterior hcore hexterior i a b c))
        (fun a b c => norm_indicator_one_le (periodicTransitionCell L core exterior hcore hexterior i a b c)))).intervalIntegrable_of_Icc hrs
  have hsplit (b : Bool) (t : ℝ) : side b t = ∑ i ∈ J, work (b, i) t := by
    change ((R b).transitionSum S (mixed b t)).re = _
    rw [PeriodicConvectionCollarRegions.ofCoreExterior_transitionSum_eq_modulation_cells hL b core exterior hcore hexterior S N hN,
      Complex.re_sum]
    rfl
  have hsideI (b : Bool) : IntervalIntegrable (side b) volume r s := by
    change IntervalIntegrable (fun t => side b t) volume r s
    simp_rw [hsplit]
    have heq : (fun t => ∑ i ∈ J, work (b, i) t) = ∑ i ∈ J, work (b, i) := by
      funext t
      simp only [Finset.sum_apply]
    rw [heq]
    exact IntervalIntegrable.sum J (fun i _ => hworkI (b, i))
  have hint (b : Bool) : (∫ t in r..s, side b t) = ∑ i ∈ J, ∫ t in r..s, work (b, i) t := by
    simp_rw [hsplit b]
    exact intervalIntegral.integral_finset_sum (fun i _ => hworkI (b, i))
  change (∫ t in r..s, _) = ∑ i ∈ (Finset.univ : Finset Bool).product J, ∫ t in r..s, work i t
  simp only [periodicMixedTransitionSum, Complex.add_re]
  change (∫ t in r..s, side false t + side true t) = _
  rw [intervalIntegral.integral_add (hsideI false) (hsideI true), hint false, hint true]
  symm
  refine (Finset.sum_product Finset.univ J (fun i => ∫ t in r..s, work i t)).trans ?_
  rw [show (Finset.univ : Finset Bool) = {false, true} by decide, Finset.sum_pair (by decide : false ≠ true)]

/-- A signed energy term larger in modulus than the sum of the assigned
    tolerances forces an actual cell crossing before the endpoint. -/
theorem exists_first_periodicTransitionCell_crossing {r s L : ℝ} (hrs : r ≤ s) (hL : 0 ≤ L)
    (S : Finset ℕ) (N : ℕ) (hN : ∀ k ∈ S, k ≤ N)
    (f v : ℝ → Fin 3 → PeriodicMeanZeroL2)
    (hf : ∀ j, ContinuousOn (fun t => f t j) (Icc r s)) (hv : ∀ j, ContinuousOn (fun t => v t j) (Icc r s))
    (core exterior : Set Phase) (hcore : MeasurableSet core) (hexterior : MeasurableSet exterior)
    (τ : CellLabel → ℝ) (hτ : ∀ i ∈ periodicTransitionLabels L N, 0 < τ i)
    (hexcess : (∑ i ∈ periodicTransitionLabels L N, τ i) <
      |∫ t in r..s, periodicMixedTransitionSum (L := L) S (f t) (v t) core exterior hcore hexterior|) :
    let J := periodicTransitionLabels L N
    let run := periodicTransitionCellRun r L S f v core exterior hcore hexterior
    ∃ i ∈ J, ∃ q ∈ Ioo r s, |run i q| = τ i ∧ ∀ j ∈ J, ∀ t ∈ Ico r q, |run j t| < τ j := by
  intro J run
  apply exists_first_registry_crossing_of_strict_terminal hrs J run τ hτ
    (fun i _ => continuousOn_periodicTransitionCellRun hrs S f v hf hv core exterior hcore hexterior i)
    (fun _ _ => intervalIntegral.integral_same)
  by_contra! h
  have hsplit := integral_periodicMixedTransitionSum_eq_sum_cells hrs hL S N hN f v hf hv core exterior hcore hexterior
  rw [hsplit] at hexcess
  exact hexcess.not_ge ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h))

/-- Transposition of one actual mixed form into the physical source space.
    The input coefficients are restricted to the same section in both slots. -/
noncomputable def periodicMixedRegistrySourceTest (S : Finset ℕ) (E : Finset WaveVector)
    (hE₀ : (0 : WaveVector) ∉ E) (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (second : Bool) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (c : WaveVector → ComplexVelocity) : PhysicalPeriodicSource :=
  let D := E.product (Finset.univ : Finset (Fin 3))
  let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ c
  finitePeriodicSourceTest 1 (D.product D) (periodicMixedSourceKernel S E hE₀ a ha ha₁ v second w)

theorem continuousOn_periodicMixedRegistrySourceTest {I : Set ℝ} (S : Finset ℕ) (E : Finset WaveVector)
    (hE₀ : (0 : WaveVector) ∉ E) (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (second : Bool) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ k l m, Measurable (w k l m))
    (hw₁ : ∀ k l m z, ‖w k l m z‖ ≤ 1) (c : ℝ → WaveVector → ComplexVelocity)
    (hc : ∀ n, ContinuousOn (fun t => c t n) I) :
    ContinuousOn (fun t => periodicMixedRegistrySourceTest S E hE₀ a ha ha₁ second w (c t)) I := by
  apply continuousOn_finitePeriodicSourceTest_one
  intro z _
  unfold periodicMixedSourceKernel
  apply continuousOn_periodicDyadicConvectionAnalysisSum
  · intro i j
    fin_cases i
    · exact continuousOn_const
    · exact continuousOn_const
    · exact continuousOn_periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ c hc j
  · exact hw
  · exact hw₁

private theorem SolvesOn.mixedRegistrySourceTest_pairing {T ν t : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (ht : t ∈ Ico 0 T) (S : Finset ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1) (second : Bool)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ k l m, Measurable (w k l m))
    (hw₁ : ∀ k l m z, ‖w k l m z‖ ≤ 1) :
    let c := velocityFourierCoeff (fun x => u (x, t))
    let f := periodicSolenoidalSectionSignal E hE₀ c
    let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ c
    ⟪periodicMixedRegistrySourceTest S E hE₀ a ha ha₁ second w c,
      normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ =
      periodicDyadicConvectionAnalysisSum S (periodicMixedConvectionSignals f v second) w := by
  classical
  intro c f v
  let cut (n : WaveVector) := if n ∈ E then c n else 0
  have hm (j : Fin 3) : periodicModeSynthesis E (fun n => lerayMode n (cut n) j) =
      periodicModeSynthesis E (fun n => lerayMode n (c n) j) := by
    exact Finset.sum_congr rfl fun k hk => by simp only [cut, if_pos hk]
  have hf : periodicSolenoidalSectionSignal E hE₀ cut = f := by
    funext j
    exact Subtype.ext (hm j)
  have hv : periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ cut = v := by
    have hloc : periodicDyadicLerayLocalizedModes E a ha ha₁ cut = periodicDyadicLerayLocalizedModes E a ha ha₁ c := by
      funext n
      unfold periodicDyadicLerayLocalizedModes
      simp only [hm]
    funext j
    apply Subtype.ext
    change periodicModeSynthesis E (fun n => periodicDyadicLerayLocalizedModes E a ha ha₁ cut n j) =
      periodicModeSynthesis E (fun n => periodicDyadicLerayLocalizedModes E a ha ha₁ c n j)
    rw [hloc]
  have hclock : physicalTime 1 0 t = t := by simp [physicalTime]
  have ht' : physicalTime 1 0 t ∈ Ico 0 T := by rwa [hclock]
  have hs := hu.smoothPeriodicSolenoidal_slice ht
  have h := periodicMixedConvectionAnalysisSum_eq_inner_finiteSourceTest hs.1 hs.2.1 zero_lt_one S E hE₀ a ha ha₁ second w hw hw₁
  change periodicDyadicConvectionAnalysisSum S
    (periodicMixedConvectionSignals (periodicSolenoidalSectionSignal E hE₀ cut)
      (periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ cut) second) w = _ at h
  rw [hf, hv] at h
  rw [normalizedFourierSourceAt, dif_pos ht']
  simpa only [periodicMixedRegistrySourceTest, hclock] using h.symm

set_option maxHeartbeats 850000 in
/-- A retained registry admits an exact transposed test on a cutoff fixed
    by the retained shell list. Enlarging the active mask bands above that
    cutoff cannot increase either input support of this test. -/
theorem periodicMixedConvectionAnalysisSum_eq_inner_low_frequency_source
    {u : Space → Space} (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) (hper : PeriodicField u)
    (K : Finset ℤ) (S : Finset ℕ) (N : ℕ) (hN : ∀ k ∈ S, k < N)
    (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (hK : ∀ k ∈ K, periodicDyadicBandModes k ⊆ E) (hS : ∀ k ∈ S, periodicDyadicBandModes (k : ℤ) ⊆ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (haK : ∀ k ∉ K, ∀ z : PacketTorus × WaveVector, a (k, z) = 0) (second : Bool)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ k l m, Measurable (w k l m))
    (hw₁ : ∀ k l m z, ‖w k l m z‖ ≤ 1) :
    let D := E.filter (fun n => frequencyMagnitude n ≤ 4 * periodicDyadicScale (N : ℤ))
    let pairs := D.product (Finset.univ : Finset (Fin 3))
    let c := velocityFourierCoeff u
    let cut (n : WaveVector) := if n ∈ D then c n else 0
    let f := periodicSolenoidalSectionSignal E hE₀ c
    let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ c
    let vCut := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ cut
    periodicDyadicConvectionAnalysisSum S (periodicMixedConvectionSignals f v second) w =
      ⟪finitePeriodicSourceTest 1 (pairs.product pairs) (periodicMixedSourceKernel S E hE₀ a ha ha₁ vCut second w),
        normalizedFourierSource hu hper zero_lt_one⟫_ℂ := by
  classical
  intro D pairs c cut f v vCut
  let large := E.product (Finset.univ : Finset (Fin 3))
  let H := periodicMixedSourceKernel S E hE₀ a ha ha₁ vCut second w
  let term (d : WaveVector → ComplexVelocity) (z : PeriodicSourceIndex) := d z.1.1 z.1.2 * d z.2.1 z.2.2 * H z
  have hDE : D ⊆ E := Finset.filter_subset _ _
  have hpairs : pairs ⊆ large := fun z hz =>
    Finset.mem_product.mpr ⟨hDE (Finset.mem_product.mp hz).1, (Finset.mem_product.mp hz).2⟩
  have hD₀ (z : PeriodicSourceIndex) (hz : z ∈ pairs.product pairs) : z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 := by
    obtain ⟨hz₁, hz₂⟩ := Finset.mem_product.mp hz
    exact ⟨fun h => hE₀ (h ▸ hDE (Finset.mem_product.mp hz₁).1), fun h => hE₀ (h ▸ hDE (Finset.mem_product.mp hz₂).1)⟩
  have hsame : periodicDyadicConvectionAnalysisSum S (periodicMixedConvectionSignals f v second) w =
      periodicDyadicConvectionAnalysisSum S (periodicMixedConvectionSignals
        (periodicSolenoidalSectionSignal E hE₀ cut) vCut second) w :=
    periodicDyadicMixedConvectionAnalysisSum_eq_of_low_frequency_agreement K S N hN E hE₀ hK hS a ha ha₁ haK c cut
      (fun n hn hlow => (if_pos (Finset.mem_filter.mpr ⟨hn, hlow⟩)).symm) second w
  have hcut (n : WaveVector) (hn : n ∉ E) : cut n = 0 := if_neg (fun h => hn (hDE h))
  rw [hsame, periodicMixedConvectionAnalysisSum_eq_sum_sourceKernel S E hE₀ a ha ha₁ cut hcut second w hw hw₁]
  change (∑ z ∈ large.product large, term cut z) = _
  rw [inner_finitePeriodicSourceTest_normalizedFourierSource hu hper zero_lt_one _ hD₀]
  change (∑ z ∈ large.product large, term cut z) = ∑ z ∈ pairs.product pairs, term c z
  have hzero (z : PeriodicSourceIndex) (hz : z ∉ pairs.product pairs) : term cut z = 0 := by
    by_cases h₁ : z.1.1 ∈ D
    · have h₂ : z.2.1 ∉ D := fun h₂ => hz (Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨h₁, Finset.mem_univ _⟩, Finset.mem_product.mpr ⟨h₂, Finset.mem_univ _⟩⟩)
      simp [term, cut, h₂]
    · simp [term, cut, h₁]
  calc
    _ = ∑ z ∈ pairs.product pairs, term cut z :=
      (Finset.sum_subset (Finset.product_subset_product hpairs hpairs) (fun z _ hz => hzero z hz)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro z hz
      obtain ⟨hz₁, hz₂⟩ := Finset.mem_product.mp hz
      simp only [term, cut, if_pos (Finset.mem_product.mp hz₁).1, if_pos (Finset.mem_product.mp hz₂).1]

set_option maxHeartbeats 1000000 in
/-- A charged physical mixed test emits an ownership packet bundle before
    the end of the crossing. The normalization bound is fixed on the whole
    regular block and applies to every earlier endpoint. -/
theorem SolvesOn.mixedRegistry_charge_emits_ownership_packets {T ν r s : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hr : 0 ≤ r) (hs : s < T) (S : Finset ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1) (second : Bool)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ k l m, Measurable (w k l m))
    (hw₁ : ∀ k l m z, ‖w k l m z‖ ≤ 1) :
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    let f (t : ℝ) := periodicSolenoidalSectionSignal E hE₀ (c t)
    let v (t : ℝ) := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ (c t)
    let work (t : ℝ) := (periodicDyadicConvectionAnalysisSum S (periodicMixedConvectionSignals (f t) (v t) second) w).re
    ∃ M > (0 : ℝ), ∀ q ∈ Ioc r s, ∀ b > (0 : ℝ), b ≤ |∫ t in r..q, work t| →
      ∃ P : Finset OwnershipInteractionPacketIndex,
        (∀ z ∈ P, (ownershipInputPacketModes z.2.1 ∩ E).Nonempty ∧ (ownershipInputPacketModes z.2.2 ∩ E).Nonempty) ∧
        (b / (2 * M * Real.sqrt (q - r))) ^ 2 ≤
          ∑ z ∈ P, ‖∫ t in Ioc r q, ⟪ownershipInteractionPacketAtom (r := r) (s := q) z t,
            normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2 := by
  classical
  intro c f v work
  let G (t : ℝ) := periodicMixedRegistrySourceTest S E hE₀ a ha ha₁ second w (c t)
  let F := normalizedFourierSourceAt hu zero_lt_one 0
  have hc (n : WaveVector) : ContinuousOn (fun t => c t n) (Icc r s) :=
    (hu.continuousOn_velocityFourierCoeff hs n).mono (Icc_subset_Icc_left hr)
  have hG := continuousOn_periodicMixedRegistrySourceTest S E hE₀ a ha ha₁ second w hw hw₁ c hc
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hG
  let M := max 1 M₀
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨M, hM, fun q hq b hb hcharge => ?_⟩
  let μ := ownershipTimeMeasure r q
  have hI : Ioc r q ⊆ Icc r s := fun _ ht => ⟨ht.1.le, ht.2.trans hq.2⟩
  haveI : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr ((measure_mono hI).trans_lt isCompact_Icc.measure_lt_top).ne
  have hbound : ∀ᵐ t ∂μ, ‖G t‖ ≤ M := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (Ioc r q) from measurableSet_Ioc)] with t ht
    exact (hM₀ t (hI ht)).trans (le_max_right _ _)
  have hg : MemLp G 2 μ := MemLp.of_bound
    ((hG.mono hI).aestronglyMeasurable measurableSet_Ioc) M hbound
  have hnorm := norm_toLp_annularSource_le hq.1 hM.le hg hbound
  have hF := hu.memLp_physicalPeriodicSource hr (hq.2.trans_lt hs)
  have hGI : Integrable (fun t => ⟪G t, F t⟫_ℂ) μ := by
    refine (L2.integrable_inner (𝕜 := ℂ) (hg.toLp G) (hF.toLp F)).congr ?_
    filter_upwards [hg.coeFn_toLp, hF.coeFn_toLp] with t hgt hft
    rw [show hg.toLp G t = G t from hgt, show hF.toLp F t = F t from hft]
  have hreal : (∫ t in Ioc r q, ⟪G t, F t⟫_ℂ).re = ∫ t in r..q, work t := by
    calc
      _ = ∫ t in Ioc r q, (⟪G t, F t⟫_ℂ).re := (Complex.reCLM.integral_comp_comm hGI).symm
      _ = ∫ t in Ioc r q, work t := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (show MeasurableSet (Ioc r q) from measurableSet_Ioc)] with t ht
        exact congrArg Complex.re (hu.mixedRegistrySourceTest_pairing
          ⟨hr.trans ht.1.le, ht.2.trans_lt (hq.2.trans_lt hs)⟩ S E hE₀ a ha ha₁ second w hw hw₁)
      _ = _ := (intervalIntegral.integral_of_le hq.1.le).symm
  have hforce : b ≤ ‖∫ t in Ioc r q, ⟪G t, F t⟫_ℂ‖ :=
    (hcharge.trans_eq (congrArg abs hreal.symm)).trans (Complex.abs_re_le_norm _)
  have hspan (t : ℝ) (_ : t ∈ Ioc r q) (z : OwnershipSpatialSourceIndex)
      (hz : ¬((ownershipInputPacketModes z.1 ∩ E).Nonempty ∧ (ownershipInputPacketModes z.2 ∩ E).Nonempty)) :
      ⟪physicalSourcePacketAtom z, G t⟫_ℂ = 0 :=
    inner_physicalSourcePacketAtom_finitePeriodicSourceTest_eq_zero_of_disjoint E _
      (fun _ hi => ⟨(Finset.mem_product.mp (Finset.mem_product.mp hi).1).1,
        (Finset.mem_product.mp (Finset.mem_product.mp hi).2).1⟩) _ z hz
  obtain ⟨P, hP, hsum⟩ := hu.exists_band_supported_ownership_packet_charge hr hq.1 (hq.2.trans_lt hs)
    hb E G hg hnorm hspan hforce
  refine ⟨P, hP, ?_⟩
  have hlen := Real.sqrt_pos.mpr (sub_pos.mpr hq.1)
  have hmul : (M * Real.sqrt (q - r)) ^ 2 * (b / (2 * M * Real.sqrt (q - r))) ^ 2 = b ^ 2 / 4 := by
    field_simp [hM.ne', hlen.ne']
    ring
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (mul_pos hM hlen))
  rw [hmul]
  exact (by nlinarith only [sq_nonneg b] : b ^ 2 / 4 ≤ b ^ 2 / 2).trans hsum

/-- The earlier input cluster of a mixed registry crossing. Both input
    slots retain their physical frequency support. A subthreshold reset
    gives a fixed solenoidal velocity parent before the terminal strip. -/
def PeriodicRegistryInputParent {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (E : Finset WaveVector) (R r s charge : ℝ) : Prop :=
  ∃ M > (0 : ℝ), ∃ C > (0 : ℝ), ∃ P : Finset OwnershipInputPacketIndex,
    (∀ z ∈ P, (ownershipInputPacketModes z ∩ E).Nonempty) ∧
      let d := charge / (2 * M * Real.sqrt (s - r))
      let frontier := d / (4 * Real.sqrt (s - r))
      (∃ t ∈ Ioc r (s - d ^ 2 / (4 * C ^ 2)), frontier ≤ hu.ownershipInputClusterPower P t) ∧
        (frontier ≤ hu.ownershipInputClusterPower P r ∨
          AnnularVelocityParent u r (s - d ^ 2 / (8 * C ^ 2)) 1 R (Real.sqrt frontier / (4 * R)) frontier)

set_option maxHeartbeats 850000 in
/-- An actual charged registry cell supplies an earlier velocity parent
    whenever the input cluster starts below its crossing level. -/
theorem SolvesOn.mixedRegistry_charge_earlier_velocity_parent {T ν r s R charge : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hr : 0 ≤ r) (hrs : r < s) (hs : s < T) (hR : 0 < R) (hb : 0 < charge)
    (S : Finset ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (hRband : ∀ n ∈ E, frequencyMagnitude n ≤ R)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1) (second : Bool)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ k l m, Measurable (w k l m))
    (hw₁ : ∀ k l m z, ‖w k l m z‖ ≤ 1) :
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    let f (t : ℝ) := periodicSolenoidalSectionSignal E hE₀ (c t)
    let v (t : ℝ) := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ (c t)
    let work (t : ℝ) := (periodicDyadicConvectionAnalysisSum S (periodicMixedConvectionSignals (f t) (v t) second) w).re
    charge ≤ |∫ t in r..s, work t| → PeriodicRegistryInputParent hu E R r s charge := by
  classical
  intro c f v work hcharge
  obtain ⟨M, hM, hpacket⟩ := hu.mixedRegistry_charge_emits_ownership_packets hr hs S E hE₀ a ha ha₁ second w hw hw₁
  obtain ⟨J, hJ, hmass⟩ := hpacket s ⟨hrs, le_rfl⟩ charge hb hcharge
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hu.continuousOn_physicalPeriodicSource hs).mono (Icc_subset_Icc_left hr))
  let C := max 1 C₀
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hcap (t : ℝ) (ht : t ∈ Icc r s) : cellIntegral 0 (gradientSquared (fun x => u (x, t))) ≤ C := by
    have hclock : physicalTime 1 0 t = t := by simp [physicalTime]
    have hreg : physicalTime 1 0 t ∈ Ico 0 T := by
      rw [hclock]
      exact ⟨hr.trans ht.1, ht.2.trans_lt hs⟩
    have hnorm := hC₀ t ht
    rw [normalizedFourierSourceAt, dif_pos hreg, norm_normalizedFourierSource _ _ zero_lt_one 0,
      inv_one, one_mul, hclock] at hnorm
    exact hnorm.trans (le_max_right _ _)
  let P := (J.image fun z => z.2.1) ∪ (J.image fun z => z.2.2)
  have hP (z : OwnershipInteractionPacketIndex) (hz : z ∈ J) : z.2.1 ∈ P ∧ z.2.2 ∈ P :=
    ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz), Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)⟩
  have hoverlap (z : OwnershipInputPacketIndex) (hz : z ∈ P) : (ownershipInputPacketModes z ∩ E).Nonempty := by
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      exact (hJ w hw).1
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      exact (hJ w hw).2
  have hband (n : WaveVector) (hn : n ∈ ownershipInputClusterModes P) : frequencyMagnitude n ≤ 4 * R := by
    obtain ⟨z, hz, hn'⟩ := Finset.mem_biUnion.mp hn
    obtain ⟨k, hk⟩ := hoverlap z hz
    obtain ⟨hkz, hkE⟩ := Finset.mem_inter.mp hk
    have hkR := mem_annularCutoffModes.mpr ⟨fun h => hE₀ (h ▸ hkE), hRband k hkE⟩
    exact ownershipInputPacket_frequency_le_of_cutoff_overlap ⟨k, Finset.mem_inter.mpr ⟨hkz, hkR⟩⟩ hn'
  let d := charge / (2 * M * Real.sqrt (s - r))
  let frontier := d / (4 * Real.sqrt (s - r))
  have hd : 0 < d := by dsimp only [d]; positivity [sub_pos.mpr hrs]
  have hfrontier : 0 < frontier := by dsimp only [frontier]; positivity [sub_pos.mpr hrs]
  have hfirst := hu.exists_earlier_ownership_input_cluster hr hrs hs hd hC J P hP hcap hmass
  refine ⟨M, hM, C, hC, P, hoverlap, hfirst, ?_⟩
  by_cases hreset : hu.ownershipInputClusterPower P r < frontier
  · right
    obtain ⟨q, hq, hhit, hearly⟩ :=
      hu.exists_earlier_ownership_input_first_crossing hr hrs hs hd hC J P hP hcap hreset hmass
    have hqT := (hq.2.trans (sub_le_self _ (by positivity))).trans_lt hs
    have hstrip : q < s - d ^ 2 / (8 * C ^ 2) := by
      apply hq.2.trans_lt
      have hlen : 0 < d ^ 2 / (8 * C ^ 2) := by positivity
      have heq : d ^ 2 / (4 * C ^ 2) = 2 * (d ^ 2 / (8 * C ^ 2)) := by
        field_simp [hC.ne']
        ring
      rw [heq]
      linarith only [hlen]
    change AnnularVelocityParent u r (s - d ^ 2 / (8 * C ^ 2)) 1 R (Real.sqrt frontier / (4 * R)) frontier
    refine ⟨q, ⟨hq.1, hstrip⟩, ownershipInputClusterModes P, ?_, ?_, ?_⟩
    · simpa only [mul_one] using hband
    · have hhit' : hu.ownershipInputClusterPower P q = frontier := hhit
      rw [one_mul, ← hhit']
      exact hu.ownershipInputClusterPower_le_bandGradient ⟨hr.trans hq.1.le, hqT⟩ P
    · simpa only [Real.sqrt_one, one_mul] using
        hu.exists_velocity_test_at_input_cluster_first_crossing hr hq.1.le hqT hfrontier (by positivity) P hband hhit hearly
  · exact Or.inl (le_of_not_gt hreset)

set_option maxHeartbeats 850000 in
/-- An energy excess above the error and the registry budget forces a first
    physical cell crossing and an earlier charged input cluster. -/
theorem SolvesOn.periodicRegistry_energy_excess_earlier_parent {T ν r s L R energy error : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (hL : 0 ≤ L) (hR : 0 < R)
    (S : Finset ℕ) (N : ℕ) (hN : ∀ k ∈ S, k ≤ N)
    (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (hRband : ∀ n ∈ E, frequencyMagnitude n ≤ R)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (core exterior : Set Phase) (hcore : MeasurableSet core) (hexterior : MeasurableSet exterior)
    (τ : CellLabel → ℝ) (hτ : ∀ i ∈ periodicTransitionLabels L N, 0 < τ i) :
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    let f (t : ℝ) := periodicSolenoidalSectionSignal E hE₀ (c t)
    let v (t : ℝ) := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ (c t)
    let J := periodicTransitionLabels L N
    let run := periodicTransitionCellRun r L S f v core exterior hcore hexterior
    energy + (∫ t in r..s, periodicMixedTransitionSum (L := L) S (f t) (v t) core exterior hcore hexterior) ≤ error →
    error + (∑ i ∈ J, τ i) < energy →
    ∃ i ∈ J, ∃ q ∈ Ioo r s, |run i q| = τ i ∧
      (∀ j ∈ J, ∀ t ∈ Ico r q, |run j t| < τ j) ∧ PeriodicRegistryInputParent hu E R r q (τ i) := by
  intro c f v J run henergy hgap
  let work := ∫ t in r..s, periodicMixedTransitionSum (L := L) S (f t) (v t) core exterior hcore hexterior
  have hexcess : (∑ i ∈ J, τ i) < |work| := by
    have hsign : (∑ i ∈ J, τ i) < -work := by linarith only [henergy, hgap]
    exact hsign.trans_le (neg_le_abs work)
  have hc (n : WaveVector) : ContinuousOn (fun t => c t n) (Icc r s) :=
    (hu.continuousOn_velocityFourierCoeff hs n).mono (Icc_subset_Icc_left hr)
  have hf := continuousOn_periodicSolenoidalSectionSignal E hE₀ c hc
  have hv := continuousOn_periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ c hc
  obtain ⟨i, hi, q, hq, hhit, hfirst⟩ := exists_first_periodicTransitionCell_crossing hrs hL S N hN f v hf hv
    core exterior hcore hexterior τ hτ hexcess
  refine ⟨i, hi, q, hq, hhit, hfirst, ?_⟩
  exact hu.mixedRegistry_charge_earlier_velocity_parent hr hq.1 (hq.2.trans hs) hR (hτ i hi) S E hE₀ hRband a ha ha₁ i.1
    (fun a b c => (periodicTransitionCell L core exterior hcore hexterior i a b c).indicator (fun _ => 1))
    (fun a b c => measurable_const.indicator (measurableSet_periodicTransitionCell L core exterior hcore hexterior i a b c))
    (fun a b c => norm_indicator_one_le (periodicTransitionCell L core exterior hcore hexterior i a b c)) hhit.ge

end NavierStokes
