import PeriodicTransitionRegistry
import PeriodicRecurrentEnergy
import TerminalFourier

/-!
# Fourier transposition of selected registry work

On fixed shell lists the selected integral is a finite form in physical
Fourier coefficients. The selector enters the tensor before the sums are
taken. This representation gives continuity of the signed work and of its
running integral for the actual localized velocity.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NavierStokes

local notation "PacketPoint" => PacketTorus × WaveVector
local notation "PacketTriple" => PacketPoint × PacketPoint × PacketPoint
local notation "packetProdMeasure" => (periodicPacketMeasure.prod (periodicPacketMeasure.prod periodicPacketMeasure))

private noncomputable def selectedConvectionIntegrand (k : Fin 3 → ℤ) (e : Fin 3 → ComplexVelocity)
    (F : Fin 3 → PeriodicPhaseL2) (w : PacketTriple → ℂ) (z : PacketTriple) : ℂ :=
  w z * (periodicDyadicConvectionKernel (k 0) (k 1) (k 2) z.1 z.2.1 z.2.2 (e 0) (e 1) (e 2) *
    (centeredPeriodicSynthesisCoefficient (F 0) z.1 * centeredPeriodicSynthesisCoefficient (F 1) z.2.1 *
      (starRingEnd ℂ) (centeredPeriodicSynthesisCoefficient (F 2) z.2.2)))

private theorem integrable_selectedConvectionIntegrand (k : Fin 3 → ℤ) (e : Fin 3 → ComplexVelocity)
    (F : Fin 3 → PeriodicPhaseL2) (w : PacketTriple → ℂ) (hw : Measurable w)
    (hw₁ : ∀ z, ‖w z‖ ≤ 1) : Integrable (selectedConvectionIntegrand k e F w) packetProdMeasure := by
  have h := (inner_periodicDyadicShellSolenoidal_convection_eq_integral
    (k 0) (k 1) (k 2) (F 0) (F 1) (F 2) (e 0) (e 1) (e 2)).1
  exact h.bdd_mul hw.aestronglyMeasurable (Eventually.of_forall hw₁)

private theorem coeFn_periodicPhaseL2_sum_smul {ι : Type*} (J : Finset ι)
    (d : ι → ℂ) (F : ι → PeriodicPhaseL2) :
    ((∑ i ∈ J, d i • F i : PeriodicPhaseL2) : PacketPoint → ℂ) =ᶠ[ae periodicPacketMeasure]
      fun z => ∑ i ∈ J, d i * F i z := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Lp.coeFn_zero (μ := periodicPacketMeasure) (p := 2) (E := ℂ))
  | insert i J hi hJ =>
    rw [Finset.sum_insert hi]
    filter_upwards [hJ, Lp.coeFn_smul (d i) (F i), Lp.coeFn_add (d i • F i) (∑ j ∈ J, d j • F j)] with z hz hs ha
    simpa only [Finset.sum_insert hi, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hs, hz] using ha

private theorem centeredPeriodicSynthesisCoefficient_sum_smul_ae {ι : Type*} (J : Finset ι)
    (d : ι → ℂ) (F : ι → PeriodicPhaseL2) :
    (fun z => centeredPeriodicSynthesisCoefficient (∑ i ∈ J, d i • F i) z) =ᶠ[ae periodicPacketMeasure]
      fun z => ∑ i ∈ J, d i * centeredPeriodicSynthesisCoefficient (F i) z := by
  filter_upwards [coeFn_periodicPhaseL2_sum_smul J d F] with z hz
  simp only [centeredPeriodicSynthesisCoefficient, hz, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

set_option maxHeartbeats 1100000 in
/-- Expansion in finite component bases commutes with a measurable packet
    selector. The conjugated test coefficients appear in the third slot. -/
theorem periodicDyadicSelectedConvectionForm_sum_smul {ι : Type*}
    (k : Fin 3 → ℤ) (e : Fin 3 → ComplexVelocity) (J : Fin 3 → Finset ι)
    (d : Fin 3 → ι → ℂ) (F : Fin 3 → ι → PeriodicPhaseL2) (w : PacketTriple → ℂ)
    (hw : Measurable w) (hw₁ : ∀ z, ‖w z‖ ≤ 1) :
    periodicDyadicSelectedConvectionForm k e (fun i => ∑ n ∈ J i, d i n • F i n) w =
      ∑ a ∈ J 0, ∑ b ∈ J 1, ∑ c ∈ J 2, (d 0 a * d 1 b * (starRingEnd ℂ) (d 2 c)) *
        periodicDyadicSelectedConvectionForm k e ![F 0 a, F 1 b, F 2 c] w := by
  let V (a b c : ι) : Fin 3 → PeriodicPhaseL2 := ![F 0 a, F 1 b, F 2 c]
  let μ := periodicPacketMeasure
  let η (a b c : ι) := d 0 a * d 1 b * (starRingEnd ℂ) (d 2 c)
  let T (a b c : ι) (z : PacketTriple) := η a b c * selectedConvectionIntegrand k e (V a b c) w z
  have hI (a b c : ι) : Integrable (T a b c) packetProdMeasure :=
    (integrable_selectedConvectionIntegrand k e (V a b c) w hw hw₁).const_mul _
  have hC (i : Fin 3) := centeredPeriodicSynthesisCoefficient_sum_smul_ae (J i) (d i) (F i)
  have h₀ := (hC 0).comp_tendsto (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ.prod μ)).tendsto_ae
  have h₁ := ((hC 1).comp_tendsto (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).tendsto_ae).comp_tendsto
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ.prod μ)).tendsto_ae
  have h₂ := ((hC 2).comp_tendsto (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).tendsto_ae).comp_tendsto
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ.prod μ)).tendsto_ae
  change (∫ z, selectedConvectionIntegrand k e (fun i => ∑ n ∈ J i, d i n • F i n) w z ∂packetProdMeasure) = _
  calc
    _ = ∫ z, ∑ a ∈ J 0, ∑ b ∈ J 1, ∑ c ∈ J 2, T a b c z ∂packetProdMeasure := by
      apply integral_congr_ae
      filter_upwards [h₀, h₁, h₂] with z hz₀ hz₁ hz₂
      simp only [Function.comp_apply] at hz₀ hz₁ hz₂
      simp only [selectedConvectionIntegrand, hz₀, hz₁, hz₂, map_sum, map_mul]
      rw [Finset.sum_mul_sum (J 0) (J 1)]
      simp only [Finset.sum_mul]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
      have hV₀ : V a b c 0 = F 0 a := rfl
      have hV₁ : V a b c 1 = F 1 b := rfl
      have hV₂ : V a b c 2 = F 2 c := rfl
      simp only [T, η, selectedConvectionIntegrand, hV₀, hV₁, hV₂]
      ring
    _ = ∑ a ∈ J 0, ∑ b ∈ J 1, ∑ c ∈ J 2, ∫ z, T a b c z ∂packetProdMeasure := by
      rw [integral_finset_sum (J 0) (fun a _ => integrable_finset_sum (J 1) fun b _ =>
        integrable_finset_sum (J 2) fun c _ => hI a b c)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_finset_sum (J 1) (fun b _ => integrable_finset_sum (J 2) fun c _ => hI a b c)]
      exact Finset.sum_congr rfl fun b _ => integral_finset_sum (J 2) fun c _ => hI a b c
    _ = _ := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
      exact integral_smul (η a b c) (selectedConvectionIntegrand k e (V a b c) w)

/-- The analyzed Fourier basis mode on a prescribed dyadic shell. -/
noncomputable def periodicDyadicAnalyzedMode (k : ℤ) (n : WaveVector) : PeriodicPhaseL2 :=
  periodicPacketIsometry (periodicGaussianWindow (periodicDyadicScale k))
    (lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k))
    ((periodicDyadicBand k n : ℂ) • UnitAddTorus.mFourierBasis n)

theorem periodicDyadicUnmaskedShellCoefficients_eq_sum_analyzedModes (k : ℤ) (f : PeriodicSignalL2) :
    periodicDyadicUnmaskedShellCoefficients k f = ∑ n ∈ periodicDyadicBandModes k,
      UnitAddTorus.mFourierCoeff f n • periodicDyadicAnalyzedMode k n := by
  simp only [periodicDyadicUnmaskedShellCoefficients, periodicFourierBand, periodicModeSynthesis, map_sum, map_smul,
    periodicDyadicAnalyzedMode, smul_smul, mul_comm]

/-- The selected shell pairing is an exact contraction with a finite tensor in
    the physical Fourier indices. The tensor includes the original selector. -/
theorem periodicDyadicSelectedConvectionForm_eq_sum_analyzedModes (k : Fin 3 → ℤ)
    (e : Fin 3 → ComplexVelocity) (f : Fin 3 → PeriodicSignalL2) (w : PacketTriple → ℂ)
    (hw : Measurable w) (hw₁ : ∀ z, ‖w z‖ ≤ 1) :
    periodicDyadicSelectedConvectionForm k e (fun i => periodicDyadicUnmaskedShellCoefficients (k i) (f i)) w =
      ∑ a ∈ periodicDyadicBandModes (k 0), ∑ b ∈ periodicDyadicBandModes (k 1), ∑ c ∈ periodicDyadicBandModes (k 2),
        (UnitAddTorus.mFourierCoeff (f 0) a * UnitAddTorus.mFourierCoeff (f 1) b *
          (starRingEnd ℂ) (UnitAddTorus.mFourierCoeff (f 2) c)) *
        periodicDyadicSelectedConvectionForm k e
          ![periodicDyadicAnalyzedMode (k 0) a, periodicDyadicAnalyzedMode (k 1) b, periodicDyadicAnalyzedMode (k 2) c] w := by
  simp_rw [periodicDyadicUnmaskedShellCoefficients_eq_sum_analyzedModes]
  exact periodicDyadicSelectedConvectionForm_sum_smul k e (fun i => periodicDyadicBandModes (k i))
    (fun i n => UnitAddTorus.mFourierCoeff (f i) n) (fun i n => periodicDyadicAnalyzedMode (k i) n) w hw hw₁

private noncomputable def periodicDyadicShellAnalysisCLM (k : ℤ) :
    PeriodicMeanZeroL2 →L[ℂ] PeriodicPhaseL2 :=
  (periodicPacketIsometry (periodicGaussianWindow (periodicDyadicScale k))
    (lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k))).toContinuousLinearMap.comp
      ((periodicFourierBandCLM (periodicDyadicBandModes k) (periodicDyadicBand k)).comp periodicMeanZero.subtypeL)

private theorem periodicDyadicShellAnalysisCLM_apply (k : ℤ) (f : PeriodicMeanZeroL2) :
    periodicDyadicShellAnalysisCLM k f = periodicDyadicUnmaskedShellCoefficients k f := by
  simp only [periodicDyadicShellAnalysisCLM, ContinuousLinearMap.comp_apply, periodicFourierBandCLM_apply,
    periodicDyadicUnmaskedShellCoefficients]
  rfl

set_option maxHeartbeats 1300000 in
/-- The full selected work distributes exactly over finite component bases.
    This permits moving fixed linear input masks onto the test tensor. -/
theorem periodicDyadicConvectionAnalysisSum_sum_smul {ι : Type*} (S : Finset ℕ) (J : Fin 3 → Finset ι)
    (d : Fin 3 → ι → ℂ) (f : Fin 3 → ι → Fin 3 → PeriodicMeanZeroL2)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ a b c, Measurable (w a b c))
    (hw₁ : ∀ a b c z, ‖w a b c z‖ ≤ 1) :
    periodicDyadicConvectionAnalysisSum S (fun i => ∑ x ∈ J i, d i x • f i x) w =
      ∑ x ∈ J 0, ∑ y ∈ J 1, ∑ z ∈ J 2, (d 0 x * d 1 y * (starRingEnd ℂ) (d 2 z)) *
        periodicDyadicConvectionAnalysisSum S ![f 0 x, f 1 y, f 2 z] w := by
  let e (i j l : Fin 3) : Fin 3 → ComplexVelocity := ![Pi.single i 1, Pi.single j 1, Pi.single l 1]
  let k (a b c : ℕ) : Fin 3 → ℤ := ![(a : ℤ), (b : ℤ), (c : ℤ)]
  let F (i j l : Fin 3) (a b c : ℕ) (r : Fin 3) (x : ι) :=
    periodicDyadicUnmaskedShellCoefficients (k a b c r) (f r x (![i, j, l] r))
  let A (i j l : Fin 3) (a b c : ℕ) (x y z : ι) :=
    periodicDyadicSelectedConvectionForm (k a b c) (e i j l)
      ![periodicDyadicUnmaskedShellCoefficients a (f 0 x i), periodicDyadicUnmaskedShellCoefficients b (f 1 y j),
        periodicDyadicUnmaskedShellCoefficients c (f 2 z l)] (w a b c)
  let M (r : Fin 3) := ∑ x ∈ J r, d r x • f r x
  have hLift (i j l : Fin 3) (a b c : ℕ) :
      (fun r => ∑ x ∈ J r, d r x • F i j l a b c r x) =
        ![periodicDyadicUnmaskedShellCoefficients a (M 0 i), periodicDyadicUnmaskedShellCoefficients b (M 1 j),
          periodicDyadicUnmaskedShellCoefficients c (M 2 l)] := by
    have h (k₀ : ℕ) (r i₀ : Fin 3) : ∑ x ∈ J r, d r x • periodicDyadicUnmaskedShellCoefficients k₀ (f r x i₀) =
        periodicDyadicUnmaskedShellCoefficients k₀ (M r i₀) := by
      dsimp only [M]
      simp only [Finset.sum_apply, Pi.smul_apply, ← periodicDyadicShellAnalysisCLM_apply, map_sum, map_smul]
    funext r
    fin_cases r
    · exact h a 0 i
    · exact h b 1 j
    · exact h c 2 l
  have hTerm (i j l : Fin 3) (a b c : ℕ) :
      periodicDyadicSelectedConvectionForm (k a b c) (e i j l)
        ![periodicDyadicUnmaskedShellCoefficients a (M 0 i), periodicDyadicUnmaskedShellCoefficients b (M 1 j),
          periodicDyadicUnmaskedShellCoefficients c (M 2 l)] (w a b c) =
      ∑ x ∈ J 0, ∑ y ∈ J 1, ∑ z ∈ J 2, (d 0 x * d 1 y * (starRingEnd ℂ) (d 2 z)) * A i j l a b c x y z := by
    rw [← hLift i j l a b c]
    exact periodicDyadicSelectedConvectionForm_sum_smul _ _ J d (F i j l a b c) _ (hw a b c) (hw₁ a b c)
  calc
    _ = ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S,
        ∑ x ∈ J 0, ∑ y ∈ J 1, ∑ z ∈ J 2, (d 0 x * d 1 y * (starRingEnd ℂ) (d 2 z)) * A i j l a b c x y z := by
      unfold periodicDyadicConvectionAnalysisSum periodicDyadicConvectionAnalysisBox
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => hTerm i j l a b c
    _ = _ := by
      simp_rw [Finset.sum_comm (t := J 2), Finset.sum_comm (t := J 1), Finset.sum_comm (t := J 0)]
      simp only [periodicDyadicConvectionAnalysisSum, periodicDyadicConvectionAnalysisBox, Finset.mul_sum]
      rfl

private theorem continuousOn_selectedConvectionForm_analyzed {X : Type*} [TopologicalSpace X] {I : Set X}
    (k : Fin 3 → ℤ) (e : Fin 3 → ComplexVelocity) (f : X → Fin 3 → PeriodicSignalL2)
    (hf : ∀ i, ContinuousOn (fun t => f t i) I) (w : PacketTriple → ℂ)
    (hw : Measurable w) (hw₁ : ∀ z, ‖w z‖ ≤ 1) :
    ContinuousOn (fun t => periodicDyadicSelectedConvectionForm k e
      (fun i => periodicDyadicUnmaskedShellCoefficients (k i) (f t i)) w) I := by
  simp_rw [periodicDyadicSelectedConvectionForm_eq_sum_analyzedModes k e _ w hw hw₁]
  refine continuousOn_finset_sum _ fun a _ => continuousOn_finset_sum _ fun b _ => continuousOn_finset_sum _ fun c _ => ?_
  have h (i : Fin 3) (n : WaveVector) : ContinuousOn (fun t => UnitAddTorus.mFourierCoeff (f t i) n) I :=
    (periodicModeFunctional n).continuous.comp_continuousOn (hf i)
  exact (((h 0 a).mul (h 1 b)).mul (Complex.continuous_conj.comp_continuousOn (h 2 c))).mul continuousOn_const

/-- A fixed measurable packet selector defines continuous work on finite
    shell lists when the input signals vary continuously in `L²`. -/
theorem continuousOn_periodicDyadicConvectionAnalysisSum {X : Type*} [TopologicalSpace X] {I : Set X}
    (S : Finset ℕ) (f : X → Fin 3 → Fin 3 → PeriodicMeanZeroL2)
    (hf : ∀ i j, ContinuousOn (fun t => f t i j) I)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ a b c, Measurable (w a b c))
    (hw₁ : ∀ a b c z, ‖w a b c z‖ ≤ 1) :
    ContinuousOn (fun t => periodicDyadicConvectionAnalysisSum S (f t) w) I := by
  unfold periodicDyadicConvectionAnalysisSum periodicDyadicConvectionAnalysisBox
  refine continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j _ => continuousOn_finset_sum _ fun l _ => ?_
  refine continuousOn_finset_sum _ fun a _ => continuousOn_finset_sum _ fun b _ => continuousOn_finset_sum _ fun c _ => ?_
  let k : Fin 3 → ℤ := ![(a : ℤ), (b : ℤ), (c : ℤ)]
  let e : Fin 3 → ComplexVelocity := ![Pi.single i 1, Pi.single j 1, Pi.single l 1]
  let g (t : X) : Fin 3 → PeriodicSignalL2 := ![↑(f t 0 i), ↑(f t 1 j), ↑(f t 2 l)]
  have hg (r : Fin 3) : ContinuousOn (fun t => g t r) I := by
    fin_cases r
    · exact continuous_subtype_val.comp_continuousOn (hf 0 i)
    · exact continuous_subtype_val.comp_continuousOn (hf 1 j)
    · exact continuous_subtype_val.comp_continuousOn (hf 2 l)
  have heq (t : X) : (fun r => periodicDyadicUnmaskedShellCoefficients (k r) (g t r)) =
      ![periodicDyadicUnmaskedShellCoefficients a (f t 0 i), periodicDyadicUnmaskedShellCoefficients b (f t 1 j),
        periodicDyadicUnmaskedShellCoefficients c (f t 2 l)] := by
    funext r
    fin_cases r <;> rfl
  simpa only [heq] using continuousOn_selectedConvectionForm_analyzed k e g hg (w a b c) (hw a b c) (hw₁ a b c)

/-- The running real pairings of a fixed finite shell form are continuous,
    including at the reset time. -/
theorem continuousOn_integral_periodicDyadicConvectionAnalysisSum {r s : ℝ} (hrs : r ≤ s)
    (S : Finset ℕ) (f : ℝ → Fin 3 → Fin 3 → PeriodicMeanZeroL2)
    (hf : ∀ i j, ContinuousOn (fun t => f t i j) (Icc r s))
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ a b c, Measurable (w a b c))
    (hw₁ : ∀ a b c z, ‖w a b c z‖ ≤ 1) :
    ContinuousOn (fun q => ∫ t in r..q, (periodicDyadicConvectionAnalysisSum S (f t) w).re) (Icc r s) := by
  have hc := Complex.continuous_re.comp_continuousOn (continuousOn_periodicDyadicConvectionAnalysisSum S f hf w hw hw₁)
  have hI := hc.intervalIntegrable_of_Icc (μ := volume) hrs
  simpa only [uIcc_of_le hrs] using
    intervalIntegral.continuousOn_primitive_interval' hI (left_mem_uIcc : r ∈ uIcc r s)

/-- The shell cutoff, modulation labels, and their tolerances can be chosen
    from the regular block bounds before selecting the core and exterior.
    If the retained cells stay within tolerance, the full running transition
    work stays below the prescribed error. -/
theorem exists_uniform_coreExterior_registry_tolerance {L r s ε : ℝ} (hL : 0 ≤ L) (hε : 0 < ε)
    (B D : Fin 3 → ℝ) (hB : ∀ i, 0 ≤ B i) (hD : ∀ i, 0 ≤ D i) :
    ∃ N : ℕ, ∃ δ > (0 : ℝ),
      ∀ (second : Bool) (core exterior : Set PeriodicFramePhase) (hc : MeasurableSet core) (he : MeasurableSet exterior)
      (S : Finset ℕ) (f : ℝ → Fin 3 → Fin 3 → PeriodicMeanZeroL2),
      (∀ i j, ContinuousOn (fun t => f t i j) (Icc r s)) →
      (∀ t ∈ Icc r s, ∀ i j, periodicDyadicCoefficientPower (periodicConvectionAnalysisWeight i) univ
        (periodicDyadicGaussianIsometry (f t i j)) ≤ ENNReal.ofReal (B i ^ 2)) →
      (∀ t ∈ Icc r s, ∀ i j, periodicDyadicCoefficientPower (periodicConvectionAnalysisWeight i + 1) univ
        (periodicDyadicGaussianIsometry (f t i j)) ≤ ENNReal.ofReal (D i ^ 2)) →
      let R := PeriodicConvectionCollarRegions.ofCoreExterior L second core exterior hc he
      let K := S.filter fun k => k < N
      let M := waveBox ⌈L * periodicDyadicScale (N : ℤ)⌉₊
      let J := M.product (M.product M)
      let U (i : WaveVector × WaveVector × WaveVector) (a b c : ℕ) :=
        R.transition a b c ∩ {z : PacketTriple | (z.1.2, z.2.1.2, z.2.2.2) = i}
      ∀ q ∈ Icc r s,
        (∀ i ∈ J, |∫ t in r..q, (periodicDyadicConvectionAnalysisSum K (f t)
          (fun a b c => (U i a b c).indicator (fun _ => 1))).re| ≤ δ) →
        |∫ t in r..q, (R.transitionSum S (f t)).re| < ε := by
  classical
  obtain ⟨C, hC, hcut⟩ := norm_sub_periodicDyadicConvectionAnalysisSum_cutoff_le
  let A := D 0 * B 1 * B 2 + B 0 * D 1 * B 2 + B 0 * B 1 * D 2
  have hA : 0 ≤ A := add_nonneg
    (add_nonneg (mul_nonneg (mul_nonneg (hD 0) (hB 1)) (hB 2)) (mul_nonneg (mul_nonneg (hB 0) (hD 1)) (hB 2)))
    (mul_nonneg (mul_nonneg (hB 0) (hB 1)) (hD 2))
  have hlim : Tendsto (fun n : ℕ => (s - r) * (C * (2 : ℝ)⁻¹ ^ n * A)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [mul_zero, zero_mul] using ((hpow.const_mul C).mul_const A).const_mul (s - r)
  obtain ⟨N, hN⟩ := ((tendsto_order.mp hlim).2 (ε / 2) (by positivity)).exists
  let M := waveBox ⌈L * periodicDyadicScale (N : ℤ)⌉₊
  let n := ((M.product (M.product M)).card : ℝ)
  let δ := ε / (2 * (n + 1))
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hbudget : n * δ ≤ ε / 2 := by
    calc
      _ ≤ (n + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ = _ := by dsimp only [δ]; field_simp
  refine ⟨N, δ, hδ, ?_⟩
  intro second core exterior hc he S f hf hp hp' R K M' J U q hq htol
  have hK (k : ℕ) (hk : k ∈ K) : k ≤ N := (Finset.mem_filter.mp hk).2.le
  have hmeas (V : ℕ → ℕ → ℕ → Set PacketTriple) (hV : ∀ a b c, MeasurableSet (V a b c))
      (S' : Finset ℕ) : IntervalIntegrable (fun t => (periodicDyadicConvectionAnalysisSum S' (f t)
        (fun a b c => (V a b c).indicator (fun _ => 1))).re) volume r q := by
    apply (Complex.continuous_re.comp_continuousOn ?_).intervalIntegrable_of_Icc hq.1
    apply continuousOn_periodicDyadicConvectionAnalysisSum S' f (fun i j => (hf i j).mono (Icc_subset_Icc_right hq.2)) _
      (fun a b c => measurable_const.indicator (hV a b c))
    intro a b c z
    rw [Set.indicator_apply]
    split <;> simp
  have hV (i : WaveVector × WaveVector × WaveVector) (a b c : ℕ) : MeasurableSet (U i a b c) :=
    (R.measurable_transition a b c).inter
      ((measurable_fst.snd.prodMk (measurable_snd.fst.snd.prodMk measurable_snd.snd.snd)) (measurableSet_singleton i))
  have hsmall : |∫ t in r..q, (R.transitionSum K (f t)).re| ≤ ε / 2 := by
    have hsplit (t : ℝ) : (R.transitionSum K (f t)).re = ∑ i ∈ J, (periodicDyadicConvectionAnalysisSum K (f t)
        (fun a b c => (U i a b c).indicator (fun _ => 1))).re := by
      rw [PeriodicConvectionCollarRegions.ofCoreExterior_transitionSum_eq_modulation_cells hL second core exterior hc he K N hK,
        Complex.re_sum]
    simp only [hsplit]
    rw [intervalIntegral.integral_finset_sum (fun i _ => hmeas (U i) (hV i) K)]
    exact ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum htol)).trans
      (by simpa only [Finset.sum_const, nsmul_eq_mul] using hbudget)
  have hIS : IntervalIntegrable (fun t => (R.transitionSum S (f t)).re) volume r q :=
    hmeas R.transition R.measurable_transition S
  have hIK : IntervalIntegrable (fun t => (R.transitionSum K (f t)).re) volume r q :=
    hmeas R.transition R.measurable_transition K
  have herror : |∫ t in r..q, ((R.transitionSum S (f t)).re - (R.transitionSum K (f t)).re)| < ε / 2 := by
    let E := C * (2 : ℝ)⁻¹ ^ N * A
    have hE : 0 ≤ E := by dsimp only [E]; positivity
    calc
      _ ≤ ∫ t in r..q, |(R.transitionSum S (f t)).re - (R.transitionSum K (f t)).re| := by
        simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
          (f := fun t => (R.transitionSum S (f t)).re - (R.transitionSum K (f t)).re) (μ := volume) hq.1
      _ ≤ ∫ _ in r..q, E := by
        apply intervalIntegral.integral_mono_on hq.1 (hIS.sub hIK).abs intervalIntegrable_const
        intro t ht
        rw [← Complex.sub_re]
        refine (Complex.abs_re_le_norm _).trans (hcut S N (f t)
          (fun a b c => (R.transition a b c).indicator (fun _ => 1)) ?_ B D hB hD
          (hp t ⟨ht.1, ht.2.trans hq.2⟩) (hp' t ⟨ht.1, ht.2.trans hq.2⟩))
        intro a b c z
        change ‖(R.transition a b c).indicator (fun _ => (1 : ℂ)) z‖ ≤ 1
        rw [Set.indicator_apply]
        split <;> simp
      _ = (q - r) * E := by rw [intervalIntegral.integral_const]; rfl
      _ ≤ (s - r) * E := mul_le_mul_of_nonneg_right (sub_le_sub_right hq.2 _) hE
      _ < ε / 2 := hN
  rw [intervalIntegral.integral_sub hIS hIK] at herror
  let x := ∫ t in r..q, (R.transitionSum S (f t)).re
  let y := ∫ t in r..q, (R.transitionSum K (f t)).re
  calc
    |x| = |x - y + y| := by rw [sub_add_cancel]
    _ ≤ |x - y| + |y| := abs_add_le _ _
    _ < ε := by linarith only [herror, hsmall]

/-- Once the retained shell coefficients agree, every selector on those
    shells gives identical signed work. -/
theorem periodicDyadicConvectionAnalysisSum_eq_of_band_coefficients
    (S : Finset ℕ) (f g : Fin 3 → Fin 3 → PeriodicMeanZeroL2)
    (hfg : ∀ k ∈ S, ∀ n ∈ periodicDyadicBandModes (k : ℤ), ∀ i j,
      periodicModeFunctional n (f i j) = periodicModeFunctional n (g i j))
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) :
    periodicDyadicConvectionAnalysisSum S f w = periodicDyadicConvectionAnalysisSum S g w := by
  have hCo (k : ℕ) (hk : k ∈ S) (i j : Fin 3) :
      periodicDyadicUnmaskedShellCoefficients k (f i j) = periodicDyadicUnmaskedShellCoefficients k (g i j) := by
    simp only [periodicDyadicUnmaskedShellCoefficients_eq_sum_analyzedModes]
    exact Finset.sum_congr rfl fun n hn => by
      rw [← periodicModeFunctional_apply, ← periodicModeFunctional_apply, hfg k hk n hn i j]
  unfold periodicDyadicConvectionAnalysisSum periodicDyadicConvectionAnalysisBox
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun c hc => ?_
  rw [hCo a ha 0 i, hCo b hb 1 j, hCo c hc 2 l]

/-- The two actual mixed convection terms, with the unlocalized, localized,
    and residual velocity signals in their respective slots. -/
noncomputable def periodicMixedConvectionSignals (f v : Fin 3 → PeriodicMeanZeroL2)
    (second : Bool) : Fin 3 → Fin 3 → PeriodicMeanZeroL2 :=
  if second then ![v, f - v, v] else ![f - v, f, v]

theorem continuousOn_periodicMixedConvectionSignals {X : Type*} [TopologicalSpace X] {I : Set X}
    (f v : X → Fin 3 → PeriodicMeanZeroL2) (hf : ∀ j, ContinuousOn (fun t => f t j) I)
    (hv : ∀ j, ContinuousOn (fun t => v t j) I) (second : Bool) (i j : Fin 3) :
    ContinuousOn (fun t => periodicMixedConvectionSignals (f t) (v t) second i j) I := by
  cases second <;> fin_cases i <;> first | exact hf j | exact hv j | exact (hf j).sub (hv j)

set_option maxHeartbeats 1000000 in
/-- A finite retained registry is exactly unchanged by padding the Fourier
    sections once they contain the active mask bands and the retained shells. -/
theorem periodicDyadicMixedConvectionAnalysisSum_eq_of_section_agreement (K : Finset ℤ)
    (S : Finset ℕ) (E E' : Finset WaveVector) (hEE' : E ⊆ E')
    (hE₀ : (0 : WaveVector) ∉ E) (hE'₀ : (0 : WaveVector) ∉ E')
    (hK : ∀ k ∈ K, periodicDyadicBandModes k ⊆ E) (hS : ∀ k ∈ S, periodicDyadicBandModes (k : ℤ) ⊆ E)
    (a : PeriodicFramePhase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (haK : ∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0)
    (c c' : WaveVector → ComplexVelocity) (hc : ∀ n ∈ E, c n = c' n) (second : Bool)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) :
    let f := periodicSolenoidalSectionSignal E hE₀ c
    let f' := periodicSolenoidalSectionSignal E' hE'₀ c'
    let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ c
    let v' := periodicLerayLocalizedSectionSignal E' hE'₀ a ha ha₁ c'
    periodicDyadicConvectionAnalysisSum S (periodicMixedConvectionSignals f v second) w =
      periodicDyadicConvectionAnalysisSum S (periodicMixedConvectionSignals f' v' second) w := by
  intro f f' v v'
  have hf (n : WaveVector) (hn : n ∈ E) (j : Fin 3) :
      periodicModeFunctional n (f j) = periodicModeFunctional n (f' j) := by
    change UnitAddTorus.mFourierCoeff (periodicModeSynthesis E (fun m => lerayMode m (c m) j)) n =
      UnitAddTorus.mFourierCoeff (periodicModeSynthesis E' (fun m => lerayMode m (c' m) j)) n
    rw [mFourierCoeff_periodicModeSynthesis, mFourierCoeff_periodicModeSynthesis, if_pos hn, if_pos (hEE' hn), hc n hn]
  have hvModes := periodicDyadicLerayLocalizedModes_eq_of_active_agreement K E E' hK
    (fun k hk => (hK k hk).trans hEE') hE₀ hE'₀ a ha ha₁ haK c c' (fun k hk n hn => hc n (hK k hk hn))
  have hv (n : WaveVector) (hn : n ∈ E) (j : Fin 3) :
      periodicModeFunctional n (v j) = periodicModeFunctional n (v' j) := by
    change UnitAddTorus.mFourierCoeff (periodicModeSynthesis E (fun m => periodicDyadicLerayLocalizedModes E a ha ha₁ c m j)) n =
      UnitAddTorus.mFourierCoeff (periodicModeSynthesis E' (fun m => periodicDyadicLerayLocalizedModes E' a ha ha₁ c' m j)) n
    rw [mFourierCoeff_periodicModeSynthesis, mFourierCoeff_periodicModeSynthesis, if_pos hn, if_pos (hEE' hn), hvModes]
  have hd (n : WaveVector) (hn : n ∈ E) (j : Fin 3) :
      periodicModeFunctional n (f j - v j : PeriodicMeanZeroL2) = periodicModeFunctional n (f' j - v' j : PeriodicMeanZeroL2) := by
    rw [Submodule.coe_sub, Submodule.coe_sub, map_sub, map_sub, hf n hn j, hv n hn j]
  apply periodicDyadicConvectionAnalysisSum_eq_of_band_coefficients S _ _ _ w
  intro k hk n hn i j
  have hmem := hS k hk hn
  cases second
  · simp only [periodicMixedConvectionSignals, Bool.false_eq_true, if_false]
    fin_cases i
    · exact hd n hmem j
    · exact hf n hmem j
    · exact hv n hmem j
  · simp only [periodicMixedConvectionSignals, if_true]
    fin_cases i
    · exact hv n hmem j
    · exact hd n hmem j
    · exact hv n hmem j

set_option maxHeartbeats 630000 in
/-- Retaining the shells below `N` limits both physical input slots to
    frequency `4 * 2^N`, even if the mask contains higher active bands. -/
theorem periodicDyadicMixedConvectionAnalysisSum_eq_of_low_frequency_agreement (K : Finset ℤ)
    (S : Finset ℕ) (N : ℕ) (hN : ∀ k ∈ S, k < N) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (hK : ∀ k ∈ K, periodicDyadicBandModes k ⊆ E) (hS : ∀ k ∈ S, periodicDyadicBandModes (k : ℤ) ⊆ E)
    (a : PeriodicFramePhase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (haK : ∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0)
    (c c' : WaveVector → ComplexVelocity)
    (hc : ∀ n ∈ E, frequencyMagnitude n ≤ 4 * periodicDyadicScale (N : ℤ) → c n = c' n) (second : Bool)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) :
    let f := periodicSolenoidalSectionSignal E hE₀ c
    let f' := periodicSolenoidalSectionSignal E hE₀ c'
    let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ c
    let v' := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ c'
    periodicDyadicConvectionAnalysisSum S (periodicMixedConvectionSignals f v second) w =
      periodicDyadicConvectionAnalysisSum S (periodicMixedConvectionSignals f' v' second) w := by
  intro f f' v v'
  have hbound {k : ℤ} (hk : k ≤ (N : ℤ)) {n : WaveVector} (hn : n ∈ periodicDyadicBandModes k) :
      frequencyMagnitude n ≤ 4 * periodicDyadicScale (N : ℤ) :=
    (mem_periodicDyadicBandModes.mp hn).2.le.trans (mul_le_mul_of_nonneg_left (periodicDyadicScale_mono hk) (by norm_num))
  apply periodicDyadicConvectionAnalysisSum_eq_of_band_coefficients S _ _ _ w
  intro l hl n hn i j
  have hmem := hS l hl hn
  have hf : periodicModeFunctional n (f j) = periodicModeFunctional n (f' j) := by
    change UnitAddTorus.mFourierCoeff (periodicModeSynthesis E (fun m => lerayMode m (c m) j)) n =
      UnitAddTorus.mFourierCoeff (periodicModeSynthesis E (fun m => lerayMode m (c' m) j)) n
    rw [mFourierCoeff_periodicModeSynthesis, mFourierCoeff_periodicModeSynthesis, if_pos hmem, if_pos hmem,
      hc n hmem (hbound (by exact_mod_cast (hN l hl).le) hn)]
  have hvMode : periodicDyadicLerayLocalizedModes E a ha ha₁ c n = periodicDyadicLerayLocalizedModes E a ha ha₁ c' n := by
    apply periodicDyadicLerayLocalizedModes_eq_at_of_band_agreement K E E hK hK hE₀ hE₀ a ha ha₁ haK c c' n
    intro k hk hkn m hm
    have hle : k ≤ (N : ℤ) := by
      by_contra! hgt
      have hgap : (l : ℤ) + 2 ≤ k := by have hlt := hN l hl; omega
      exact Finset.disjoint_left.mp (periodicDyadicBandModes_disjoint_of_gap hgap) hn hkn
    exact hc m (hK k hk hm) (hbound hle hm)
  have hv : periodicModeFunctional n (v j) = periodicModeFunctional n (v' j) := by
    change UnitAddTorus.mFourierCoeff (periodicModeSynthesis E (fun m => periodicDyadicLerayLocalizedModes E a ha ha₁ c m j)) n =
      UnitAddTorus.mFourierCoeff (periodicModeSynthesis E (fun m => periodicDyadicLerayLocalizedModes E a ha ha₁ c' m j)) n
    rw [mFourierCoeff_periodicModeSynthesis, mFourierCoeff_periodicModeSynthesis, if_pos hmem, if_pos hmem, hvMode]
  have hd : periodicModeFunctional n (f j - v j : PeriodicMeanZeroL2) = periodicModeFunctional n (f' j - v' j : PeriodicMeanZeroL2) := by
    rw [Submodule.coe_sub, Submodule.coe_sub, map_sub, map_sub, hf, hv]
  cases second
  · simp only [periodicMixedConvectionSignals, Bool.false_eq_true, if_false]
    fin_cases i
    · exact hd
    · exact hf
    · exact hv
  · simp only [periodicMixedConvectionSignals, if_true]
    fin_cases i
    · exact hv
    · exact hd
    · exact hv

/-- An above-tolerance running registry pairing has a least time at the
    frontier. The test starts at zero at the regular reset. -/
theorem exists_first_periodicDyadicConvectionAnalysisSum_crossing {r s b : ℝ} (hrs : r ≤ s) (hb : 0 < b)
    (S : Finset ℕ) (f : ℝ → Fin 3 → Fin 3 → PeriodicMeanZeroL2)
    (hf : ∀ i j, ContinuousOn (fun t => f t i j) (Icc r s))
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ a b c, Measurable (w a b c))
    (hw₁ : ∀ a b c z, ‖w a b c z‖ ≤ 1) :
    let running (q : ℝ) := ∫ t in r..q, (periodicDyadicConvectionAnalysisSum S (f t) w).re
    b ≤ |running s| → ∃ q ∈ Ioc r s, |running q| = b ∧ ∀ t ∈ Ico r q, |running t| < b := by
  intro running hs
  apply exists_first_crossing hrs (continuousOn_integral_periodicDyadicConvectionAnalysisSum hrs S f hf w hw hw₁).abs _ hs
  simpa only [running, intervalIntegral.integral_same, abs_zero] using hb

private theorem continuousOn_periodicModeSynthesis {X : Type*} [TopologicalSpace X] {I : Set X}
    (E : Finset WaveVector) (c : X → WaveVector → ℂ) (hc : ∀ n, ContinuousOn (fun t => c t n) I) :
    ContinuousOn (fun t => periodicModeSynthesis E (c t)) I := by
  exact continuousOn_finset_sum E fun n _ => (hc n).smul continuousOn_const

/-- Finite physical velocity sections are continuous in the mean-zero signal
    space whenever their Fourier modes are continuous. -/
theorem continuousOn_periodicSolenoidalSectionSignal {X : Type*} [TopologicalSpace X] {I : Set X}
    (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (c : X → WaveVector → ComplexVelocity)
    (hc : ∀ n, ContinuousOn (fun t => c t n) I) (j : Fin 3) :
    ContinuousOn (fun t => periodicSolenoidalSectionSignal E hE₀ (c t) j) I := by
  have hF := continuousOn_periodicModeSynthesis E (fun t n => lerayMode n (c t n) j) fun n => by
    have hl : ContinuousOn (fun t => lerayMode n (c t n)) I := (smooth_lerayMode n).continuous.comp_continuousOn (hc n)
    exact (continuous_apply j).comp_continuousOn hl
  exact continuousOn_iff_continuous_restrict.mpr
    ((continuousOn_iff_continuous_restrict.mp hF).subtype_mk fun t =>
      (periodicSolenoidalSectionSignal E hE₀ (c t) j).2)

/-- The same continuity holds for the actual Leray-localized section. -/
theorem continuousOn_periodicLerayLocalizedSectionSignal {X : Type*} [TopologicalSpace X] {I : Set X}
    (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (a : PeriodicFramePhase → ℝ)
    (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1) (c : X → WaveVector → ComplexVelocity)
    (hc : ∀ n, ContinuousOn (fun t => c t n) I) (j : Fin 3) :
    ContinuousOn (fun t => periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ (c t) j) I := by
  have hF := continuousOn_periodicModeSynthesis E
    (fun t n => periodicDyadicLerayLocalizedModes E a ha ha₁ (c t) n j) fun n =>
      (continuous_apply j).comp_continuousOn (continuousOn_periodicLerayLocalizedModes E a ha ha₁ c hc n)
  exact continuousOn_iff_continuous_restrict.mpr
    ((continuousOn_iff_continuous_restrict.mp hF).subtype_mk fun t =>
      (periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ (c t) j).2)

/-- The earliest hit in a finite registry whose tests all start below
    their own frontiers. -/
theorem exists_first_registry_crossing_of_below_reset {ι : Type*} {r s : ℝ} (J : Finset ι)
    (run : ι → ℝ → ℝ) (τ : ι → ℝ)
    (hcont : ∀ i ∈ J, ContinuousOn (run i) (Icc r s)) (hreset : ∀ i ∈ J, |run i r| < τ i)
    (hbad : ∃ i ∈ J, ∃ t ∈ Icc r s, τ i ≤ |run i t|) :
    ∃ i ∈ J, ∃ q ∈ Ioc r s, |run i q| = τ i ∧ ∀ j ∈ J, ∀ t ∈ Ico r q, |run j t| < τ j := by
  classical
  let A := J.filter fun i => ∃ t ∈ Icc r s, τ i ≤ |run i t|
  have hA : A.Nonempty := by
    obtain ⟨i, hi, h⟩ := hbad
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, h⟩⟩
  have hexists (i : A) : ∃ q ∈ Ioc r s, |run i q| = τ i ∧ ∀ t ∈ Ico r q, |run i t| < τ i := by
    obtain ⟨hi, q, hq, hfail⟩ := Finset.mem_filter.mp i.2
    have hf := (hcont i hi).abs.mono (Icc_subset_Icc_right hq.2)
    obtain ⟨t, ht, heq, hearly⟩ := exists_first_crossing hq.1 hf (hreset i hi) hfail
    exact ⟨t, ⟨ht.1, ht.2.trans hq.2⟩, heq, hearly⟩
  choose hit hhit hvalue hearly using hexists
  have hne : (Finset.univ : Finset A).Nonempty := by
    obtain ⟨x, hx⟩ := hA
    exact ⟨⟨x, hx⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hmin⟩ := Finset.exists_min_image Finset.univ hit hne
  refine ⟨i, (Finset.mem_filter.mp i.2).1, hit i, hhit i, hvalue i, ?_⟩
  intro j hj t ht
  by_contra! hfail
  have hj' : j ∈ A := Finset.mem_filter.mpr ⟨hj, t, ⟨ht.1, ht.2.le.trans (hhit i).2⟩, hfail⟩
  let y : A := ⟨j, hj'⟩
  exact hfail.not_gt (hearly y t ⟨ht.1, ht.2.trans_le (hmin y (Finset.mem_univ y))⟩)

/-- A failed running tolerance in a finite registry produces the earliest
    hit across the whole registry, even if the test later returns below its
    frontier. -/
theorem exists_first_registry_crossing {ι : Type*} {r s : ℝ} (J : Finset ι)
    (run : ι → ℝ → ℝ) (τ : ι → ℝ) (hτ : ∀ i ∈ J, 0 < τ i)
    (hcont : ∀ i ∈ J, ContinuousOn (run i) (Icc r s)) (hreset : ∀ i ∈ J, run i r = 0)
    (hbad : ∃ i ∈ J, ∃ t ∈ Icc r s, τ i ≤ |run i t|) :
    ∃ i ∈ J, ∃ q ∈ Ioc r s, |run i q| = τ i ∧ ∀ j ∈ J, ∀ t ∈ Ico r q, |run j t| < τ j :=
  exists_first_registry_crossing_of_below_reset J run τ hcont
    (fun i hi => by simpa only [hreset i hi, abs_zero] using hτ i hi) hbad

/-- A strict terminal excess forces the earliest registry hit to lie
    strictly inside the block. -/
theorem exists_first_registry_crossing_of_strict_terminal {ι : Type*} {r s : ℝ} (hrs : r ≤ s)
    (J : Finset ι) (run : ι → ℝ → ℝ) (τ : ι → ℝ) (hτ : ∀ i ∈ J, 0 < τ i)
    (hcont : ∀ i ∈ J, ContinuousOn (run i) (Icc r s)) (hreset : ∀ i ∈ J, run i r = 0)
    (hbad : ∃ i ∈ J, τ i < |run i s|) :
    ∃ i ∈ J, ∃ q ∈ Ioo r s, |run i q| = τ i ∧ ∀ j ∈ J, ∀ t ∈ Ico r q, |run j t| < τ j := by
  obtain ⟨i, hi, hbad⟩ := hbad
  have hzero : |run i r| < τ i := by rw [hreset i hi, abs_zero]; exact hτ i hi
  obtain ⟨a, ha, hhit, _⟩ := exists_first_crossing hrs (hcont i hi).abs hzero hbad.le
  have has : a < s := ha.2.lt_of_ne (fun he => hbad.ne' (he ▸ hhit))
  obtain ⟨j, hj, q, hq, hqeq, hfirst⟩ := exists_first_registry_crossing J run τ hτ
    (fun k hk => (hcont k hk).mono (Icc_subset_Icc_right ha.2)) hreset
    ⟨i, hi, a, ⟨ha.1.le, le_rfl⟩, hhit.ge⟩
  exact ⟨j, hj, q, ⟨hq.1, hq.2.trans_lt has⟩, hqeq, hfirst⟩

set_option maxHeartbeats 1050000 in
/-- A least running crossing exists for the registry of the two actual mixed
    convection terms on a regular block. Each label selects its mixed term
    and measurable packet cell. -/
theorem SolvesOn.exists_first_periodicMixedRegistry_crossing {ι : Type*} {T ν r s : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : PeriodicFramePhase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (S : Finset ℕ) (J : Finset ι) (second : ι → Bool) (U : ι → ℕ → ℕ → ℕ → Set PacketTriple)
    (hU : ∀ i ∈ J, ∀ k l m, MeasurableSet (U i k l m)) (τ : ι → ℝ) (hτ : ∀ i ∈ J, 0 < τ i) :
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    let f (t : ℝ) := periodicSolenoidalSectionSignal E hE₀ (c t)
    let v (t : ℝ) := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ (c t)
    let g (i : ι) (t : ℝ) := periodicMixedConvectionSignals (f t) (v t) (second i)
    let run (i : ι) (q : ℝ) := ∫ t in r..q, (periodicDyadicConvectionAnalysisSum S (g i t)
      (fun k l m => (U i k l m).indicator (fun _ => 1))).re
    (∃ i ∈ J, ∃ t ∈ Icc r s, τ i ≤ |run i t|) →
    ∃ i ∈ J, ∃ q ∈ Ioc r s, |run i q| = τ i ∧ ∀ j ∈ J, ∀ t ∈ Ico r q, |run j t| < τ j := by
  classical
  intro c f v g run hbad
  let I := Icc r s
  have hc (n : WaveVector) : ContinuousOn (fun t => c t n) I :=
    (hu.continuousOn_velocityFourierCoeff hs n).mono (Icc_subset_Icc_left hr)
  have hf (j : Fin 3) : ContinuousOn (fun t => f t j) I := continuousOn_periodicSolenoidalSectionSignal E hE₀ c hc j
  have hv (j : Fin 3) : ContinuousOn (fun t => v t j) I :=
    continuousOn_periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ c hc j
  have hg (i : ι) (b j : Fin 3) : ContinuousOn (fun t => g i t b j) I := by
    exact continuousOn_periodicMixedConvectionSignals f v hf hv (second i) b j
  apply exists_first_registry_crossing J run τ hτ _ (fun i _ => intervalIntegral.integral_same) hbad
  intro i hi
  exact continuousOn_integral_periodicDyadicConvectionAnalysisSum hrs S (g i) (hg i) _
    (fun k l m => measurable_const.indicator (hU i hi k l m)) (fun k l m z => by
      rw [Set.indicator_apply]
      split
      · exact norm_one.le
      · rw [norm_zero]; exact zero_le_one)

end NavierStokes
