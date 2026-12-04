import PeriodicHighInputTransition
import PeriodicScaleReducedRegistry

/-!
# High input payments across a disjoint registry

The signs of the running cell pairings are fixed at the detecting time.
Disjointness lets their sum use one bounded selector, so the payment
estimate does not grow with the number of cells.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

local notation "Phase" => PeriodicFramePhase
local notation "PacketPoint" => PacketTorus × WaveVector
local notation "PacketTriple" => PacketPoint × PacketPoint × PacketPoint
local notation "Modulations" => WaveVector × WaveVector × WaveVector

/-- The signed selector and the actual section on which a retained
    transition charged the queue. -/
structure PeriodicRetainedTransitionTest (K : Finset ℤ) (N : ℕ) (E : Finset WaveVector) (L : ℝ) where
  shells : Finset ℕ
  shellsBelow : ∀ k ∈ shells, k < N
  shellsCovered : ∀ k ∈ shells, periodicDyadicBandModes (k : ℤ) ⊆ E
  sectionCovered : ∀ k ∈ K, periodicDyadicBandModes k ⊆ E
  zeroNotMem : (0 : WaveVector) ∉ E
  mask : Phase → ℝ
  maskMeasurable : Measurable mask
  maskBound : ∀ z, |mask z| ≤ 1
  maskNonneg : ∀ z, 0 ≤ mask z
  maskSupported : ∀ k ∉ K, ∀ z : PacketPoint, mask (k, z) = 0
  core : Set Phase
  exterior : Set Phase
  coreMeasurable : MeasurableSet core
  exteriorMeasurable : MeasurableSet exterior
  second : Bool
  selector : ℕ → ℕ → ℕ → PacketTriple → ℂ
  selectorMeasurable : ∀ a b c, Measurable (selector a b c)
  selectorBound : ∀ a b c z, ‖selector a b c z‖ ≤ 1
  selectorSupported : ∀ a b c z, selector a b c z ≠ 0 →
    z ∈ (PeriodicConvectionCollarRegions.ofCoreExterior L second core exterior
      coreMeasurable exteriorMeasurable).transition a b c

/-- The mask retains every phase point in the buffer of its certified core. -/
def PeriodicRetainedTransitionTest.CoreDeficitAt
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) (δ : ℝ) : Prop :=
  ∀ z ∈ test.core, ∀ w : Phase, z.1 ≤ w.1 + 1 → w.1 ≤ z.1 + 1 →
    periodicDyadicPhaseDistance z w < L → w.1 ∈ K ∧ 1 - test.mask w ≤ δ

/-- The signed integral retained at the actual crossing of total work. -/
noncomputable def PeriodicRetainedTransitionTest.runningWork
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) (u : Velocity) (r q : ℝ) : ℝ :=
  ∫ t in r..q,
    let c := velocityFourierCoeff (fun x => u (x, t))
    let f := periodicSolenoidalSectionSignal E test.zeroNotMem c
    let v := periodicLerayLocalizedSectionSignal E test.zeroNotMem test.mask test.maskMeasurable test.maskBound c
    (periodicDyadicConvectionAnalysisSum test.shells (periodicMixedConvectionSignals f v test.second) test.selector).re

set_option maxHeartbeats 2000000 in
private theorem exists_restrictedAnalysisSum_integral_eq_sum_abs {ι : Type*} {r q : ℝ} (hrq : r ≤ q)
    (J : Finset ι) (S : Finset ℕ) (keep : ℕ → ℕ → ℕ → Prop) [∀ a b c, Decidable (keep a b c)]
    (f : ℝ → Fin 3 → Fin 3 → PeriodicMeanZeroL2) (hf : ∀ i j, ContinuousOn (fun t => f t i j) (Icc r q))
    (U : ι → ℕ → ℕ → ℕ → Set PacketTriple) (hU : ∀ i ∈ J, ∀ a b c, MeasurableSet (U i a b c))
    (hd : ∀ a b c, (↑J : Set ι).PairwiseDisjoint (fun i => U i a b c)) :
    let cell (i : ι) (t : ℝ) := (periodicDyadicConvectionAnalysisSum S (f t)
      (fun a b c z => if keep a b c then (U i a b c).indicator (fun _ => (1 : ℂ)) z else 0)).re
    ∃ w : ℕ → ℕ → ℕ → PacketTriple → ℂ,
      (∀ a b c, Measurable (w a b c)) ∧ (∀ a b c z, ‖w a b c z‖ ≤ 1) ∧
      (∀ a b c z, w a b c z ≠ 0 → ∃ i ∈ J, z ∈ U i a b c) ∧
      (∫ t in r..q, (periodicDyadicConvectionAnalysisSum S (f t)
        (fun a b c z => if keep a b c then w a b c z else 0)).re) = ∑ i ∈ J, |∫ t in r..q, cell i t| := by
  classical
  intro cell
  let signed (i : ι) := ∫ t in r..q, cell i t
  let η (i : ι) : ℝ := if 0 ≤ signed i then 1 else -1
  let w (i : ι) (a b c : ℕ) := (U i a b c).indicator (fun _ => (1 : ℂ))
  let wη (i : ι) (a b c : ℕ) (z : PacketTriple) := (η i : ℂ) * w i a b c z
  let W (a b c : ℕ) (z : PacketTriple) := ∑ i ∈ J, wη i a b c z
  have hnorm (i : ι) : ‖(η i : ℂ)‖ = 1 := by rw [Complex.norm_real]; dsimp only [η]; split <;> norm_num
  have hw (i : ι) (hi : i ∈ J) (a b c : ℕ) : Measurable (w i a b c) := measurable_const.indicator (hU i hi a b c)
  have hb (i : ι) (a b c : ℕ) (z : PacketTriple) : ‖w i a b c z‖ ≤ 1 := by
    dsimp only [w]
    rw [Set.indicator_apply]
    split <;> simp
  have hwη (i : ι) (hi : i ∈ J) (a b c : ℕ) : Measurable (wη i a b c) := measurable_const.mul (hw i hi a b c)
  have hbη (i : ι) (a b c : ℕ) (z : PacketTriple) : ‖wη i a b c z‖ ≤ 1 := by
    dsimp only [wη]
    rw [norm_mul, hnorm, one_mul]
    exact hb i a b c z
  have hW (a b c : ℕ) : Measurable (W a b c) := Finset.measurable_sum _ (fun i hi => hwη i hi a b c)
  have hW₁ (a b c : ℕ) (z : PacketTriple) : ‖W a b c z‖ ≤ 1 := by
    by_cases hz : ∃ i ∈ J, z ∈ U i a b c
    · obtain ⟨i, hi, hzi⟩ := hz
      have hzero (j : ι) (hj : j ∈ J) (hji : j ≠ i) : wη j a b c z = 0 := by
        have hnot : z ∉ U j a b c := fun hzj => Set.disjoint_left.mp (hd a b c hj hi hji) hzj hzi
        simp only [wη, w, Set.indicator_of_notMem hnot, mul_zero]
      rw [show W a b c z = wη i a b c z from Finset.sum_eq_single_of_mem i hi hzero]
      exact hbη i a b c z
    · have hzero (i : ι) (hi : i ∈ J) : wη i a b c z = 0 := by
        have hnot : z ∉ U i a b c := fun hzi => hz ⟨i, hi, hzi⟩
        simp only [wη, w, Set.indicator_of_notMem hnot, mul_zero]
      simp only [W, Finset.sum_eq_zero hzero, norm_zero, zero_le_one]
  refine ⟨W, hW, hW₁, ?_, ?_⟩
  · intro a b c z hz
    by_contra! h
    exact hz (Finset.sum_eq_zero fun i hi => by
      simp only [wη, w, Set.indicator_of_notMem (h i hi), mul_zero])
  let restrict (F : ℕ → ℕ → ℕ → PacketTriple → ℂ) (a b c : ℕ) (z : PacketTriple) :=
    if keep a b c then F a b c z else 0
  have hrMeas (F : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hF : ∀ a b c, Measurable (F a b c)) (a b c : ℕ) :
      Measurable (restrict F a b c) := by
    dsimp only [restrict]
    split_ifs
    · exact hF a b c
    · exact measurable_const
  have hrBound (F : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hF : ∀ a b c z, ‖F a b c z‖ ≤ 1) (a b c : ℕ) (z : PacketTriple) :
      ‖restrict F a b c z‖ ≤ 1 := by
    dsimp only [restrict]
    split_ifs
    · exact hF a b c z
    · simp
  have hrSum : restrict W = fun a b c z => ∑ i ∈ J, restrict (wη i) a b c z := by
    funext a b c z
    dsimp only [restrict, W]
    split_ifs <;> simp
  have hrScale (i : ι) : restrict (wη i) = fun a b c z => (η i : ℂ) * restrict (w i) a b c z := by
    funext a b c z
    dsimp only [restrict, wη]
    split_ifs <;> simp
  have hwork (t : ℝ) : (periodicDyadicConvectionAnalysisSum S (f t) (restrict W)).re = ∑ i ∈ J, η i * cell i t := by
    rw [hrSum, periodicDyadicConvectionAnalysisSum_sum_selectors J S _ _
      (fun i hi => hrMeas _ (hwη i hi)) (fun i _ => hrBound _ (hbη i)), Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hrScale, periodicDyadicConvectionAnalysisSum_const_mul, Complex.re_ofReal_mul]
  have hI (i : ι) (hi : i ∈ J) : IntervalIntegrable (fun t => η i * cell i t) volume r q := by
    have hcont : ContinuousOn (fun t => cell i t) (Icc r q) := by
      exact Complex.continuous_re.comp_continuousOn
        (continuousOn_periodicDyadicConvectionAnalysisSum S f hf (restrict (w i)) (hrMeas _ (hw i hi)) (hrBound _ (hb i)))
    exact (hcont.intervalIntegrable_of_Icc hrq).const_mul _
  change (∫ t in r..q, (periodicDyadicConvectionAnalysisSum S (f t) (restrict W)).re) = _
  simp_rw [hwork]
  rw [intervalIntegral.integral_finset_sum hI]
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_const_mul]
  change η i * signed i = |signed i|
  dsimp only [η]
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]

/-- The absolute high input work of disjoint cells is the high input
    work of a single selector of modulus at most one. -/
theorem exists_highInputAnalysisBox_integral_eq_sum_abs {ι : Type*} {r q : ℝ} (hrq : r ≤ q)
    (J : Finset ι) (S O : Finset ℕ) (hOS : O ⊆ S) (cut : ℕ)
    (f : ℝ → Fin 3 → Fin 3 → PeriodicMeanZeroL2) (hf : ∀ i j, ContinuousOn (fun t => f t i j) (Icc r q))
    (U : ι → ℕ → ℕ → ℕ → Set PacketTriple) (hU : ∀ i ∈ J, ∀ a b c, MeasurableSet (U i a b c))
    (hd : ∀ a b c, (↑J : Set ι).PairwiseDisjoint (fun i => U i a b c)) :
    let cell (i : ι) (t : ℝ) := (periodicHighInputAnalysisBox S O cut (f t)
      (fun a b c => (U i a b c).indicator (fun _ => (1 : ℂ)))).re
    ∃ w : ℕ → ℕ → ℕ → PacketTriple → ℂ,
      (∀ a b c, Measurable (w a b c)) ∧ (∀ a b c z, ‖w a b c z‖ ≤ 1) ∧
      (∫ t in r..q, (periodicHighInputAnalysisBox S O cut (f t) w).re) = ∑ i ∈ J, |∫ t in r..q, cell i t| := by
  intro cell
  obtain ⟨w, hw, hw₁, _, hwork⟩ := exists_restrictedAnalysisSum_integral_eq_sum_abs hrq J S
    (fun a b c => c ∈ O ∧ cut + 2 < max a b) f hf U hU hd
  refine ⟨w, hw, hw₁, ?_⟩
  dsimp only [cell]
  simp_rw [periodicHighInputAnalysisBox_eq_analysisSum hOS]
  exact hwork

/-- A common physical payment controls the total absolute high input
    work in all selected modulation cells of one mixed term. -/
theorem SolvesOn.exists_highInputTransitionRegistry_payment {T ν : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) :
    ∃ C > (0 : ℝ), ∀ {r q scale B A d : ℝ}, 0 ≤ r → r ≤ q → q < T → 0 < scale → 0 < B → 0 < A →
      ∀ (K : Finset ℤ) (S O : Finset ℕ) (cut : ℕ), O ⊆ S → scale * Real.sqrt scale ≤ (2 : ℝ) ^ cut →
      (∀ c ∈ O, c ≤ cut ∧ (2 : ℝ) ^ c ≤ B * scale) →
      ∀ (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
        (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
      (∀ z, 0 ≤ a z) → (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
      ∀ (L : ℝ) (core exterior : Set Phase) (hcore : MeasurableSet core) (hexterior : MeasurableSet exterior)
        (second : Bool) (J : Finset Modulations) (base : Space),
      let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
      let f (t : ℝ) := periodicSolenoidalSectionSignal E hE₀ (c t)
      let v (t : ℝ) := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ (c t)
      let Q := periodicDyadicAmbientAntiWick a ha ha₁
      (∀ t ∈ Icc r q, scale * (∑ j : Fin 3, (⟪Q (f t j), (f t j : PeriodicSignalL2)⟫_ℂ).re) ≤ A ^ 2) →
      d ≤ scale * ∑ i ∈ J, |periodicHighInputTransitionCellRun r L S O cut f v core exterior hcore hexterior (second, i) q| →
      ν * d / (C * (B ^ 2 * Real.sqrt B) * A) ≤ (dissipationMeasure T ν base u (Ioc r q)).toReal := by
  obtain ⟨C, hC, hpay⟩ := hu.exists_highInputConvection_payment hν
  refine ⟨C, hC, ?_⟩
  intro r q scale B A d hr hrq hq hscale hB hA K S O cut hOS hcut hO E hE₀ a ha ha₁ ha₀ haK L core exterior
    hcore hexterior second J base c f v Q hcap hcharge
  let U (i : Modulations) := periodicTransitionCell L core exterior hcore hexterior (second, i)
  let g (t : ℝ) := periodicMixedConvectionSignals (f t) (v t) second
  have hc (n : WaveVector) : ContinuousOn (fun t => c t n) (Icc r q) :=
    (hu.continuousOn_velocityFourierCoeff hq n).mono (Icc_subset_Icc_left hr)
  have hf := continuousOn_periodicSolenoidalSectionSignal E hE₀ c hc
  have hv := continuousOn_periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ c hc
  have hg := continuousOn_periodicMixedConvectionSignals f v hf hv second
  have hU (i : Modulations) (_ : i ∈ J) (a b c : ℕ) : MeasurableSet (U i a b c) :=
    measurableSet_periodicTransitionCell L core exterior hcore hexterior (second, i) a b c
  have hd (a b c : ℕ) : (↑J : Set Modulations).PairwiseDisjoint (fun i => U i a b c) := by
    intro i _ j _ hij
    exact Set.disjoint_left.mpr (fun _ hi hj => hij (hi.2.symm.trans hj.2))
  obtain ⟨w, hw, hw₁, hsum⟩ := exists_highInputAnalysisBox_integral_eq_sum_abs hrq J S O hOS cut g hg U hU hd
  exact hpay hr hrq hq hscale hB hA K S O cut hOS hcut hO E hE₀ a ha ha₁ ha₀ haK second base w hw hw₁ hcap
    (by rw [hsum, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]; exact hcharge)

set_option maxHeartbeats 2800000 in
/-- At a fixed total charge for both signed mixed registries, either the
    high inputs pay or a single bounded selector retains a quarter of the
    total on the low shell list. The conclusion is independent of the
    number of signed cells. -/
theorem SolvesOn.exists_transitionRegistry_payment_or_lowWork {T ν : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) :
    ∃ C > (0 : ℝ), ∀ {scale B : ℝ}, 1 ≤ scale → 0 < B →
      ∃ cut : ℕ, B * scale ≤ 4 * periodicDyadicScale ((cut + 3 : ℕ) : ℤ) ∧
      4 * periodicDyadicScale ((cut + 3 : ℕ) : ℤ) ≤ 64 * max 1 B * (scale * Real.sqrt scale) ∧
      ∀ {r q A d : ℝ}, 0 ≤ r → r ≤ q → q < T → 0 < A →
      ∀ (K : Finset ℤ) (S : Finset ℕ), (∀ k ∈ K, 4 * periodicDyadicScale k ≤ B * scale) →
      ∀ (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
        (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
      (∀ z, 0 ≤ a z) → (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
      ∀ (L : ℝ) (core exterior : Set Phase) (hcore : MeasurableSet core) (hexterior : MeasurableSet exterior)
        (J : Finset Modulations) (base : Space),
      let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
      let f (t : ℝ) := periodicSolenoidalSectionSignal E hE₀ (c t)
      let v (t : ℝ) := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ (c t)
      let Q := periodicDyadicAmbientAntiWick a ha ha₁
      let run := periodicTransitionCellRun r L S f v core exterior hcore hexterior
      (∀ t ∈ Icc r q, scale * (∑ j : Fin 3, (⟪Q (f t j), (f t j : PeriodicSignalL2)⟫_ℂ).re) ≤ A ^ 2) →
      d ≤ scale * ∑ second : Bool, ∑ i ∈ J, |run (second, i) q| →
      ν * (d / 4) / (C * (B ^ 2 * Real.sqrt B) * A) ≤ (dissipationMeasure T ν base u (Ioc r q)).toReal ∨
      ∃ second : Bool, ∃ w : ℕ → ℕ → ℕ → PacketTriple → ℂ,
        (∀ a b c, Measurable (w a b c)) ∧ (∀ a b c z, ‖w a b c z‖ ≤ 1) ∧
        (∀ a b c z, w a b c z ≠ 0 →
          z ∈ (PeriodicConvectionCollarRegions.ofCoreExterior L second core exterior hcore hexterior).transition a b c) ∧
        d / 4 ≤ scale * ∫ t in r..q, (periodicDyadicConvectionAnalysisSum (S.filter (· ≤ cut + 2))
          (periodicMixedConvectionSignals (f t) (v t) second) w).re := by
  obtain ⟨C, hC, hpay⟩ := hu.exists_highInputTransitionRegistry_payment hν
  refine ⟨C, hC, ?_⟩
  intro scale B hscale hB
  have hscale₀ : 0 < scale := zero_lt_one.trans_le hscale
  obtain ⟨cut, hcut, hupper, houtput⟩ := exists_transitionInputCutoff_uniform (B := B) hscale
  have hBcut : B * scale < (2 : ℝ) ^ (cut + 1) := by
    by_contra! h
    exact (Nat.not_succ_le_self cut) (houtput (cut + 1) h)
  have hretainCut : B * scale ≤ 4 * periodicDyadicScale ((cut + 3 : ℕ) : ℤ) := by
    have hpow : (2 : ℝ) ^ (cut + 1) ≤ 2 ^ (cut + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [periodicDyadicScale, zpow_natCast]
    exact (hBcut.le.trans hpow).trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hfreq : 4 * periodicDyadicScale ((cut + 3 : ℕ) : ℤ) ≤ 64 * max 1 B * (scale * Real.sqrt scale) := by
    rw [periodicDyadicScale, zpow_natCast, pow_add]
    nlinarith only [hupper]
  refine ⟨cut, hretainCut, hfreq, ?_⟩
  intro r q A d hr hrq hq hA K S hKB E hE₀ a ha ha₁ ha₀ haK L core exterior
    hcore hexterior J base c f v Q run hcap hcharge
  let O := S.filter (fun k => (2 : ℝ) ^ k ≤ B * scale)
  have hOS : O ⊆ S := Finset.filter_subset _ _
  have hO (k : ℕ) (hk : k ∈ O) : k ≤ cut ∧ (2 : ℝ) ^ k ≤ B * scale :=
    ⟨houtput k (Finset.mem_filter.mp hk).2, (Finset.mem_filter.mp hk).2⟩
  obtain ⟨second, hhalf⟩ : ∃ b : Bool, d / 2 ≤ scale * ∑ i ∈ J, |run (b, i) q| := by
    by_contra! h
    rw [Fintype.sum_bool, mul_add] at hcharge
    linarith only [hcharge, h false, h true]
  let high (i : Modulations) := periodicHighInputTransitionCellRun r L S O cut f v core exterior
    hcore hexterior (second, i) q
  by_cases hhigh : d / 4 ≤ scale * ∑ i ∈ J, |high i|
  · exact Or.inl (hpay hr hrq hq hscale₀ hB hA K S O cut hOS hcut hO E hE₀ a ha ha₁ ha₀ haK L core exterior
      hcore hexterior second J base hcap hhigh)
  · apply Or.inr
    have hc (n : WaveVector) : ContinuousOn (fun t => c t n) (Icc r q) :=
      (hu.continuousOn_velocityFourierCoeff hq n).mono (Icc_subset_Icc_left hr)
    have hf := continuousOn_periodicSolenoidalSectionSignal E hE₀ c hc
    have hv := continuousOn_periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ c hc
    let g (t : ℝ) := periodicMixedConvectionSignals (f t) (v t) second
    have hg := continuousOn_periodicMixedConvectionSignals f v hf hv second
    let U (i : Modulations) := periodicTransitionCell L core exterior hcore hexterior (second, i)
    let w (i : Modulations) (a b c : ℕ) := (U i a b c).indicator (fun _ => (1 : ℂ))
    let Ulow := S.filter (· ≤ cut + 2)
    let low (i : Modulations) := ∫ t in r..q,
      (periodicDyadicConvectionAnalysisSum Ulow (g t) (fun a b c z => if c ∈ O then w i a b c z else 0)).re
    have hw₁ (i : Modulations) (a b c : ℕ) (z : PacketTriple) : ‖w i a b c z‖ ≤ 1 := by
      classical
      dsimp only [w]
      rw [Set.indicator_apply]
      split <;> simp
    have hsplit (i : Modulations) : run (second, i) q = high i + low i := by
      have hfull : run (second, i) q = ∫ t in r..q, (periodicDyadicConvectionAnalysisBox S S O (g t) (w i)).re := by
        apply intervalIntegral.integral_congr
        intro t _
        exact congrArg Complex.re (mixedAnalysisSum_eq_of_mask_scale K S (B * scale) hKB E hE₀ a ha ha₁ haK
          (c t) second (w i) (hw₁ i))
      have hlow : (∫ t in r..q, (periodicDyadicConvectionAnalysisBox S S O (g t)
          (fun a b c z => if max a b ≤ cut + 2 then w i a b c z else 0)).re) = low i := by
        apply intervalIntegral.integral_congr
        intro t _
        exact congrArg Complex.re (lowInputAnalysisBox_eq_analysisSum hOS cut (fun k hk => (hO k hk).1) (g t) (w i))
      exact hfull.trans ((periodicTransitionCell_outputWork_eq_high_add_low hrq S O hOS cut f v hf hv core exterior
        hcore hexterior (second, i)).trans (congrArg (high i + ·) hlow))
    have htotal : (∑ i ∈ J, |run (second, i) q|) ≤ (∑ i ∈ J, |high i|) + ∑ i ∈ J, |low i| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => by rw [hsplit i]; exact abs_add_le _ _
    have hlow : d / 4 ≤ scale * ∑ i ∈ J, |low i| := by
      have h := hhalf.trans (mul_le_mul_of_nonneg_left htotal hscale₀.le)
      rw [mul_add] at h
      linarith only [h, lt_of_not_ge hhigh]
    have hU (i : Modulations) (_ : i ∈ J) (a b c : ℕ) : MeasurableSet (U i a b c) :=
      measurableSet_periodicTransitionCell L core exterior hcore hexterior (second, i) a b c
    have hd (a b c : ℕ) : (↑J : Set Modulations).PairwiseDisjoint (fun i => U i a b c) := by
      intro i _ j _ hij
      exact Set.disjoint_left.mpr (fun _ hi hj => hij (hi.2.symm.trans hj.2))
    obtain ⟨w₀, hw₀, hw₀₁, hw₀support, hwork⟩ := exists_restrictedAnalysisSum_integral_eq_sum_abs hrq J Ulow
      (fun _ _ c => c ∈ O) g hg U hU hd
    let wLow (a b c : ℕ) (z : PacketTriple) := if c ∈ O then w₀ a b c z else 0
    have hwLow (a b c : ℕ) : Measurable (wLow a b c) := by
      dsimp only [wLow]
      split_ifs
      · exact hw₀ a b c
      · exact measurable_const
    have hwLow₁ (a b c : ℕ) (z : PacketTriple) : ‖wLow a b c z‖ ≤ 1 := by
      dsimp only [wLow]
      split_ifs
      · exact hw₀₁ a b c z
      · simp
    refine ⟨second, wLow, hwLow, hwLow₁, ?_, ?_⟩
    · intro a b c z hz
      have hO' : c ∈ O := by
        by_contra h
        exact hz (if_neg h)
      obtain ⟨i, _, hi⟩ := hw₀support a b c z (by simpa only [wLow, if_pos hO'] using hz)
      exact hi.1
    change d / 4 ≤ scale * ∫ t in r..q, (periodicDyadicConvectionAnalysisSum Ulow (g t) wLow).re
    change (∫ t in r..q, (periodicDyadicConvectionAnalysisSum Ulow (g t) wLow).re) = ∑ i ∈ J, |low i| at hwork
    rwa [hwork]

set_option maxHeartbeats 2950000 in
/-- Split the same signed registry at an input cutoff for each output band.
    The high-input payment is independent of the largest output shell. -/
theorem SolvesOn.exists_transitionRegistry_outputDependent_payment_or_lowWork {T ν : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) :
    ∃ C > (0 : ℝ), ∀ {scale : ℝ}, 1 ≤ scale →
      ∃ root cut : ℕ, root ≤ cut ∧ scale ≤ (2 : ℝ) ^ root ∧ (2 : ℝ) ^ root ≤ 2 * scale ∧
        scale * Real.sqrt scale ≤ (2 : ℝ) ^ cut ∧ (2 : ℝ) ^ cut ≤ 2 * (scale * Real.sqrt scale) ∧
      ∀ {r q A d : ℝ}, 0 ≤ r → r ≤ q → q < T → 0 < A →
      ∀ (K : Finset ℤ) (S : Finset ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
        (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
      (∀ z, 0 ≤ a z) → (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
      ∀ (L : ℝ) (core exterior : Set Phase) (hcore : MeasurableSet core) (hexterior : MeasurableSet exterior)
        (J : Finset Modulations) (base : Space),
      let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
      let f (t : ℝ) := periodicSolenoidalSectionSignal E hE₀ (c t)
      let v (t : ℝ) := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ (c t)
      let Q := periodicDyadicAmbientAntiWick a ha ha₁
      let run := periodicTransitionCellRun r L S f v core exterior hcore hexterior
      (∀ t ∈ Icc r q, scale * (∑ j : Fin 3, (⟪Q (f t j), (f t j : PeriodicSignalL2)⟫_ℂ).re) ≤ A ^ 2) →
      d ≤ scale * ∑ second : Bool, ∑ i ∈ J, |run (second, i) q| →
      ν * (d / 4) / (C * A) ≤ (dissipationMeasure T ν base u (Ioc r q)).toReal ∨
      ∃ second : Bool, ∃ w : ℕ → ℕ → ℕ → PacketTriple → ℂ,
        (∀ j k l, Measurable (w j k l)) ∧ (∀ j k l z, ‖w j k l z‖ ≤ 1) ∧
        (∀ j k l z, w j k l z ≠ 0 →
          z ∈ (PeriodicConvectionCollarRegions.ofCoreExterior L second core exterior hcore hexterior).transition j k l) ∧
        d / 4 ≤ scale * ∫ t in r..q, (periodicDyadicConvectionAnalysisSum S (periodicMixedConvectionSignals (f t) (v t) second)
          (fun j k l z => if max j k ≤ periodicInputCutoffAtOutput root cut l + 2 then w j k l z else 0)).re := by
  obtain ⟨C, hC, hpay⟩ := hu.exists_outputDependentHighInput_payment hν
  refine ⟨C, hC, ?_⟩
  intro scale hscale
  obtain ⟨root, cut, hroot, hrootLower, hrootUpper, hcut, hcutUpper⟩ := exists_periodicInputCutoffAtOutput hscale
  refine ⟨root, cut, hroot, hrootLower, hrootUpper, hcut, hcutUpper, ?_⟩
  intro r q A d hr hrq hq hA K S E hE₀ a ha ha₁ ha₀ haK L core exterior hcore hexterior J base c f v Q run hcap hcharge
  have hscale₀ : 0 < scale := zero_lt_one.trans_le hscale
  obtain ⟨second, hhalf⟩ : ∃ b : Bool, d / 2 ≤ scale * ∑ i ∈ J, |run (b, i) q| := by
    by_contra! h
    rw [Fintype.sum_bool, mul_add] at hcharge
    linarith only [hcharge, h false, h true]
  let g (t : ℝ) := periodicMixedConvectionSignals (f t) (v t) second
  let U (i : Modulations) := periodicTransitionCell L core exterior hcore hexterior (second, i)
  have hc (n : WaveVector) : ContinuousOn (fun t => c t n) (Icc r q) :=
    (hu.continuousOn_velocityFourierCoeff hq n).mono (Icc_subset_Icc_left hr)
  have hf := continuousOn_periodicSolenoidalSectionSignal E hE₀ c hc
  have hv := continuousOn_periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ c hc
  have hg := continuousOn_periodicMixedConvectionSignals f v hf hv second
  have hU (i : Modulations) (j k l : ℕ) : MeasurableSet (U i j k l) :=
    measurableSet_periodicTransitionCell L core exterior hcore hexterior (second, i) j k l
  have hd (j k l : ℕ) : (↑J : Set Modulations).PairwiseDisjoint (fun i => U i j k l) := by
    intro i _ j' _ hij
    exact Set.disjoint_left.mpr (fun _ hi hj => hij (hi.2.symm.trans hj.2))
  obtain ⟨w, hw, hw₁, hsupport, hwork⟩ := exists_restrictedAnalysisSum_integral_eq_sum_abs hrq J S
    (fun _ _ _ => True) g hg U (fun i _ => hU i) hd
  let high (j k l : ℕ) (z : PacketTriple) := if periodicInputCutoffAtOutput root cut l + 2 < max j k then w j k l z else 0
  let low (j k l : ℕ) (z : PacketTriple) := if max j k ≤ periodicInputCutoffAtOutput root cut l + 2 then w j k l z else 0
  let work (select : ℕ → ℕ → ℕ → PacketTriple → ℂ) (t : ℝ) := (periodicDyadicConvectionAnalysisSum S (g t) select).re
  have hwhole : (∫ t in r..q, work w t) = ∑ i ∈ J, |run (second, i) q| := by
    simpa only [if_true] using hwork
  have hcont (select : ℕ → ℕ → ℕ → PacketTriple → ℂ)
      (hsel : ∀ j k l, Measurable (select j k l)) (hbound : ∀ j k l z, ‖select j k l z‖ ≤ 1) :
      IntervalIntegrable (work select) volume r q :=
    (Complex.continuous_re.comp_continuousOn
      (continuousOn_periodicDyadicConvectionAnalysisSum S g hg select hsel hbound)).intervalIntegrable_of_Icc hrq
  have hhigh := hcont high (fun j k l => by dsimp only [high]; split_ifs; exacts [hw j k l, measurable_const])
    (fun j k l z => by dsimp only [high]; split_ifs; exacts [hw₁ j k l z, by simp])
  have hlow := hcont low (fun j k l => by dsimp only [low]; split_ifs; exacts [hw j k l, measurable_const])
    (fun j k l z => by dsimp only [low]; split_ifs; exacts [hw₁ j k l z, by simp])
  have hsplit : (∫ t in r..q, work w t) = (∫ t in r..q, work high t) + ∫ t in r..q, work low t := by
    rw [← intervalIntegral.integral_add hhigh hlow]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [work]
    rw [← Complex.add_re]
    exact congrArg Complex.re (periodicDyadicConvectionAnalysisBox_split_inputs S S
      (periodicInputCutoffAtOutput root cut) (g t) w)
  by_cases hlarge : d / 4 ≤ scale * ∫ t in r..q, work high t
  · exact Or.inl (hpay hr hrq hq hscale₀ hA K S hroot hrootUpper hcut E hE₀ a ha ha₁ ha₀ haK second base w hw hw₁ hcap
      (hlarge.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hscale₀.le)))
  rw [← hwhole, hsplit, mul_add] at hhalf
  refine Or.inr ⟨second, w, hw, hw₁, ?_, ?_⟩
  · intro j k l z hz
    obtain ⟨i, _, hi⟩ := hsupport j k l z hz
    exact hi.1
  · change d / 4 ≤ scale * ∫ t in r..q, work low t
    linarith only [hhalf, lt_of_not_ge hlarge]

/-- Stop at the first crossing of a frontier for the total absolute work
    in the two transition registries. The energy cap is needed only on
    the prefixes where that total stays within the frontier. -/
theorem SolvesOn.exists_transitionRegistry_first_total_crossing_payment_or_lowWork {T ν : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) :
    ∃ C > (0 : ℝ), ∀ {scale B : ℝ}, 1 ≤ scale → 0 < B →
      ∃ cut : ℕ, B * scale ≤ 4 * periodicDyadicScale ((cut + 3 : ℕ) : ℤ) ∧
      4 * periodicDyadicScale ((cut + 3 : ℕ) : ℤ) ≤ 64 * max 1 B * (scale * Real.sqrt scale) ∧
      ∀ {r s A d : ℝ}, 0 ≤ r → r < s → s < T → 0 < A → 0 < d →
      ∀ (K : Finset ℤ) (S : Finset ℕ), (∀ k ∈ K, 4 * periodicDyadicScale k ≤ B * scale) →
      ∀ (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
        (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
      (∀ z, 0 ≤ a z) → (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
      ∀ (L : ℝ) (core exterior : Set Phase) (hcore : MeasurableSet core) (hexterior : MeasurableSet exterior)
        (J : Finset Modulations) (base : Space),
      let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
      let f (t : ℝ) := periodicSolenoidalSectionSignal E hE₀ (c t)
      let v (t : ℝ) := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ (c t)
      let Q := periodicDyadicAmbientAntiWick a ha ha₁
      let run := periodicTransitionCellRun r L S f v core exterior hcore hexterior
      let total (t : ℝ) := scale * ∑ second : Bool, ∑ i ∈ J, |run (second, i) t|
      (∀ t ∈ Icc r s, total t ≤ d → scale * (∑ j : Fin 3, (⟪Q (f t j), (f t j : PeriodicSignalL2)⟫_ℂ).re) ≤ A ^ 2) →
      d < total s →
      ∃ q ∈ Ioo r s, total q = d ∧ (∀ t ∈ Ico r q, total t < d) ∧
        (ν * (d / 4) / (C * (B ^ 2 * Real.sqrt B) * A) ≤ (dissipationMeasure T ν base u (Ioc r q)).toReal ∨
        ∃ second : Bool, ∃ w : ℕ → ℕ → ℕ → PacketTriple → ℂ,
          (∀ a b c, Measurable (w a b c)) ∧ (∀ a b c z, ‖w a b c z‖ ≤ 1) ∧
          (∀ a b c z, w a b c z ≠ 0 →
            z ∈ (PeriodicConvectionCollarRegions.ofCoreExterior L second core exterior hcore hexterior).transition a b c) ∧
          d / 4 ≤ scale * ∫ t in r..q, (periodicDyadicConvectionAnalysisSum (S.filter (· ≤ cut + 2))
            (periodicMixedConvectionSignals (f t) (v t) second) w).re) := by
  obtain ⟨C, hC, hcutoff⟩ := hu.exists_transitionRegistry_payment_or_lowWork hν
  refine ⟨C, hC, ?_⟩
  intro scale B hscale hB
  obtain ⟨cut, hretainCut, hfreq, hpay⟩ := hcutoff hscale hB
  refine ⟨cut, hretainCut, hfreq, ?_⟩
  intro r s A d hr hrs hs hA hd K S hKB E hE₀ a ha ha₁ ha₀ haK L core exterior hcore hexterior
    J base c f v Q run total hcap hbad
  have hc (n : WaveVector) : ContinuousOn (fun t => c t n) (Icc r s) :=
    (hu.continuousOn_velocityFourierCoeff hs n).mono (Icc_subset_Icc_left hr)
  have hf := continuousOn_periodicSolenoidalSectionSignal E hE₀ c hc
  have hv := continuousOn_periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ c hc
  have htotal : ContinuousOn total (Icc r s) := continuousOn_const.mul (continuousOn_finset_sum _ fun b _ =>
    continuousOn_finset_sum _ fun i _ =>
      (continuousOn_periodicTransitionCellRun hrs.le S f v hf hv core exterior hcore hexterior (b, i)).abs)
  have hreset : total r = 0 := by simp [total, run, periodicTransitionCellRun]
  obtain ⟨q, hq, hhit, hfirst⟩ := exists_first_crossing hrs.le htotal (by rwa [hreset]) hbad.le
  have hqs : q < s := hq.2.lt_of_ne (fun h => hbad.ne' (h ▸ hhit))
  have hcap' (t : ℝ) (ht : t ∈ Icc r q) : scale * (∑ j : Fin 3, (⟪Q (f t j), (f t j : PeriodicSignalL2)⟫_ℂ).re) ≤ A ^ 2 := by
    refine hcap t ⟨ht.1, ht.2.trans hq.2⟩ ?_
    rcases lt_or_eq_of_le ht.2 with hlt | htq
    · exact (hfirst t ⟨ht.1, hlt⟩).le
    · rw [htq, hhit]
  exact ⟨q, ⟨hq.1, hqs⟩, hhit, hfirst, hpay hr hq.1.le (hqs.trans hs) hA K S hKB E hE₀
    a ha ha₁ ha₀ haK L core exterior hcore hexterior J base hcap' hhit.ge⟩

set_option maxHeartbeats 2700000 in
/-- Once the mask retains the marked packet inputs to the prescribed
    deficit, a total-work crossing either pays at the high-input rate or
    yields a strictly earlier unmarked input record. The packet list and
    all its first-hit records are fixed before the mask. -/
theorem SolvesOn.exists_transitionRegistry_total_crossing_unmarked_input {T ν : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) :
    ∃ C > (0 : ℝ), ∃ testConstant > (0 : ℝ), ∀ {r s scale B A d : ℝ},
      0 ≤ r → r < s → s < T → 1 ≤ scale → 0 < B → 0 < A → 0 < d →
      ∃ cut : ℕ, B * scale ≤ 4 * periodicDyadicScale ((cut + 3 : ℕ) : ℤ) ∧
      4 * periodicDyadicScale ((cut + 3 : ℕ) : ℤ) ≤ 64 * max 1 B * (scale * Real.sqrt scale) ∧
      let testBound := testConstant * periodicDyadicScale ((cut + 3 : ℕ) : ℤ) ^ 5
      ∃ deficit > (0 : ℝ), ∃ frontier > (0 : ℝ),
      frontier = recurrentInputRegistryFrontier u r s (d / 4 / scale) testBound ∧ ∃ J : Finset OwnershipSpatialSourceIndex,
      let labels := ownershipRegistryInputLabels J
      ∃ records : Finset (Finset OwnershipInputPacketIndex × ℝ), records.card ≤ 2 ^ labels.card ∧
        (∀ x ∈ records, x.1 ⊆ labels ∧ x.2 ∈ Ioc r s ∧ hu.ownershipInputClusterPower x.1 x.2 = frontier ∧
          ∀ t ∈ Ico r x.2, hu.ownershipInputClusterPower x.1 t < frontier) ∧
        ∀ (K : Finset ℤ) (S : Finset ℕ), (∀ k ∈ K, 4 * periodicDyadicScale k ≤ B * scale) →
        ∀ (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E),
        (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) → (∀ k ∈ S, periodicDyadicBandModes (k : ℤ) ⊆ E) →
        ∀ (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
        (∀ z, 0 ≤ a z) → (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
        ∀ (L : ℝ) (core exterior : Set Phase) (hcore : MeasurableSet core) (hexterior : MeasurableSet exterior)
          (cells : Finset Modulations) (base : Space) (marked : Finset OwnershipInputPacketIndex),
        let D := retainedRegistryInputModes (cut + 3) E
        (∀ j ∈ marked, j ∈ labels →
          let packet := periodicSolenoidalSectionSignal E hE₀ (ownershipInverseGradientPacket D j)
          16 * (∑ i : Fin 3, ∫ z, (1 - a z) ^ 2 * ‖periodicDyadicGaussianIsometry (packet i) z‖ ^ 2
            ∂periodicMultiscaleMeasure) ≤ deficit ^ 2) →
        let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
        let f (t : ℝ) := periodicSolenoidalSectionSignal E hE₀ (c t)
        let v (t : ℝ) := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ (c t)
        let Q := periodicDyadicAmbientAntiWick a ha ha₁
        let run := periodicTransitionCellRun r L S f v core exterior hcore hexterior
        let total (t : ℝ) := scale * ∑ second : Bool, ∑ i ∈ cells, |run (second, i) t|
        ∀ {stop : ℝ}, stop ∈ Ioc r s →
        (∀ t ∈ Icc r stop, total t ≤ d → scale * (∑ j : Fin 3, (⟪Q (f t j), (f t j : PeriodicSignalL2)⟫_ℂ).re) ≤ A ^ 2) →
        d < total stop →
        ∃ q ∈ Ioo r stop, total q = d ∧ (∀ t ∈ Ico r q, total t < d) ∧
          (ν * (d / 4) / (C * (B ^ 2 * Real.sqrt B) * A) ≤ (dissipationMeasure T ν base u (Ioc r q)).toReal ∨
            ∃ test : PeriodicRetainedTransitionTest K (cut + 3) E L,
              test.mask = a ∧ test.core = core ∧ d / 4 / scale ≤ test.runningWork u r q ∧
            ∃ P ⊆ labels, P.Nonempty ∧ (∀ j ∈ P, j ∉ marked ∧ (ownershipInputPacketModes j ∩ D).Nonempty) ∧
              (frontier ≤ hu.ownershipInputClusterPower P r ∨ ∃ t ∈ Ioo r q, (P, t) ∈ records)) := by
  obtain ⟨C, hC, hcutoff⟩ := hu.exists_transitionRegistry_first_total_crossing_payment_or_lowWork hν
  obtain ⟨testConstant, htest, hregistry⟩ := hu.exists_lowMixedRegistry_unmarked_input_crossing_registry hν.le
  refine ⟨C, hC, testConstant, htest, ?_⟩
  intro r s scale B A d hr hrs hs hscale hB hA hd
  have hscale₀ : 0 < scale := zero_lt_one.trans_le hscale
  obtain ⟨cut, hretainCut, hfreq, hfirst⟩ := hcutoff hscale hB
  let minimumCharge := d / 4 / scale
  have hmin : 0 < minimumCharge := div_pos (div_pos hd (by norm_num)) hscale₀
  obtain ⟨deficit, hdeficit, frontier, hfrontier, hfrontierEq, J, records, hcard, hrec, hfind⟩ :=
    hregistry hr hrs hs hmin (cut + 3)
  refine ⟨cut, hretainCut, hfreq, deficit, hdeficit, frontier, hfrontier, hfrontierEq, J, records, hcard, hrec, ?_⟩
  intro K S hKB E hE₀ hK hS a ha ha₁ ha₀ haK L core exterior hcore hexterior cells base marked D hretain
    c f v Q run total stop hstop hcap hbad
  obtain ⟨q, hq, hhit, hprior, hpay | ⟨second, w, hw, hw₁, hsupport, hwork⟩⟩ :=
    hfirst hr hstop.1 (hstop.2.trans_lt hs) hA hd K S hKB E hE₀ a ha ha₁ ha₀ haK L core exterior hcore hexterior cells base hcap hbad
  · exact ⟨q, hq, hhit, hprior, Or.inl hpay⟩
  · refine ⟨q, hq, hhit, hprior, Or.inr ?_⟩
    let U := S.filter (· ≤ cut + 2)
    let work (t : ℝ) := (periodicDyadicConvectionAnalysisSum U (periodicMixedConvectionSignals (f t) (v t) second) w).re
    have hrun : minimumCharge ≤ ∫ t in r..q, work t := (div_le_iff₀ hscale₀).mpr (by
      rw [mul_comm (∫ t in r..q, work t) scale]
      exact hwork)
    let test : PeriodicRetainedTransitionTest K (cut + 3) E L :=
      ⟨U, fun k hk => Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2,
        fun k hk => hS k (Finset.mem_filter.mp hk).1, hK, hE₀, a, ha, ha₁, ha₀, haK,
        core, exterior, hcore, hexterior, second, w, hw, hw₁, hsupport⟩
    exact ⟨test, rfl, rfl, hrun, hfind K U test.shellsBelow E hE₀ hK test.shellsCovered a ha ha₁ haK marked hretain second w hw hw₁
      ⟨hq.1, hq.2.le.trans hstop.2⟩ le_rfl (hrun.trans (le_abs_self _))⟩

end NavierStokes
