import PeriodicConvectionTruncation

/-!
# The signed transition registry

Disjoint measurable cells give the exact signed registry. The absolute
discarded work over any finite family of these cells is controlled by a single
shell cutoff, independently of the number of cells.
-/

open MeasureTheory Set

namespace NavierStokes

local notation "PacketPoint" => PacketTorus × WaveVector
local notation "PacketTriple" => PacketPoint × PacketPoint × PacketPoint
local notation "ModulationTriple" => WaveVector × WaveVector × WaveVector

private theorem modulation_le_on_near_convection {a b c : ℕ} {L : ℝ} {z : PacketTriple}
    (h : periodicDyadicConvectionPhaseDistance (a : ℤ) (b : ℤ) (c : ℤ) z.1 z.2.1 z.2.2 < L) :
    frequencyMagnitude z.1.2 < L * periodicDyadicScale a ∧
      frequencyMagnitude z.2.1.2 < L * periodicDyadicScale b ∧
      frequencyMagnitude z.2.2.2 < L * periodicDyadicScale c := by
  let A := periodicDyadicScale (a : ℤ)
  let B := periodicDyadicScale (b : ℤ)
  let C := periodicDyadicScale (c : ℤ)
  have hA : 0 < A := periodicDyadicScale_pos _
  have hB : 0 < B := periodicDyadicScale_pos _
  have hC : 0 < C := periodicDyadicScale_pos _
  change min A B * ‖z.2.1.1 - z.1.1‖ + min B C * ‖z.2.2.1 - z.2.1.1‖ + min A C * ‖z.2.2.1 - z.1.1‖ +
    (frequencyMagnitude (z.2.2.2 - z.1.2 - z.2.1.2) / max A (max B C) + frequencyMagnitude z.1.2 / A +
      frequencyMagnitude z.2.1.2 / B + frequencyMagnitude z.2.2.2 / C) < L at h
  have hx : 0 ≤ min A B * ‖z.2.1.1 - z.1.1‖ := by positivity
  have hy : 0 ≤ min B C * ‖z.2.2.1 - z.2.1.1‖ := by positivity
  have hz : 0 ≤ min A C * ‖z.2.2.1 - z.1.1‖ := by positivity
  have hd : 0 ≤ frequencyMagnitude (z.2.2.2 - z.1.2 - z.2.1.2) / max A (max B C) :=
    div_nonneg (frequencyMagnitude_nonneg _) (hA.le.trans (le_max_left _ _))
  have ha : 0 ≤ frequencyMagnitude z.1.2 / A := div_nonneg (frequencyMagnitude_nonneg _) hA.le
  have hb : 0 ≤ frequencyMagnitude z.2.1.2 / B := div_nonneg (frequencyMagnitude_nonneg _) hB.le
  have hc : 0 ≤ frequencyMagnitude z.2.2.2 / C := div_nonneg (frequencyMagnitude_nonneg _) hC.le
  exact ⟨(div_lt_iff₀ hA).mp (by linarith only [h, hx, hy, hz, hd, hb, hc]),
    (div_lt_iff₀ hB).mp (by linarith only [h, hx, hy, hz, hd, ha, hc]),
    (div_lt_iff₀ hC).mp (by linarith only [h, hx, hy, hz, hd, ha, hb])⟩

/-- The near phase cutoff bounds all three lattice modulations at every
    retained shell, independently of the hull or the spatial collars. -/
theorem modulation_mem_waveBox_of_near_convection {a b c N : ℕ} {L : ℝ} {z : PacketTriple}
    (hL : 0 ≤ L) (ha : a ≤ N) (hb : b ≤ N) (hc : c ≤ N)
    (hz : periodicDyadicConvectionPhaseDistance (a : ℤ) (b : ℤ) (c : ℤ) z.1 z.2.1 z.2.2 < L) :
    let S := waveBox ⌈L * periodicDyadicScale (N : ℤ)⌉₊
    (z.1.2, z.2.1.2, z.2.2.2) ∈ S.product (S.product S) := by
  intro S
  have hmem (k : ℕ) (hk : k ≤ N) (n : WaveVector) (hn : frequencyMagnitude n < L * periodicDyadicScale k) : n ∈ S := by
    apply mem_waveBox.mpr
    intro i
    have hfreq : Real.sqrt (waveLengthSq n) ≤ frequencyMagnitude n :=
      le_mul_of_one_le_left (Real.sqrt_nonneg _) (by linarith only [Real.pi_gt_three])
    exact (wave_coordinate_le n i).trans (hfreq.trans (hn.le.trans ((mul_le_mul_of_nonneg_left
      (periodicDyadicScale_mono (show (k : ℤ) ≤ N from by exact_mod_cast hk)) hL).trans (Nat.le_ceil _))))
  obtain ⟨h₁, h₂, h₃⟩ := modulation_le_on_near_convection hz
  exact Finset.mem_product.mpr ⟨hmem a ha _ h₁, Finset.mem_product.mpr ⟨hmem b hb _ h₂, hmem c hc _ h₃⟩⟩

private theorem periodicDyadicSelectedConvectionForm_sum {ι : Type*} (J : Finset ι)
    (k : Fin 3 → ℤ) (e : Fin 3 → ComplexVelocity) (F : Fin 3 → PeriodicPhaseL2)
    (w : ι → PacketTriple → ℂ) (hw : ∀ i ∈ J, Measurable (w i)) (hw₁ : ∀ i ∈ J, ∀ z, ‖w i z‖ ≤ 1) :
    periodicDyadicSelectedConvectionForm k e F (fun z => ∑ i ∈ J, w i z) =
      ∑ i ∈ J, periodicDyadicSelectedConvectionForm k e F (w i) := by
  let μ := periodicPacketMeasure.prod (periodicPacketMeasure.prod periodicPacketMeasure)
  let G (z : PacketTriple) :=
    periodicDyadicConvectionKernel (k 0) (k 1) (k 2) z.1 z.2.1 z.2.2 (e 0) (e 1) (e 2) *
      (centeredPeriodicSynthesisCoefficient (F 0) z.1 * centeredPeriodicSynthesisCoefficient (F 1) z.2.1 *
        (starRingEnd ℂ) (centeredPeriodicSynthesisCoefficient (F 2) z.2.2))
  have hG : Integrable G μ := (inner_periodicDyadicShellSolenoidal_convection_eq_integral
    (k 0) (k 1) (k 2) (F 0) (F 1) (F 2) (e 0) (e 1) (e 2)).1
  have hI (i : ι) (hi : i ∈ J) : Integrable (fun z => w i z * G z) μ :=
    hG.bdd_mul (hw i hi).aestronglyMeasurable (Filter.Eventually.of_forall (hw₁ i hi))
  change (∫ z, (∑ i ∈ J, w i z) * G z ∂μ) = ∑ i ∈ J, ∫ z, w i z * G z ∂μ
  simp_rw [Finset.sum_mul]
  exact integral_finset_sum J hI

/-- Adding finitely many selectors adds the signed work, before any real
    part or absolute value is taken. -/
theorem periodicDyadicConvectionAnalysisSum_sum_selectors {ι : Type*} (J : Finset ι) (S : Finset ℕ)
    (f : Fin 3 → Fin 3 → PeriodicMeanZeroL2) (w : ι → ℕ → ℕ → ℕ → PacketTriple → ℂ)
    (hw : ∀ i ∈ J, ∀ a b c, Measurable (w i a b c)) (hw₁ : ∀ i ∈ J, ∀ a b c z, ‖w i a b c z‖ ≤ 1) :
    periodicDyadicConvectionAnalysisSum S f (fun a b c z => ∑ i ∈ J, w i a b c z) =
      ∑ i ∈ J, periodicDyadicConvectionAnalysisSum S f (w i) := by
  unfold periodicDyadicConvectionAnalysisSum periodicDyadicConvectionAnalysisBox
  simp_rw [Finset.sum_comm (s := J)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  exact periodicDyadicSelectedConvectionForm_sum J _ _ _ (fun i => w i a b c)
    (fun i hi => hw i hi a b c) (fun i hi => hw₁ i hi a b c)

private theorem periodicDyadicSelectedConvectionForm_const_mul (k : Fin 3 → ℤ)
    (e : Fin 3 → ComplexVelocity) (F : Fin 3 → PeriodicPhaseL2) (w : PacketTriple → ℂ) (η : ℂ) :
    periodicDyadicSelectedConvectionForm k e F (fun z => η * w z) =
      η * periodicDyadicSelectedConvectionForm k e F w := by
  unfold periodicDyadicSelectedConvectionForm
  simp only [mul_assoc]
  exact integral_smul η _

/-- Multiplying a packet selector by a constant scales its signed work. -/
theorem periodicDyadicConvectionAnalysisSum_const_mul (S : Finset ℕ)
    (f : Fin 3 → Fin 3 → PeriodicMeanZeroL2) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (η : ℂ) :
    periodicDyadicConvectionAnalysisSum S f (fun a b c z => η * w a b c z) =
      η * periodicDyadicConvectionAnalysisSum S f w := by
  simp only [periodicDyadicConvectionAnalysisSum, periodicDyadicConvectionAnalysisBox,
    periodicDyadicSelectedConvectionForm_const_mul, Finset.mul_sum]

private theorem sum_indicator_eq_indicator_biUnion {ι X : Type*} (J : Finset ι) (U : ι → Set X)
    (hU : (↑J : Set ι).PairwiseDisjoint U) (x : X) :
    (∑ i ∈ J, (U i).indicator (fun _ => (1 : ℂ)) x) = (⋃ i ∈ J, U i).indicator (fun _ => 1) x := by
  classical
  by_cases hx : x ∈ ⋃ i ∈ J, U i
  · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    rw [Set.indicator_of_mem hx, Finset.sum_eq_single_of_mem i hi, Set.indicator_of_mem hxi]
    intro j hj hji
    exact Set.indicator_of_notMem (fun hxj => Set.disjoint_left.mp (hU hj hi hji) hxj hxi) _
  · rw [Set.indicator_of_notMem hx]
    exact Finset.sum_eq_zero fun i hi => Set.indicator_of_notMem (fun hxi => hx (mem_iUnion₂.mpr ⟨i, hi, hxi⟩)) _

/-- A disjoint measurable partition of the transition region produces its
    exact registry of signed coefficient integrals. -/
theorem PeriodicConvectionCollarRegions.transitionSum_eq_sum_cells {ι : Type*} {L : ℝ}
    (R : PeriodicConvectionCollarRegions L) (J : Finset ι) (S : Finset ℕ) (f : Fin 3 → Fin 3 → PeriodicMeanZeroL2)
    (U : ι → ℕ → ℕ → ℕ → Set PacketTriple)
    (hU : ∀ i ∈ J, ∀ a b c, MeasurableSet (U i a b c))
    (hd : ∀ a b c, (↑J : Set ι).PairwiseDisjoint (fun i => U i a b c))
    (hcover : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, R.transition a b c = ⋃ i ∈ J, U i a b c) :
    R.transitionSum S f = ∑ i ∈ J, periodicDyadicConvectionAnalysisSum S f
      (fun a b c => (U i a b c).indicator (fun _ => 1)) := by
  classical
  let w (i : ι) (a b c : ℕ) := (U i a b c).indicator (fun _ => (1 : ℂ))
  have heq : R.transitionSum S f = periodicDyadicConvectionAnalysisSum S f (fun a b c z => ∑ i ∈ J, w i a b c z) := by
    unfold PeriodicConvectionCollarRegions.transitionSum periodicDyadicConvectionAnalysisSum periodicDyadicConvectionAnalysisBox
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun c hc => ?_
    dsimp only
    rw [hcover a ha b hb c hc]
    congr 1
    funext z
    exact (sum_indicator_eq_indicator_biUnion J (fun i => U i a b c) (hd a b c) z).symm
  rw [heq]
  exact periodicDyadicConvectionAnalysisSum_sum_selectors J S f w
    (fun i hi a b c => measurable_const.indicator (hU i hi a b c))
    (fun i hi a b c z => by
      change ‖(U i a b c).indicator (fun _ => (1 : ℂ)) z‖ ≤ 1
      rw [Set.indicator_apply]
      split
      · exact norm_one.le
      · rw [norm_zero]; exact zero_le_one)

/-- On the retained shells the canonical transition region admits a finite
    measurable partition by its three modulation labels. The label count is
    fixed by the shell and distance cutoffs before the hull is chosen. -/
theorem PeriodicConvectionCollarRegions.ofCoreExterior_transitionSum_eq_modulation_cells
    {L : ℝ} (hL : 0 ≤ L) (secondInput : Bool) (inputCore outputExterior : Set PeriodicFramePhase)
    (hi : MeasurableSet inputCore) (ho : MeasurableSet outputExterior) (S : Finset ℕ) (N : ℕ)
    (hS : ∀ k ∈ S, k ≤ N) (f : Fin 3 → Fin 3 → PeriodicMeanZeroL2) :
    let R := ofCoreExterior L secondInput inputCore outputExterior hi ho
    let W := waveBox ⌈L * periodicDyadicScale (N : ℤ)⌉₊
    let J := W.product (W.product W)
    let U (i : ModulationTriple) (a b c : ℕ) :=
      R.transition a b c ∩ {z : PacketTriple | (z.1.2, z.2.1.2, z.2.2.2) = i}
    R.transitionSum S f = ∑ i ∈ J, periodicDyadicConvectionAnalysisSum S f
      (fun a b c => (U i a b c).indicator (fun _ => 1)) := by
  intro R W J U
  apply R.transitionSum_eq_sum_cells J S f U
  · intro i _ a b c
    let m (z : PacketTriple) : ModulationTriple := (z.1.2, z.2.1.2, z.2.2.2)
    have hm : Measurable m := measurable_fst.snd.prodMk (measurable_snd.fst.snd.prodMk measurable_snd.snd.snd)
    exact (R.measurable_transition a b c).inter (hm (measurableSet_singleton i))
  · intro a b c i _ j _ hij
    apply Set.disjoint_left.mpr
    intro z hzi hzj
    exact hij (hzi.2.symm.trans hzj.2)
  · intro a ha b hb c hc
    ext z
    constructor
    · intro hz
      have hnear := ((mem_ofCoreExterior_transition L secondInput inputCore outputExterior hi ho a b c z).mp hz).1.1
      have hmod : (z.1.2, z.2.1.2, z.2.2.2) ∈ J :=
        modulation_mem_waveBox_of_near_convection hL (hS a ha) (hS b hb) (hS c hc) hnear
      exact mem_iUnion₂.mpr ⟨_, hmod, hz, rfl⟩
    · intro hz
      obtain ⟨i, hi', hzi⟩ := mem_iUnion₂.mp hz
      exact hzi.1

/-- The mixed term and the three lattice modulations of a transition cell. -/
noncomputable def periodicTransitionLabels (L : ℝ) (N : ℕ) : Finset (Bool × ModulationTriple) :=
  let W := waveBox ⌈L * periodicDyadicScale (N : ℤ)⌉₊
  Finset.univ.product (W.product (W.product W))

noncomputable def periodicTransitionCell (L : ℝ) (core exterior : Set PeriodicFramePhase)
    (hcore : MeasurableSet core) (hexterior : MeasurableSet exterior) (i : Bool × ModulationTriple)
    (a b c : ℕ) : Set PacketTriple :=
  let R := PeriodicConvectionCollarRegions.ofCoreExterior L i.1 core exterior hcore hexterior
  R.transition a b c ∩ {z : PacketTriple | (z.1.2, z.2.1.2, z.2.2.2) = i.2}

theorem measurableSet_periodicTransitionCell (L : ℝ) (core exterior : Set PeriodicFramePhase)
    (hcore : MeasurableSet core) (hexterior : MeasurableSet exterior) (i : Bool × ModulationTriple) (a b c : ℕ) :
    MeasurableSet (periodicTransitionCell L core exterior hcore hexterior i a b c) :=
  ((PeriodicConvectionCollarRegions.ofCoreExterior L i.1 core exterior hcore hexterior).measurable_transition a b c).inter
    ((measurable_fst.snd.prodMk (measurable_snd.fst.snd.prodMk measurable_snd.snd.snd)) (measurableSet_singleton i.2))

set_option maxHeartbeats 1400000 in
/-- One cutoff controls the sum of the absolute real discarded pairings of
    every disjoint finite registry. The selector chooses the sign of each
    discarded pairing before applying the uniform shell estimate. -/
theorem sum_abs_re_sub_periodicDyadicConvectionAnalysisSum_cells_cutoff_le {ι : Type*} :
    ∃ C ≥ (0 : ℝ), ∀ (J : Finset ι) (S : Finset ℕ) (N : ℕ) (f : Fin 3 → Fin 3 → PeriodicMeanZeroL2)
      (U : ι → ℕ → ℕ → ℕ → Set PacketTriple),
      (∀ i ∈ J, ∀ a b c, MeasurableSet (U i a b c)) →
      (∀ a b c, (↑J : Set ι).PairwiseDisjoint (fun i => U i a b c)) →
      ∀ B D : Fin 3 → ℝ, (∀ i, 0 ≤ B i) → (∀ i, 0 ≤ D i) →
      (∀ i j, periodicDyadicCoefficientPower (periodicConvectionAnalysisWeight i) univ
        (periodicDyadicGaussianIsometry (f i j)) ≤ ENNReal.ofReal (B i ^ 2)) →
      (∀ i j, periodicDyadicCoefficientPower (periodicConvectionAnalysisWeight i + 1) univ
        (periodicDyadicGaussianIsometry (f i j)) ≤ ENNReal.ofReal (D i ^ 2)) →
      let w (i : ι) (a b c : ℕ) := (U i a b c).indicator (fun _ => (1 : ℂ))
      let T := S.filter fun k => k < N
      (∑ i ∈ J, |(periodicDyadicConvectionAnalysisSum S f (w i) - periodicDyadicConvectionAnalysisSum T f (w i)).re|) ≤
        C * (2 : ℝ)⁻¹ ^ N * (D 0 * B 1 * B 2 + B 0 * D 1 * B 2 + B 0 * B 1 * D 2) := by
  classical
  obtain ⟨C, hC, hcut⟩ := norm_sub_periodicDyadicConvectionAnalysisSum_cutoff_le
  refine ⟨C, hC, ?_⟩
  intro J S N f U hU hd B D hB hD hp hp' w T
  let W (S' : Finset ℕ) (i : ι) := periodicDyadicConvectionAnalysisSum S' f (w i)
  let x (i : ι) := (W S i - W T i).re
  let η (i : ι) : ℝ := if 0 ≤ x i then 1 else -1
  let w₁ (i : ι) (a b c : ℕ) (z : PacketTriple) := (η i : ℂ) * w i a b c z
  let wSum (a b c : ℕ) (z : PacketTriple) := ∑ i ∈ J, w₁ i a b c z
  have hη (i : ι) : ‖(η i : ℂ)‖ = 1 := by rw [Complex.norm_real]; dsimp only [η]; split <;> norm_num
  have hw₁ (i : ι) (a b c : ℕ) (z : PacketTriple) : ‖w₁ i a b c z‖ ≤ 1 := by
    rw [show ‖w₁ i a b c z‖ = ‖(η i : ℂ)‖ * ‖w i a b c z‖ from norm_mul _ _, hη i, one_mul]
    change ‖(U i a b c).indicator (fun _ => (1 : ℂ)) z‖ ≤ 1
    rw [Set.indicator_apply]
    split <;> simp
  have hSum (a b c : ℕ) (z : PacketTriple) : ‖wSum a b c z‖ ≤ 1 := by
    by_cases hz : z ∈ ⋃ i ∈ J, U i a b c
    · obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp hz
      have hzero (j : ι) (hj : j ∈ J) (hji : j ≠ i) : w₁ j a b c z = 0 := by
        have hnot : z ∉ U j a b c := fun hzj => Set.disjoint_left.mp (hd a b c hj hi hji) hzj hzi
        simp only [w₁, w, Set.indicator_of_notMem hnot, mul_zero]
      rw [show wSum a b c z = w₁ i a b c z from Finset.sum_eq_single_of_mem i hi hzero]
      exact hw₁ i a b c z
    · have hzero (i : ι) (hi : i ∈ J) : w₁ i a b c z = 0 := by
        have hnot : z ∉ U i a b c := fun hzi => hz (mem_iUnion₂.mpr ⟨i, hi, hzi⟩)
        simp only [w₁, w, Set.indicator_of_notMem hnot, mul_zero]
      simp only [wSum, Finset.sum_eq_zero hzero, norm_zero, zero_le_one]
  have hwork (S' : Finset ℕ) : periodicDyadicConvectionAnalysisSum S' f wSum = ∑ i ∈ J, (η i : ℂ) * W S' i := by
    rw [periodicDyadicConvectionAnalysisSum_sum_selectors J S' f w₁
      (fun i hi a b c => measurable_const.mul (measurable_const.indicator (hU i hi a b c)))
      (fun i _ => hw₁ i)]
    exact Finset.sum_congr rfl fun i _ => periodicDyadicConvectionAnalysisSum_const_mul S' f (w i) (η i)
  have hreal : (periodicDyadicConvectionAnalysisSum S f wSum - periodicDyadicConvectionAnalysisSum T f wSum).re =
      ∑ i ∈ J, |x i| := by
    rw [hwork S, hwork T, ← Finset.sum_sub_distrib, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_sub, Complex.re_ofReal_mul]
    change η i * x i = |x i|
    dsimp only [η]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  change (∑ i ∈ J, |x i|) ≤ _
  rw [← hreal]
  exact (Complex.re_le_norm _).trans (hcut S N f wSum hSum B D hB hD hp hp')

/-- Individual time-integrated tolerances bound the signed transition work
    on the union of the surviving registry cells. -/
theorem PeriodicConvectionCollarRegions.abs_integral_transitionSum_le_sum_tolerances
    {ι : Type*} {L r s : ℝ} (R : PeriodicConvectionCollarRegions L) (J : Finset ι) (S : Finset ℕ)
    (f : ℝ → Fin 3 → Fin 3 → PeriodicMeanZeroL2) (U : ι → ℕ → ℕ → ℕ → Set PacketTriple)
    (hU : ∀ i ∈ J, ∀ a b c, MeasurableSet (U i a b c))
    (hd : ∀ a b c, (↑J : Set ι).PairwiseDisjoint (fun i => U i a b c))
    (hcover : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, R.transition a b c = ⋃ i ∈ J, U i a b c) (τ : ι → ℝ) :
    let cell (i : ι) (t : ℝ) := (periodicDyadicConvectionAnalysisSum S (f t)
      (fun a b c => (U i a b c).indicator (fun _ => 1))).re
    (∀ i ∈ J, IntervalIntegrable (cell i) volume r s) →
    (∀ i ∈ J, |∫ t in r..s, cell i t| ≤ τ i) →
    |∫ t in r..s, (R.transitionSum S (f t)).re| ≤ ∑ i ∈ J, τ i := by
  intro cell hI hτ
  have hsplit (t : ℝ) : (R.transitionSum S (f t)).re = ∑ i ∈ J, cell i t := by
    rw [R.transitionSum_eq_sum_cells J S (f t) U hU hd hcover, Complex.re_sum]
  simp only [hsplit]
  rw [intervalIntegral.integral_finset_sum hI]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hτ)

/-- The absolute time-integrated discarded work has a bound independent of the
    number of disjoint cells, even when each cell has a different endpoint. -/
theorem sum_abs_integral_re_sub_periodicDyadicConvectionAnalysisSum_cells_cutoff_le {ι : Type*} :
    ∃ C ≥ (0 : ℝ), ∀ (J : Finset ι) (S : Finset ℕ) (N : ℕ) {r s : ℝ}, r ≤ s →
      ∀ (f : ℝ → Fin 3 → Fin 3 → PeriodicMeanZeroL2) (U : ι → ℕ → ℕ → ℕ → Set PacketTriple),
      (∀ i ∈ J, ∀ a b c, MeasurableSet (U i a b c)) →
      (∀ a b c, (↑J : Set ι).PairwiseDisjoint (fun i => U i a b c)) →
      ∀ B D : Fin 3 → ℝ, (∀ i, 0 ≤ B i) → (∀ i, 0 ≤ D i) →
      (∀ t ∈ Icc r s, ∀ i j, periodicDyadicCoefficientPower (periodicConvectionAnalysisWeight i) univ
        (periodicDyadicGaussianIsometry (f t i j)) ≤ ENNReal.ofReal (B i ^ 2)) →
      (∀ t ∈ Icc r s, ∀ i j, periodicDyadicCoefficientPower (periodicConvectionAnalysisWeight i + 1) univ
        (periodicDyadicGaussianIsometry (f t i j)) ≤ ENNReal.ofReal (D i ^ 2)) →
      let w (i : ι) (a b c : ℕ) := (U i a b c).indicator (fun _ => (1 : ℂ))
      let T := S.filter fun k => k < N
      let cell (i : ι) (t : ℝ) := (periodicDyadicConvectionAnalysisSum S (f t) (w i) -
        periodicDyadicConvectionAnalysisSum T (f t) (w i)).re
      (∀ i ∈ J, IntervalIntegrable (cell i) volume r s) →
      ∀ q : ι → ℝ, (∀ i ∈ J, q i ∈ Icc r s) →
      (∑ i ∈ J, |∫ t in r..q i, cell i t|) ≤
        (s - r) * (C * (2 : ℝ)⁻¹ ^ N * (D 0 * B 1 * B 2 + B 0 * D 1 * B 2 + B 0 * B 1 * D 2)) := by
  obtain ⟨C, hC, h⟩ := sum_abs_re_sub_periodicDyadicConvectionAnalysisSum_cells_cutoff_le (ι := ι)
  refine ⟨C, hC, ?_⟩
  intro J S N r s hrs f U hU hd B D hB hD hp hp' w T cell hI q hq
  let K := C * (2 : ℝ)⁻¹ ^ N * (D 0 * B 1 * B 2 + B 0 * D 1 * B 2 + B 0 * B 1 * D 2)
  have hIabs (i : ι) (hi : i ∈ J) : IntervalIntegrable (fun t => |cell i t|) volume r s := (hI i hi).abs
  calc
    _ ≤ ∑ i ∈ J, ∫ t in r..s, |cell i t| := by
      apply Finset.sum_le_sum
      intro i hi
      refine (by simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (f := cell i) (hq i hi).1 :
          |∫ t in r..q i, cell i t| ≤ ∫ t in r..q i, |cell i t|).trans ?_
      exact intervalIntegral.integral_mono_interval le_rfl (hq i hi).1 (hq i hi).2
        (Filter.Eventually.of_forall fun t => abs_nonneg (cell i t)) (hIabs i hi)
    _ = ∫ t in r..s, ∑ i ∈ J, |cell i t| := (intervalIntegral.integral_finset_sum hIabs).symm
    _ ≤ ∫ _ in r..s, K := by
      have hsum : IntervalIntegrable (fun t => ∑ i ∈ J, |cell i t|) volume r s := by
        rw [show (fun t => ∑ i ∈ J, |cell i t|) = ∑ i ∈ J, (fun t => |cell i t|) from
          funext fun t => (Finset.sum_apply t J (fun i t => |cell i t|)).symm]
        exact IntervalIntegrable.sum J hIabs
      exact intervalIntegral.integral_mono_on hrs hsum intervalIntegrable_const
        (fun t ht => h J S N (f t) U hU hd B D hB hD (hp t ht) (hp' t ht))
    _ = _ := by rw [intervalIntegral.integral_const]; rfl

end NavierStokes
