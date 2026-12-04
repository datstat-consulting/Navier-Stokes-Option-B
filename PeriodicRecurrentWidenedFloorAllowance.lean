import PeriodicFlexibleReceiverFloorSaturation

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes.RecurrentBlockBandExit.RegeneratedRetest

local notation "Register" => Finset FloorTaylorEvent
local notation "CellLabel" => Bool × (WaveVector × WaveVector × WaveVector)
local notation "PacketPoint" => PacketTorus × WaveVector
local notation "PacketTriple" => PacketPoint × PacketPoint × PacketPoint

private theorem floorLowLowSourceTest_weighted_selectors {ι : Type*} {K : Finset ℤ} {N : ℕ}
    {E : Finset WaveVector} {L M : ℝ} (test : PeriodicRetainedTransitionTest K N E L) (J : Finset ι)
    (w : ι → ℕ → ℕ → ℕ → PacketTriple → ℂ) (σ : ι → ℝ)
    (hw : ∀ i ∈ J, ∀ a b c, Measurable (w i a b c))
    (hw₁ : ∀ i ∈ J, ∀ a b c z, ‖w i a b c z‖ ≤ 1) (hσ : ∀ i ∈ J, |σ i| ≤ 1)
    (c : WaveVector → ComplexVelocity) :
    let G (v : ℕ → ℕ → ℕ → PacketTriple → ℂ) := periodicFloorLowLowSourceTest M test.shells N E test.zeroNotMem
      test.mask test.maskMeasurable test.maskBound v c
    G (fun a b c z => ∑ i ∈ J, (σ i : ℂ) * w i a b c z) = ∑ i ∈ J, (σ i : ℂ) • G (w i) := by
  intro G
  let D := retainedRegistryInputModes N E
  let low := (D.filter (fun n => frequencyMagnitude n ≤ M)).product (Finset.univ : Finset (Fin 3))
  let d (n : WaveVector) := if n ∈ D then c n else 0
  let v := periodicLerayLocalizedSectionSignal E test.zeroNotMem test.mask test.maskMeasurable test.maskBound d
  let F := periodicSolenoidalSectionLinear E test.zeroNotMem
  let w₁ (i : ι) (a b c : ℕ) (z : PacketTriple) := (σ i : ℂ) * w i a b c z
  let W (a b c : ℕ) (z : PacketTriple) := ∑ i ∈ J, w₁ i a b c z
  let H (w' : ℕ → ℕ → ℕ → PacketTriple → ℂ) := periodicSectionSourceKernel test.shells F F v w'
  have hsum (z : PeriodicSourceIndex) : H W z = ∑ i ∈ J, (σ i : ℂ) * H (w i) z := by
    dsimp only [H, periodicSectionSourceKernel]
    rw [periodicDyadicConvectionAnalysisSum_sum_selectors J _ _ w₁
      (fun i hi a b c => measurable_const.mul (hw i hi a b c)) (fun i hi a b c z => ?_)]
    · exact Finset.sum_congr rfl fun i _ => periodicDyadicConvectionAnalysisSum_const_mul _ _ _ _
    · rw [show ‖w₁ i a b c z‖ = ‖(σ i : ℂ)‖ * ‖w i a b c z‖ from norm_mul _ _, Complex.norm_real]
      exact mul_le_one₀ (hσ i hi) (norm_nonneg _) (hw₁ i hi a b c z)
  change finitePeriodicSourceTest 1 (low.product low) (H W) =
    ∑ i ∈ J, (σ i : ℂ) • finitePeriodicSourceTest 1 (low.product low) (H (w i))
  simp only [finitePeriodicSourceTest_one_eq_sum, Finset.smul_sum]
  rw [Finset.sum_comm (s := J)]
  refine Finset.sum_congr rfl fun z _ => ?_
  let d := (frequencyMagnitude z.1.1 : ℂ) * (frequencyMagnitude z.2.1 : ℂ)
  change ((starRingEnd ℂ) (H W z) / d) • physicalPeriodicSourceBasis z =
    ∑ i ∈ J, (σ i : ℂ) • (((starRingEnd ℂ) (H (w i) z) / d) • physicalPeriodicSourceBasis z)
  rw [hsum, map_sum, Finset.sum_div, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, Complex.conj_ofReal, mul_div_assoc, smul_smul]

set_option maxHeartbeats 3200000 in
/-- Disjoint first-placement cells on the widened signed section share one
    physical two-low work allowance. The bound uses the common prefix and
    permits each cell to stop at a different time within it. -/
theorem exists_sum_abs_widenedCell_floorLowLowWork_bound :
    ∃ C > (0 : ℝ), ∀ {T ν r s scale B floor charge detector testConstant aboveTestConstant b payment : ℝ}
      {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
      {seeds : Finset WaveVector}
      {e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
      {regs : e.RegeneratedInputRegistries b payment} {basePoint : Space}
      (ret : RegeneratedRetest regs basePoint) (N : ℕ) (extra active : Register)
      (A : ℝ) (hA : 0 ≤ A) (S : Finset ℕ) (hS : S ⊆ Finset.range N)
      {M η stop : ℝ}, 0 < ν → 0 ≤ r → r ≤ stop → stop < T → 1 ≤ M → 0 < η →
      (∀ k ∈ ret.shells, M ≤ periodicDyadicScale k) →
      (∀ t ∈ Icc r stop, periodicFloorReceiverEnergy M u t ≤ η ^ 2) →
      ∀ (J : Finset CellLabel) (q : CellLabel → ℝ), (∀ i ∈ J, i.1 = false) → (∀ i ∈ J, q i ∈ Icc r stop) →
        ν * (∑ i ∈ J, |(ret.receiverCellTestAt N extra active A hA S hS i).floorLowLowWork hu M r (q i)|) ≤
          C * (M ^ 3 * Real.sqrt M) * η * (dissipationMeasure T ν 0 u (Ioc r stop)).toReal := by
  classical
  obtain ⟨C, hC, hsource⟩ := exists_norm_floorLowLowBandSourceTest_le_inputEnergy
  refine ⟨C, hC, ?_⟩
  intro T ν r s scale B floor charge detector testConstant aboveTestConstant b payment u₀ u p hu seeds e regs basePoint
    ret N extra active A hA S hS M η stop hν hr hrs hs hM hη hKM henergy J q hside hq
  let test := ret.receiverCellTestAt N extra active A hA S hS (false, 0, 0, 0)
  let st := ret.receiverSignedStage extra active A hA N S hS
  let U (i : CellLabel) (a b c : ℕ) := periodicTransitionCell ret.width st.core st.exterior st.coreMeasurable
    st.exteriorMeasurable i a b c
  let w (i : CellLabel) (a b c : ℕ) := (U i a b c).indicator (fun _ => (1 : ℂ))
  let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
  let G (v : ℕ → ℕ → ℕ → PacketTriple → ℂ) (t : ℝ) := periodicFloorLowLowSourceTest M test.shells
    N (ret.receiverSignedSection N) test.zeroNotMem test.mask test.maskMeasurable test.maskBound v (c t)
  let F (t : ℝ) := normalizedFourierSourceAt hu zero_lt_one 0 t
  let work (i : CellLabel) (t : ℝ) := (⟪G (w i) t, F t⟫_ℂ).re
  let bound := C * (M ^ 3 * Real.sqrt M) * η
  have hw (i : CellLabel) (a b c : ℕ) : Measurable (w i a b c) := measurable_const.indicator
    (measurableSet_periodicTransitionCell ret.width st.core st.exterior st.coreMeasurable st.exteriorMeasurable i a b c)
  have hw₁ (i : CellLabel) (a b c : ℕ) (z : PacketTriple) : ‖w i a b c z‖ ≤ 1 := by
    change ‖(U i a b c).indicator (fun _ => (1 : ℂ)) z‖ ≤ 1
    rw [Set.indicator_apply]; split <;> simp
  have hpoint (t : ℝ) (ht : t ∈ Icc r stop) :
      ν * (∑ i ∈ J, |work i t|) ≤ bound * dissipationDensity T ν 0 u t := by
    let σ (i : CellLabel) : ℝ := if 0 ≤ work i t then 1 else -1
    let w₁ (i : CellLabel) (a b c : ℕ) (z : PacketTriple) := (σ i : ℂ) * w i a b c z
    let W (a b c : ℕ) (z : PacketTriple) := ∑ i ∈ J, w₁ i a b c z
    have hσ (i : CellLabel) : |σ i| = 1 := by dsimp only [σ]; split <;> norm_num
    have hw₁' (i : CellLabel) (a b c : ℕ) (z : PacketTriple) : ‖w₁ i a b c z‖ ≤ 1 := by
      rw [show ‖w₁ i a b c z‖ = ‖(σ i : ℂ)‖ * ‖w i a b c z‖ from norm_mul _ _, Complex.norm_real,
        Real.norm_eq_abs, hσ i, one_mul]
      exact hw₁ i a b c z
    have hW (a b c : ℕ) : Measurable (W a b c) := by
      simpa only [W, Finset.sum_apply] using Finset.measurable_sum J (fun i _ => measurable_const.mul (hw i a b c))
    have hW₁ (a b c : ℕ) (z : PacketTriple) : ‖W a b c z‖ ≤ 1 := by
      classical
      by_cases hz : z ∈ ⋃ i ∈ J, U i a b c
      · obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp hz
        have hzero (j : CellLabel) (hj : j ∈ J) (hji : j ≠ i) : w₁ j a b c z = 0 := by
          have hn : z ∉ U j a b c := fun hzj =>
            hji (Prod.ext ((hside j hj).trans (hside i hi).symm) (hzj.2.symm.trans hzi.2))
          simp only [w₁, w, Set.indicator_of_notMem hn, mul_zero]
        rw [show W a b c z = w₁ i a b c z from Finset.sum_eq_single_of_mem i hi hzero]
        exact hw₁' i a b c z
      · have hzero (i : CellLabel) (hi : i ∈ J) : w₁ i a b c z = 0 := by
          have hn : z ∉ U i a b c := fun hzi => hz (mem_iUnion₂.mpr ⟨i, hi, hzi⟩)
          simp only [w₁, w, Set.indicator_of_notMem hn, mul_zero]
        simp only [W, Finset.sum_eq_zero hzero, norm_zero, zero_le_one]
    have hG : ‖G W t‖ ≤ bound := by
      dsimp only [G]
      rw [periodicFloorLowLowSourceTest_eq_bandSourceTest M ret.shells hKM test.shells N
          (ret.receiverSignedSection N) test.zeroNotMem test.mask test.maskMeasurable test.maskBound test.maskSupported W hW₁,
        periodicFloorLowLowBandSourceTest_eq_cutReceiver M ret.shells hKM test.shells N
          (ret.receiverSignedSection N) test.zeroNotMem test.mask test.maskMeasurable test.maskBound test.maskSupported W]
      have h := hsource M hM ret.shells test.shells N (ret.receiverSignedSection N) test.zeroNotMem test.sectionCovered
        test.mask test.maskMeasurable test.maskBound test.maskSupported W hW hW₁ (c t)
      have hcap := (test.floorReceiverEnergy_le_physical u t).trans (henergy t ht)
      exact h.trans (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hcap).trans_eq (Real.sqrt_sq hη.le)) (by positivity))
    have hreal : (⟪G W t, F t⟫_ℂ).re = ∑ i ∈ J, |work i t| := by
      have h := floorLowLowSourceTest_weighted_selectors (M := M) test J w σ
        (fun i _ => hw i) (fun i _ => hw₁ i) (fun i _ => (hσ i).le) (c t)
      change G W t = _ at h
      rw [h, sum_inner, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]
      change σ i * work i t = |work i t|
      dsimp only [σ]
      split_ifs with hi
      · rw [one_mul, abs_of_nonneg hi]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hi)]
    have ht' : t ∈ Ico 0 T := ⟨hr.trans ht.1, ht.2.trans_lt hs⟩
    have htime : physicalTime 1 0 t = t := by simp [physicalTime]
    have hνF : ν * ‖F t‖ = dissipationDensity T ν 0 u t := by
      dsimp only [F]
      rw [normalizedFourierSourceAt, dif_pos (show physicalTime 1 0 t ∈ Ico 0 T by rwa [htime]),
        norm_normalizedFourierSource _ _ zero_lt_one 0, inv_one, one_mul, htime,
        dissipationDensity_slice (hu.velocitySmooth.differentiableOn (by simp)) ht']
    rw [← hreal]
    exact (mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hG (norm_nonneg _)))) hν.le).trans_eq (by rw [mul_left_comm, hνF])
  have hF : ContinuousOn F (Icc r stop) := (hu.continuousOn_physicalPeriodicSource hs).mono (Icc_subset_Icc_left hr)
  have hwork (i : CellLabel) : ContinuousOn (work i) (Icc r stop) :=
    Complex.continuous_re.comp_continuousOn ((continuousOn_periodicFloorLowLowSourceTest M test.shells N
      (ret.receiverSignedSection N) test.zeroNotMem test.mask test.maskMeasurable test.maskBound (w i) (hw i) (hw₁ i) c
      (fun n => (hu.continuousOn_velocityFourierCoeff hs n).mono (Icc_subset_Icc_left hr))).inner hF)
  have hIabs (i : CellLabel) (_ : i ∈ J) : IntervalIntegrable (fun t => |work i t|) volume r stop :=
    ((hwork i).intervalIntegrable_of_Icc hrs).abs
  have hsumI : IntervalIntegrable (fun t => ∑ i ∈ J, |work i t|) volume r stop := by
    rw [show (fun t => ∑ i ∈ J, |work i t|) = ∑ i ∈ J, (fun t => |work i t|) from
      funext fun t => (Finset.sum_apply t J (fun i t => |work i t|)).symm]
    exact IntervalIntegrable.sum J hIabs
  have hdiss : IntervalIntegrable (dissipationDensity T ν 0 u) volume r stop :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hrs).mpr
      ((dissipationDensity_integrableOn hu.velocitySmooth hs 0).mono_set fun _ ht => ⟨hr.trans ht.1.le, ht.2⟩)
  change ν * (∑ i ∈ J, |∫ t in r..q i, work i t|) ≤ _
  calc
    _ ≤ ν * ∑ i ∈ J, ∫ t in r..stop, |work i t| := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) hν.le
      have hqi := hq i hi
      have habs : |∫ t in r..q i, work i t| ≤ ∫ t in r..q i, |work i t| := by
        simpa only [Real.norm_eq_abs] using (intervalIntegral.norm_integral_le_integral_norm (f := work i) hqi.1)
      exact habs.trans (intervalIntegral.integral_mono_interval le_rfl hqi.1 hqi.2
        (Filter.Eventually.of_forall fun t => abs_nonneg (work i t)) (hIabs i hi))
    _ = ∫ t in r..stop, ν * ∑ i ∈ J, |work i t| := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finset_sum hIabs]
    _ ≤ ∫ t in r..stop, bound * dissipationDensity T ν 0 u t :=
      intervalIntegral.integral_mono_on hrs (hsumI.const_mul ν) (hdiss.const_mul bound) hpoint
    _ = _ := by rw [intervalIntegral.integral_const_mul, dissipationMeasure_Ioc hu.velocitySmooth hν.le hr hrs hs 0]

#print axioms exists_sum_abs_widenedCell_floorLowLowWork_bound

end NavierStokes.RecurrentBlockBandExit.RegeneratedRetest
