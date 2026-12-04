import PeriodicLowSecondConvection
import PeriodicAffineWeightedReceiverEnergy
import PeriodicAffineLowOutputDebitTime

open Filter MeasureTheory Set
open scoped Classical ENNReal

namespace NavierStokes

private theorem periodicSolenoidalSectionSignal_coeff_eq_zero
    (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (a : WaveVector → ComplexVelocity)
    (i : Fin 3) (n : WaveVector) (hn : a n = 0) :
    UnitAddTorus.mFourierCoeff (periodicSolenoidalSectionSignal E hE₀ a i : PeriodicSignalL2) n = 0 := by
  change UnitAddTorus.mFourierCoeff (periodicModeSynthesis E (fun q => lerayMode q (a q) i)) n = 0
  rw [mFourierCoeff_periodicModeSynthesis]
  by_cases h : n ∈ E <;> simp [h, hn]

private theorem SolvesOn.norm_weightedSolenoidalSection_le_initial {T ν t : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (ht : t ∈ Ico 0 T) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (w : WaveVector → ℂ) (hw : ∀ n ∈ E, ‖w n‖ ≤ 1) (i : Fin 3) :
    let c (n : WaveVector) := if n ∈ E then w n • velocityFourierCoeff (fun x => u (x, t)) n else 0
    ‖periodicSolenoidalSectionSignal E hE₀ c i‖ ≤ Real.sqrt (cellEnergy 0 u₀) := by
  intro c
  let b (n : WaveVector) := if n ∈ E then velocityFourierCoeff (fun x => u (x, t)) n else 0
  refine le_trans ?_ (hu.norm_cutSolenoidalSection_le_initial hν ht E E hE₀ Finset.Subset.rfl i)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  change ‖periodicModeSynthesis E (fun n => lerayMode n (c n) i)‖ ^ 2 ≤
    ‖periodicModeSynthesis E (fun n => lerayMode n (b n) i)‖ ^ 2
  rw [norm_sq_periodicModeSynthesis, norm_sq_periodicModeSynthesis]
  apply Finset.sum_le_sum
  intro n hn
  have hEq : lerayMode n (c n) = w n • lerayMode n (b n) := by
    simp only [c, b, if_pos hn]
    exact map_smul (periodicLerayModeLinear n) _ _
  rw [hEq, Pi.smul_apply, norm_smul]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (hw n hn)) 2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- The differentiated low slot contributes its own `M^(5/2)` factor. The
    affine receiver contributes the square root of the physical chart volume. -/
theorem exists_norm_affineReceiver_lowSecondWork_le :
    ∃ C ≥ (0 : ℝ), ∀ {T ν t scale M B : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure},
      ∀ (hu : SolvesOn (before T) ν u₀ u p), 0 ≤ ν → t ∈ Ico 0 T → 0 < scale → 0 ≤ M → 0 ≤ B →
      ∀ (e : Space ≃L[ℝ] Space), LinearMap.det e.toLinearEquiv.toLinearMap = 1 →
      ∀ (center corner : Space) (ψ : Space → Space), Continuous ψ →
      tsupport ψ ⊆ affinePosition scale center e ⁻¹'
        {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)} →
      Real.sqrt (∑ i : Fin 3, ∫ y, |e (ψ y) i| ^ 2) ≤ B →
      ∀ (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (w : Fin 3 → WaveVector → ℂ),
      (∀ i, ∀ n ∈ E, ‖w i n‖ ≤ 1) →
      (∀ n ∈ E, frequencyMagnitude n ≤ M → w 0 n = 0 ∧ w 2 n = 0) →
      (∀ n ∈ E, M < frequencyMagnitude n → w 1 n = 0) →
      let a (i : Fin 3) (n : WaveVector) :=
        if n ∈ E then w i n • velocityFourierCoeff (fun x => u (x, t)) n else 0
      let v := affineRetainedWeightedOutputReceiver E (w 2) (affineHighOutputReceiver scale e center ψ)
      ‖periodicConvectionWork E (a 0) (a 1) v‖ ≤
        C * (M ^ 2 * Real.sqrt M) * Real.sqrt (scale⁻¹ ^ 3) * cellEnergy 0 u₀ * B := by
  obtain ⟨C, hC, hbound⟩ := norm_periodicDyadicConvectionAnalysisSum_low_second_regional
  refine ⟨C, hC, ?_⟩
  intro T ν t scale M B u₀ u p hu hν ht hscale hM hB e hdet center corner ψ hψ hcell henergy E hE₀ w
    hw hhigh hlow a v
  let c : Fin 3 → WaveVector → ComplexVelocity := ![a 0, a 1, v]
  let f (i : Fin 3) := periodicSolenoidalSectionSignal E hE₀ (c i)
  let L := Real.sqrt (cellEnergy 0 u₀)
  let R := Real.sqrt (scale⁻¹ ^ 3) * B
  let budget : Fin 3 → ℝ := ![L, L, R]
  have hc₀ : ∀ i n, n ∉ E → c i n = 0 := by
    intro i n hn
    fin_cases i <;> simp [c, a, v, affineRetainedWeightedOutputReceiver, hn]
  have hsol (i : Fin 3) (n : WaveVector) : waveDot n (c i n) = 0 := by
    have hcoef := velocityFourierCoeff_solenoidal (hu.smoothPeriodicSolenoidal_slice ht) n
    by_cases hn : n ∈ E
    · fin_cases i <;> simp [c, a, v, affineRetainedWeightedOutputReceiver, hn, waveDot_smul, hcoef]
    · rw [hc₀ i n hn]
      simp [waveDot]
  have hfirst (i : Fin 3) (n : WaveVector) (hn : frequencyMagnitude n ≤ M) :
      UnitAddTorus.mFourierCoeff (f 0 i : PeriodicSignalL2) n = 0 := by
    apply periodicSolenoidalSectionSignal_coeff_eq_zero
    by_cases h : n ∈ E
    · simp [c, a, h, (hhigh n h hn).1]
    · exact hc₀ 0 n h
  have hsecond (i : Fin 3) (n : WaveVector) (hn : M < frequencyMagnitude n) :
      UnitAddTorus.mFourierCoeff (f 1 i : PeriodicSignalL2) n = 0 := by
    apply periodicSolenoidalSectionSignal_coeff_eq_zero
    by_cases h : n ∈ E
    · simp [c, a, h, hlow n h hn]
    · exact hc₀ 1 n h
  have hreceiver (i : Fin 3) (n : WaveVector) (hn : frequencyMagnitude n ≤ M) :
      UnitAddTorus.mFourierCoeff (f 2 i : PeriodicSignalL2) n = 0 := by
    apply periodicSolenoidalSectionSignal_coeff_eq_zero
    by_cases h : n ∈ E
    · simp [c, v, affineRetainedWeightedOutputReceiver, h, (hhigh n h hn).2]
    · exact hc₀ 2 n h
  have hv (i : Fin 3) : f 2 i = periodicSolenoidalSectionSignal E hE₀
      (fun n => w 2 n • affineHighOutputReceiver scale e center ψ n) i := by
    apply Subtype.ext
    change periodicModeSynthesis E (fun n => lerayMode n (v n) i) =
      periodicModeSynthesis E (fun n => lerayMode n (w 2 n • affineHighOutputReceiver scale e center ψ n) i)
    unfold periodicModeSynthesis
    apply Finset.sum_congr rfl
    intro n hn
    simp only [v, affineRetainedWeightedOutputReceiver, if_pos hn]
    rw [lerayMode_of_solenoidal (by simp [waveDot_smul])]
    rw [show lerayMode n (w 2 n • affineHighOutputReceiver scale e center ψ n) =
        w 2 n • lerayMode n (affineHighOutputReceiver scale e center ψ n) from
      map_smul (periodicLerayModeLinear n) _ _]
  have hR₀ : 0 ≤ R := mul_nonneg (Real.sqrt_nonneg _) hB
  have hvNorm (i : Fin 3) : ‖f 2 i‖ ≤ R := by
    have hsum := sum_sq_norm_weighted_affineOutputSignal_le E hE₀ hscale e hdet center corner hψ hcell
      (w 2) (hw 2)
    apply le_of_sq_le_sq _ hR₀
    rw [hv, show R ^ 2 = (scale⁻¹ ^ 3) * B ^ 2 from by
      dsimp only [R]; rw [mul_pow, Real.sq_sqrt (by positivity)]]
    refine (Finset.single_le_sum (fun j _ => sq_nonneg (‖periodicSolenoidalSectionSignal E hE₀
      (fun n => w 2 n • affineHighOutputReceiver scale e center ψ n) j‖)) (Finset.mem_univ i)).trans
      (hsum.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    exact (Real.sqrt_le_iff.mp henergy).2
  have hbudget₀ (i : Fin 3) : 0 ≤ budget i := by
    fin_cases i <;> first | exact Real.sqrt_nonneg _ | exact hR₀
  have hnorm (i j : Fin 3) : ‖f i j‖ ≤ budget i := by
    fin_cases i
    · exact hu.norm_weightedSolenoidalSection_le_initial hν ht E hE₀ (w 0) (hw 0) j
    · exact hu.norm_weightedSolenoidalSection_le_initial hν ht E hE₀ (w 1) (hw 1) j
    · exact hvNorm j
  obtain ⟨J, hJ⟩ := exists_periodicConvectionAnalysisSum_eq_work E hE₀
  have hwork := hJ c hc₀ hsol
  have hvec : ![f 0, f 1, f 2] = f := by funext i; fin_cases i <;> rfl
  have hpower (i j : Fin 3) : periodicDyadicCoefficientPower 0 univ
      (periodicDyadicGaussianIsometry (![f 0, f 1, f 2] i j)) ≤ ENNReal.ofReal (budget i ^ 2) := by
    rw [hvec, periodicDyadicCoefficientPower_zero_univ]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hnorm i j) 2)
  have h := hbound J hM (f 0) (f 1) (f 2) hfirst hsecond hreceiver (fun _ => univ) (fun _ => MeasurableSet.univ)
    (fun _ _ _ _ => 1) (fun _ _ _ _ => by simp)
    (fun _ _ _ _ _ => ⟨mem_univ _, mem_univ _, mem_univ _⟩) budget hbudget₀ hpower
  rw [hvec, ← hwork] at h
  change ‖periodicConvectionWork E (a 0) (a 1) v‖ ≤ C * (M ^ 2 * Real.sqrt M) * L * L * R at h
  refine h.trans_eq ?_
  calc
    _ = C * (M ^ 2 * Real.sqrt M) * Real.sqrt (scale⁻¹ ^ 3) * L ^ 2 * B := by dsimp only [R]; ring
    _ = _ := by rw [show L ^ 2 = cellEnergy 0 u₀ from Real.sq_sqrt (cellEnergy_nonneg 0 u₀)]

end NavierStokes
