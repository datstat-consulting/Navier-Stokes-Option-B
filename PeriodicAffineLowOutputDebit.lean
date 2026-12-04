import PeriodicAffineOwnedProjectedAdjointPressureTime
import PeriodicAffineHighReceiverEnergy

open MeasureTheory Set
open scoped Classical

namespace NavierStokes

/-- Apply a fixed output multiplier to the projected affine receiver. -/
noncomputable def affineRetainedWeightedOutputReceiver (E : Finset WaveVector) (w : WaveVector → ℂ)
    (v : WaveVector → ComplexVelocity) (q : WaveVector) : ComplexVelocity :=
  if q ∈ E then w q • lerayMode q (v q) else 0

theorem affineRetainedWeightedOutputReceiver_eq_smul_of_supported
    (E : Finset WaveVector) (w : WaveVector → ℂ) (v : WaveVector → ComplexVelocity)
    (hw : ∀ q ∉ E, w q = 0) :
    affineRetainedWeightedOutputReceiver E w v = fun q => w q • lerayMode q (v q) := by
  funext q
  by_cases hq : q ∈ E <;> simp [affineRetainedWeightedOutputReceiver, hq, hw q]

/-- The low-frequency part of the actual projected affine receiver. -/
noncomputable def affineRetainedLowOutputReceiver (E : Finset WaveVector) (P : ℝ)
    (v : WaveVector → ComplexVelocity) (q : WaveVector) : ComplexVelocity :=
  if q ∈ E ∧ frequencyMagnitude q ≤ P then lerayMode q (v q) else 0

private theorem sq_norm_complexVelocity_le_sum (v : ComplexVelocity) :
    ‖v‖ ^ 2 ≤ ∑ i : Fin 3, ‖v i‖ ^ 2 := by
  have hnonneg : 0 ≤ ∑ i : Fin 3, ‖v i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnorm : ‖v‖ ≤ Real.sqrt (∑ i : Fin 3, ‖v i‖ ^ 2) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i =>
      (Real.le_sqrt (norm_nonneg _) hnonneg).mpr
        (Finset.single_le_sum (fun j _ => sq_nonneg ‖v j‖) (Finset.mem_univ i))
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (Real.sq_sqrt hnonneg)

private theorem sqrt_inputEnergy_le_of_retainedModes
    {M : ℝ} (hM : 0 < M) (D K E : Finset WaveVector)
    (hDK : D ⊆ K) (hKE : K ⊆ E)
    (hfloor : ∀ n ∈ K, M ≤ frequencyMagnitude n) (c : WaveVector → ComplexVelocity) :
    Real.sqrt (∑ n ∈ E, ‖if n ∈ D then c n else 0‖ ^ 2) ≤
      M⁻¹ * Real.sqrt (∑ n ∈ K, ∑ i : Fin 3, (frequencyMagnitude n * ‖c n i‖) ^ 2) := by
  let X := ∑ n ∈ E, ‖if n ∈ D then c n else 0‖ ^ 2
  let Y (n : WaveVector) := ∑ i : Fin 3, (frequencyMagnitude n * ‖c n i‖) ^ 2
  let G := ∑ n ∈ K, Y n
  have hNotMem (n : WaveVector) (_ : n ∈ E) (hn : n ∉ D) :
      ‖if n ∈ D then c n else 0‖ ^ 2 = 0 := by simp [hn]
  have hX : X = ∑ n ∈ D, ‖c n‖ ^ 2 := by
    dsimp only [X]
    rw [← Finset.sum_subset (hDK.trans hKE) hNotMem]
    exact Finset.sum_congr rfl fun n hn => by rw [if_pos hn]
  have hmul : M ^ 2 * X ≤ G := by
    rw [hX, Finset.mul_sum]
    calc
      _ ≤ ∑ n ∈ D, Y n := by
        apply Finset.sum_le_sum
        intro n hn
        calc
          _ ≤ frequencyMagnitude n ^ 2 * ‖c n‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hM.le (hfloor n (hDK hn)) 2) (sq_nonneg _)
          _ ≤ Y n := by
            simp only [Y, mul_pow, ← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (sq_norm_complexVelocity_le_sum (c n)) (sq_nonneg _)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hDK (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hXsq : X ≤ M⁻¹ ^ 2 * G := by
    rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_pos hM), mul_comm]
    exact hmul
  exact (Real.sqrt_le_sqrt hXsq).trans_eq
    (by rw [Real.sqrt_mul (sq_nonneg M⁻¹), Real.sqrt_sq (inv_nonneg.mpr hM.le)])

set_option maxHeartbeats 4300000 in
/-- Low outputs spend two inverse powers of the retained input floor.
    The receiver energy remains that of the same compact affine cell. -/
theorem norm_retained_affineWeightedLowOutput_work_le
    {M R P scale : ℝ} (hM : 0 < M) (hP : 1 ≤ P) (hscale : 0 < scale)
    (e : Space ≃L[ℝ] Space) (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (center corner : Space) {θ : Space → Space} (hθ : Continuous θ)
    (hCell : tsupport θ ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (hKE : affineRetainedInputModes M R ⊆ E)
    (S : Set WaveVector) (c : WaveVector → ComplexVelocity) (w : WaveVector → ℂ)
    (hw₁ : ∀ q, ‖w q‖ ≤ 1) (hw₀ : ∀ q, P < frequencyMagnitude q → w q = 0) :
    let K := affineRetainedInputModes M R
    let N := K.filter (fun n => n ∈ S)
    let a (n : WaveVector) := if n ∈ N then c n else 0
    let b (n : WaveVector) := if n ∈ K then c n else 0
    let v := affineHighOutputReceiver scale e center θ
    let G := ∑ n ∈ K, ∑ i : Fin 3, (frequencyMagnitude n * ‖c n i‖) ^ 2
    ‖periodicConvectionWork E a b (affineRetainedWeightedOutputReceiver E w v)‖ ≤
      (36 * P * Real.sqrt ((5 * P) ^ 3) * M⁻¹ ^ 2) * G *
        Real.sqrt (scale⁻¹ ^ 3 * ∑ i : Fin 3, ∫ y, |e (θ y) i| ^ 2) := by
  intro K N a b v G
  let vLow := affineRetainedWeightedOutputReceiver E w v
  let V := Real.sqrt (scale⁻¹ ^ 3 * ∑ i : Fin 3, ∫ y, |e (θ y) i| ^ 2)
  have hNK : N ⊆ K := Finset.filter_subset _ _
  have hFloor (n : WaveVector) (hn : n ∈ K) : M ≤ frequencyMagnitude n :=
    (Finset.mem_filter.mp hn).2.1.le
  have hA : Real.sqrt (∑ n ∈ E, ‖a n‖ ^ 2) ≤ M⁻¹ * Real.sqrt G :=
    sqrt_inputEnergy_le_of_retainedModes hM N K E hNK hKE hFloor c
  have hB : Real.sqrt (∑ n ∈ E, ‖b n‖ ^ 2) ≤ M⁻¹ * Real.sqrt G :=
    sqrt_inputEnergy_le_of_retainedModes hM K K E (fun _ h => h) hKE hFloor c
  have hV : Real.sqrt (∑ n ∈ E, ‖vLow n‖ ^ 2) ≤ V := by
    apply Real.sqrt_le_sqrt
    calc
      _ ≤ ∑ n ∈ E, ∑ i : Fin 3, ‖lerayMode n (v n) i‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro n hn
        simp only [vLow, affineRetainedWeightedOutputReceiver, if_pos hn, norm_smul]
        exact (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (mul_le_of_le_one_left (norm_nonneg _) (hw₁ n)) 2).trans
          (sq_norm_complexVelocity_le_sum (lerayMode n (v n)))
      _ = ∑ i : Fin 3, ‖periodicSolenoidalSectionSignal E hE₀ v i‖ ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => (norm_sq_periodicModeSynthesis E (fun n => lerayMode n (v n) i)).symm
      _ ≤ _ := sum_sq_norm_periodicSolenoidalSectionSignal_affineHighOutputReceiver_le E hE₀
        hscale e hdet center corner hθ hCell
  have ha (n : WaveVector) (hn : n ∉ E) : a n = 0 := if_neg (fun hm => hn (hKE (hNK hm)))
  have hb (n : WaveVector) (hn : n ∉ E) : b n = 0 := if_neg (fun hm => hn (hKE hm))
  have hv (n : WaveVector) (hn : P < frequencyMagnitude n) : vLow n = 0 := by
    by_cases he : n ∈ E <;> simp [vLow, affineRetainedWeightedOutputReceiver, he, hw₀ n hn]
  have hG : 0 ≤ G := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hMul : Real.sqrt (∑ n ∈ E, ‖a n‖ ^ 2) * Real.sqrt (∑ n ∈ E, ‖b n‖ ^ 2) ≤ M⁻¹ ^ 2 * G := by
    refine (mul_le_mul hA hB (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_
    rw [← pow_two, mul_pow, Real.sq_sqrt hG]
  exact (norm_periodicConvectionWork_le_of_low_receiver E hP a b vLow ha hb hv).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul hMul hV (Real.sqrt_nonneg _) (by positivity))
      (by positivity : 0 ≤ 36 * P * Real.sqrt ((5 * P) ^ 3))).trans_eq (by ring))

set_option maxHeartbeats 4000000 in
/-- The sharp low-output restriction is the indicator-multiplier case
    of the weighted low-output debit. -/
theorem norm_retained_affineLowOutput_work_le
    {M R P scale : ℝ} (hM : 0 < M) (hP : 1 ≤ P) (hscale : 0 < scale)
    (e : Space ≃L[ℝ] Space) (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (center corner : Space) {θ : Space → Space} (hθ : Continuous θ)
    (hCell : tsupport θ ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    (S : Set WaveVector) (c : WaveVector → ComplexVelocity) :
    let K := affineRetainedInputModes M R
    let N := K.filter (fun n => n ∈ S)
    let E := affineRetainedConvectionModes M R
    let a (n : WaveVector) := if n ∈ N then c n else 0
    let b (n : WaveVector) := if n ∈ K then c n else 0
    let v := affineHighOutputReceiver scale e center θ
    let G := ∑ n ∈ K, ∑ i : Fin 3, (frequencyMagnitude n * ‖c n i‖) ^ 2
    ‖periodicConvectionWork E a b (affineRetainedLowOutputReceiver E P v)‖ ≤
      (36 * P * Real.sqrt ((5 * P) ^ 3) * M⁻¹ ^ 2) * G *
        Real.sqrt (scale⁻¹ ^ 3 * ∑ i : Fin 3, ∫ y, |e (θ y) i| ^ 2) := by
  intro K N E a b v G
  let w (q : WaveVector) : ℂ := if frequencyMagnitude q ≤ P then 1 else 0
  have hw₁ (q : WaveVector) : ‖w q‖ ≤ 1 := by
    by_cases hq : frequencyMagnitude q ≤ P <;> simp [w, hq]
  have hw₀ (q : WaveVector) (hq : P < frequencyMagnitude q) : w q = 0 := if_neg hq.not_ge
  have hEq : affineRetainedWeightedOutputReceiver E w v = affineRetainedLowOutputReceiver E P v := by
    funext q
    by_cases hq : q ∈ E <;> by_cases hp : frequencyMagnitude q ≤ P <;>
      simp [affineRetainedWeightedOutputReceiver, affineRetainedLowOutputReceiver, w, hq, hp]
  have h := norm_retained_affineWeightedLowOutput_work_le (R := R) hM hP hscale e hdet center corner hθ hCell
    E (zero_notMem_affineRetainedConvectionModes hM.le)
    (affineRetainedInputModes_subset_convectionModes M R) S c w hw₁ hw₀
  change ‖periodicConvectionWork E a b (affineRetainedWeightedOutputReceiver E w v)‖ ≤ _ at h
  simpa only [hEq] using h

#print axioms norm_retained_affineWeightedLowOutput_work_le
#print axioms norm_retained_affineLowOutput_work_le

end NavierStokes
