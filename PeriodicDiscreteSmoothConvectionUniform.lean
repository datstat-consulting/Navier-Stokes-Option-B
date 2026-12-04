import PeriodicDiscreteUniformReconstruction
import PeriodicDiscreteWeightedConvectionCollar
import PeriodicAffineHighReceiverWork

open Set
open scoped ComplexConjugate

namespace NavierStokes

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize

set_option maxHeartbeats 5200000 in
/-- One finite ownership-grid list approximates the signed weighted work
    uniformly for bounded triples on the same padded Fourier section.
    The list can thus be fixed before choosing an observation time. -/
theorem exists_uniform_periodicDiscreteWeightedConvectionSelected (E : Finset WaveVector)
    (hE₀ : (0 : WaveVector) ∉ E) (p : Fin 3 → WaveVector → ℂ)
    (hp : ∀ i n, n ∉ E → p i n = 0) {H ε : ℝ} (hH : 0 ≤ H) (hε : 0 < ε) :
    ∃ S₀ : Finset GridPhase, ∀ S : Finset GridPhase, S₀ ⊆ S →
      ∀ c : Fin 3 → WaveVector → ComplexVelocity,
      let f (i : Fin 3) := periodicSolenoidalSectionSignal E hE₀ (c i)
      (∀ (i j : Fin 3), ‖f i j‖ ≤ H) →
      let v (i : Fin 3) (n : WaveVector) := p i n • lerayMode n (c i n)
      ‖periodicDiscreteWeightedConvectionSelected E p S S S f (fun _ _ _ => 1) -
        periodicConvectionWork E (v 0) (v 1) (v 2)‖ < ε := by
  classical
  let X := Fin 3 → ↥E → ComplexVelocity
  let mode (x : X) (i : Fin 3) (n : WaveVector) := if h : n ∈ E then p i n • x i ⟨n, h⟩ else 0
  let Q (x : X) := periodicRawConvectionWork E E (mode x 0) (mode x 1) (mode x 2)
  have hModeC (i : Fin 3) (n : WaveVector) : Continuous (fun x : X => mode x i n) := by
    by_cases hn : n ∈ E
    · simpa only [mode, dif_pos hn] using
        (continuous_const.smul ((continuous_apply (⟨n, hn⟩ : ↥E)).comp
          (continuous_apply i)) : Continuous (fun x : X => p i n • x i ⟨n, hn⟩))
    · simpa only [mode, dif_neg hn] using (continuous_const : Continuous (fun _ : X => (0 : ComplexVelocity)))
  have hQC : Continuous Q := by
    unfold Q periodicRawConvectionWork
    refine continuous_finset_sum _ fun q _ => continuous_finset_sum _ fun n _ => ?_
    apply Continuous.mul
    · apply continuous_const.mul
      unfold waveDot
      exact continuous_finset_sum _ fun i _ => continuous_const.mul ((continuous_apply i).comp (hModeC 0 n))
    · exact continuous_finset_sum _ fun i _ =>
        (continuous_star.comp ((continuous_apply i).comp (hModeC 2 q))).mul
          ((continuous_apply i).comp (hModeC 1 (q - n)))
  let B : Set X := Metric.closedBall 0 (4 * H + 4)
  have hBC : IsCompact B := isCompact_closedBall _ _
  obtain ⟨δ, hδ, hQ⟩ := Metric.uniformContinuousOn_iff.mp (hBC.uniformContinuousOn_of_continuous hQC.continuousOn) ε hε
  let η := min 1 (δ / 8) / (H + 1)
  have hη : 0 < η := div_pos (lt_min zero_lt_one (by positivity)) (by positivity)
  have hη₁ : η * H ≤ 1 := by
    have h := (div_mul_cancel₀ (min 1 (δ / 8)) (show H + 1 ≠ 0 by positivity)).le
    change η * (H + 1) ≤ _ at h
    linarith only [h, min_le_left (1 : ℝ) (δ / 8), hη.le]
  have hηδ : 4 * (η * H) < δ := by
    have h := (div_mul_cancel₀ (min 1 (δ / 8)) (show H + 1 ≠ 0 by positivity)).le
    change η * (H + 1) ≤ _ at h
    linarith only [h, min_le_right (1 : ℝ) (δ / 8), hη.le, hδ]
  obtain ⟨K, S₀, hK, _, hApprox⟩ := exists_periodicDiscretePartialSynthesis_uniform_on_fourierSection E hE₀ hη
  refine ⟨S₀, ?_⟩
  intro S hS c f hF v
  have hPartial (i j : Fin 3) : ‖periodicDiscretePartialSynthesis S (f i j) - f i j‖ ≤ η * H := by
    let w (n : WaveVector) := lerayMode n (c i n) j
    change ‖periodicDiscretePartialSynthesis S (periodicDiscreteFiniteSectionSignal E hE₀ w) -
      periodicDiscreteFiniteSectionSignal E hE₀ w‖ ≤ _
    rw [← periodicDiscretePartialSynthesis_filter_eq_on_fourierSection E hE₀ K hK S w]
    exact (hApprox S hS w).trans (mul_le_mul_of_nonneg_left (hF i j) hη.le)
  let x : X := fun i n => periodicDiscreteReconstructedModes S (f i) n
  let y : X := fun i n => lerayMode n (c i n)
  have hxy (i : Fin 3) (n : ↥E) : ‖x i n - y i n‖ ≤ 4 * (η * H) := by
    have h := norm_periodicDiscreteReconstructedModes_sub_le S (f i) (n : WaveVector)
      (mul_nonneg hη.le hH) (hPartial i)
    have hn (j : Fin 3) : UnitAddTorus.mFourierCoeff (f i j : PeriodicSignalL2) (n : WaveVector) =
        lerayMode (n : WaveVector) (c i n) j := by
      change UnitAddTorus.mFourierCoeff (periodicModeSynthesis E (fun l => lerayMode l (c i l) j)) n = _
      rw [mFourierCoeff_periodicModeSynthesis, if_pos n.prop]
    simp only [hn, lerayMode_idem] at h
    exact h
  have hy (i : Fin 3) (n : ↥E) : ‖y i n‖ ≤ 4 * H := by
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 4 * H)).mpr
    intro j
    have hEq : y i n j = UnitAddTorus.mFourierCoeff (f i j : PeriodicSignalL2) n := by
      change _ = UnitAddTorus.mFourierCoeff (periodicModeSynthesis E (fun l => lerayMode l (c i l) j)) n
      rw [mFourierCoeff_periodicModeSynthesis, if_pos n.prop]
    rw [hEq, mFourierCoeff_eq_inner_basis]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [UnitAddTorus.mFourierBasis.orthonormal.norm_eq_one (n : WaveVector), one_mul]
    exact (hF i j).trans (by linarith only [hH])
  have hyB : y ∈ B := by
    change dist y 0 ≤ _
    rw [dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun n => (hy i n).trans (by linarith)
  have hxB : x ∈ B := by
    change dist x 0 ≤ _
    rw [dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro n
    calc
      _ ≤ ‖x i n - y i n‖ + ‖y i n‖ := by
        simpa only [sub_add_cancel] using norm_add_le (x i n - y i n) (y i n)
      _ ≤ 4 * (η * H) + 4 * H := add_le_add (hxy i n) (hy i n)
      _ ≤ _ := by linarith only [hη₁]
  have hxyd : dist x y < δ := by
    rw [dist_eq_norm]
    apply lt_of_le_of_lt _ hηδ
    exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun n => hxy i n
  have hQx (i : Fin 3) (n : WaveVector) : mode x i n = p i n • periodicDiscreteReconstructedModes S (f i) n := by
    by_cases hn : n ∈ E <;> simp [mode, hn, x, hp]
  have hQy (i : Fin 3) (n : WaveVector) : mode y i n = v i n := by
    by_cases hn : n ∈ E <;> simp [mode, hn, y, v, hp]
  have hWork (C : Fin 3 → WaveVector → ComplexVelocity) (hSol : ∀ n, waveDot n (C 2 n) = 0) :
      periodicRawConvectionWork E E (fun n => p 0 n • C 0 n) (fun n => p 1 n • C 1 n)
        (fun n => p 2 n • C 2 n) = periodicConvectionWork E (fun n => p 0 n • C 0 n)
          (fun n => p 1 n • C 1 n) (fun n => p 2 n • C 2 n) := by
    symm
    exact inner_periodicModeSynthesis_projectedConvection_eq_sum E E _ _ _
      (fun n hn => by rw [hp 0 n hn, zero_smul]) (fun n _ => by rw [waveDot_smul, hSol n, mul_zero])
  have hxQ : Q x = periodicDiscreteWeightedConvectionSelected E p S S S f (fun _ _ _ => 1) := by
    rw [periodicDiscreteWeightedConvectionSelected_one E p (hp 0)]
    unfold Q
    rw [funext (hQx 0), funext (hQx 1), funext (hQx 2)]
    exact hWork (fun i => periodicDiscreteReconstructedModes S (f i)) fun n =>
      waveDot_periodicDiscreteReconstructedModes S (f 2) n
  have hyQ : Q y = periodicConvectionWork E (v 0) (v 1) (v 2) := by
    unfold Q
    rw [funext (hQy 0), funext (hQy 1), funext (hQy 2)]
    exact hWork (fun i n => lerayMode n (c i n)) fun n => waveDot_lerayMode _ _
  have h := hQ x hxB y hyB hxyd
  rwa [dist_eq_norm, hxQ, hyQ] at h

end NavierStokes
