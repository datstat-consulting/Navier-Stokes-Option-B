import PeriodicAffineSmoothInputTransposition
import PeriodicAffineHighReceiverPressure

open Filter MeasureTheory Set
open scoped Classical ContDiff InnerProductSpace

namespace NavierStokes

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6900000 in
/-- Transposing the output multiplier to the affine receiver gives the
    signed raw convection work on the same finite output section. -/
theorem SolvesOn.inner_smoothInputGate_affineHighSource_eq_outputGated_rawWork
    {T ν t scale floor M R : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ht : t ∈ Ico 0 T)
    {e : Space ≃L[ℝ] Space} {center : Space} {θ : Space → Space}
    (hθ : ContDiff ℝ 1 θ) (hθc : HasCompactSupport θ) {g : PhysicalPeriodicSource}
    (hG : AffineHighDerivativeSourceBundle scale e center θ {n | floor < frequencyMagnitude n} g)
    (w : WaveVector → ℝ) (hw : ∀ n, w n ∈ Icc (0 : ℝ) 1) (hM : 0 < M) (hfloor : floor ≤ M)
    (hSupport : ∀ n, w n ≠ 0 → M < frequencyMagnitude n ∧ frequencyMagnitude n < 4 * R)
    (b : WaveVector → ℝ) (hb : ∀ q, b q ∈ Icc (0 : ℝ) 1)
    (E : Finset WaveVector) :
    let D := affineRetainedInputModes M (4 * R)
    (∀ n ∈ D, ∀ m ∈ D, n + m ≠ 0 → n + m ∈ E) →
    let c (n : WaveVector) := (w n : ℂ) • velocityFourierCoeff (fun x => u (x, t)) n
    let v (q : WaveVector) := (b q : ℂ) • affineHighOutputReceiver scale e center θ q
    let gRet := physicalSourceRealMultiplier (retainedInputPairWeight w) (retainedInputPairWeight_mem_Icc hw) g
    ⟪physicalSourceOutputRealMultiplier b hb gRet, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ =
      -periodicRawConvectionWork E D c c v := by
  intro D hSum c v gRet
  let B := D.product (Finset.univ : Finset (Fin 3))
  let J := B.product B
  let H (j i : Fin 3) := affineHighDerivativeKernel scale e center θ univ j i
  let F (j i : Fin 3) (n m : WaveVector) :=
    -(frequencyUnit * ((n + m) j : ℂ) * c n j) * (star (v (n + m) i) * c m i)
  have hOff (n : WaveVector) (hn : n ∉ D) : c n = 0 := by
    have hzero : w n = 0 := by
      by_contra h
      exact hn ((mem_affineRetainedInputModes hM.le).mpr (hSupport n h))
    simp [c, hzero]
  have hCut : (fun n => if n ∈ D then c n else 0) = c := by
    funext n
    by_cases hn : n ∈ D <;> simp [hn, hOff]
  have hRaw := periodicRawConvectionWork_eq_sum_input_pairs hSum c c v
  rw [hCut] at hRaw
  have hComp (j i : Fin 3) :
      (∑ z ∈ J, (b (z.1.1 + z.2.1) : ℂ) * (c z.1.1 z.1.2 * c z.2.1 z.2.2 * H j i z)) =
        ∑ n ∈ D, ∑ m ∈ D, F j i n m := by
    let term (z : PeriodicSourceIndex) :=
      (b (z.1.1 + z.2.1) : ℂ) * (c z.1.1 z.1.2 * c z.2.1 z.2.2 * H j i z)
    change (∑ z ∈ J, term z) = _
    have hJ : (∑ z ∈ J, term z) = ∑ x ∈ B, ∑ y ∈ B, term (x, y) :=
      Finset.sum_product B B term
    have hB (f : WaveVector × Fin 3 → ℂ) :
        (∑ z ∈ B, f z) = ∑ n ∈ D, ∑ i' : Fin 3, f (n, i') :=
      Finset.sum_product D Finset.univ f
    rw [hJ, hB]
    simp_rw [hB]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_comm (s := Finset.univ) (t := D)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp only [term, H, affineHighDerivativeKernel, Set.indicator_apply, Set.mem_setOf_eq, Set.mem_univ,
          true_and, and_self, if_true]
        rw [affineScalarFourierTest_affineHighDerivativeProfile_eq_receiver scale e center hθ hθc]
        dsimp only [F]
        simp only [v, Pi.smul_apply, smul_eq_mul, star_mul, Complex.star_def, Complex.conj_ofReal]
        ring
      · intro i' _ hi
        simp [term, H, affineHighDerivativeKernel, Set.indicator_apply, hi]
      · simp
    · intro j' _ hj
      apply Finset.sum_eq_zero
      intro i' _
      simp [term, H, affineHighDerivativeKernel, Set.indicator_apply, hj]
    · simp
  have hPair := hu.inner_smoothInputGate_affineHighSource_eq_outputGated_mode_work
    ht hG w hw hM hfloor hSupport b hb
  change ⟪physicalSourceOutputRealMultiplier b hb gRet, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ =
    ∑ ji : Fin 3 × Fin 3, ∑ z ∈ J, (b (z.1.1 + z.2.1) : ℂ) *
      (c z.1.1 z.1.2 * c z.2.1 z.2.2 * H ji.1 ji.2 z) at hPair
  rw [hPair, Fintype.sum_prod_type, hRaw]
  calc
    _ = ∑ j : Fin 3, ∑ i : Fin 3, ∑ n ∈ D, ∑ m ∈ D, F j i n m := by simp only [hComp]
    _ = ∑ j : Fin 3, ∑ n ∈ D, ∑ m ∈ D, ∑ i : Fin 3, F j i n m := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ n ∈ D, ∑ m ∈ D, ∑ j : Fin 3, ∑ i : Fin 3, F j i n m := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
      let X (j : Fin 3) := frequencyUnit * ((n + m) j : ℂ) * c n j
      let Y (i : Fin 3) := star (v (n + m) i) * c m i
      have hX : (∑ j, X j) = frequencyUnit * waveDot (n + m) (c n) := by
        rw [waveDot, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
      change (∑ j : Fin 3, ∑ i : Fin 3, -X j * Y i) =
        -((frequencyUnit * waveDot (n + m) (c n)) * (∑ i : Fin 3, Y i))
      calc
        _ = (∑ j : Fin 3, -X j) * (∑ i : Fin 3, Y i) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
        _ = _ := by rw [Finset.sum_neg_distrib, hX, neg_mul]

/-- The smooth-input transposition has the signed convection pairing
    against the original affine receiver, on every output section
    containing the true sum modes. -/
theorem SolvesOn.inner_smoothInputGate_affineHighSource_eq_gated_rawWork
    {T ν t scale floor M R : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ht : t ∈ Ico 0 T)
    {e : Space ≃L[ℝ] Space} {center : Space} {θ : Space → Space}
    (hθ : ContDiff ℝ 1 θ) (hθc : HasCompactSupport θ) {g : PhysicalPeriodicSource}
    (hG : AffineHighDerivativeSourceBundle scale e center θ {n | floor < frequencyMagnitude n} g)
    (w : WaveVector → ℝ) (hw : ∀ n, w n ∈ Icc (0 : ℝ) 1) (hM : 0 < M) (hfloor : floor ≤ M)
    (hSupport : ∀ n, w n ≠ 0 → M < frequencyMagnitude n ∧ frequencyMagnitude n < 4 * R)
    (E : Finset WaveVector) :
    let D := affineRetainedInputModes M (4 * R)
    (∀ n ∈ D, ∀ m ∈ D, n + m ≠ 0 → n + m ∈ E) →
    let c (n : WaveVector) := (w n : ℂ) • velocityFourierCoeff (fun x => u (x, t)) n
    let v := affineHighOutputReceiver scale e center θ
    let gRet := physicalSourceRealMultiplier (retainedInputPairWeight w) (retainedInputPairWeight_mem_Icc hw) g
    ⟪gRet, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ = -periodicRawConvectionWork E D c c v := by
  simpa only [physicalSourceOutputRealMultiplier_one, Complex.ofReal_one, one_smul] using
    hu.inner_smoothInputGate_affineHighSource_eq_outputGated_rawWork ht hθ hθc hG w hw hM hfloor hSupport
      (fun _ => 1) (fun _ => right_mem_Icc.mpr zero_le_one) E

/-- The selected pressure with both smooth input gates cancels the exact
    longitudinal output of that same gated source. -/
theorem SolvesOn.inner_smoothInputGate_affineHighSource_add_pressure_eq_projectedWork
    {T ν t scale floor M R : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ht : t ∈ Ico 0 T)
    {e : Space ≃L[ℝ] Space} {center : Space} {θ : Space → Space}
    (hθ : ContDiff ℝ 1 θ) (hθc : HasCompactSupport θ) {g : PhysicalPeriodicSource}
    (hG : AffineHighDerivativeSourceBundle scale e center θ {n | floor < frequencyMagnitude n} g)
    (w : WaveVector → ℝ) (hw : ∀ n, w n ∈ Icc (0 : ℝ) 1) (hM : 0 < M) (hfloor : floor ≤ M)
    (hSupport : ∀ n, w n ≠ 0 → M < frequencyMagnitude n ∧ frequencyMagnitude n < 4 * R)
    (E : Finset WaveVector) :
    let D := affineRetainedInputModes M (4 * R)
    (∀ n ∈ D, ∀ m ∈ D, n + m ≠ 0 → n + m ∈ E) →
    let c (n : WaveVector) := (w n : ℂ) • velocityFourierCoeff (fun x => u (x, t)) n
    let v := affineHighOutputReceiver scale e center θ
    let vP (q : WaveVector) := if q ∈ E then lerayMode q (v q) else 0
    let gRet := physicalSourceRealMultiplier (retainedInputPairWeight w) (retainedInputPairWeight_mem_Icc hw) g
    let pressure := (↑(scale⁻¹ ^ 2) : ℂ) * (∑ q ∈ E, periodicSelectedPressureCoeff D c c q *
      affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center
        (fun y => (spatialDivergence θ y : ℂ)) q)
    ⟪gRet, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ + pressure = -periodicConvectionWork E c c vP := by
  intro D hSum c v vP gRet pressure
  have hRaw : ⟪gRet, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ = -periodicRawConvectionWork E D c c v :=
    hu.inner_smoothInputGate_affineHighSource_eq_gated_rawWork ht hθ hθc hG w hw hM hfloor hSupport E hSum
  have hOff (n : WaveVector) (hn : n ∉ D) : c n = 0 := by
    have hzero : w n = 0 := by
      by_contra h
      exact hn ((mem_affineRetainedInputModes hM.le).mpr (hSupport n h))
    simp [c, hzero]
  let vL (q : WaveVector) := (waveDot q (v q) / (waveLengthSq q : ℂ)) • complexWave q
  have hSplit : periodicRawConvectionWork E D c c v =
      periodicConvectionWork E c c vP + periodicRawConvectionWork E D c c vL :=
    periodicRawConvectionWork_eq_projected_add_longitudinal E D c c v hOff
  have hPressure : -periodicRawConvectionWork E D c c vL = -pressure :=
    neg_periodicRawConvectionWork_affineReceiver_longitudinal_eq_divergence E D c c scale e center hθ hθc
  rw [hRaw, hSplit, neg_add, hPressure, add_assoc, neg_add_cancel, add_zero]

#print axioms SolvesOn.inner_smoothInputGate_affineHighSource_eq_outputGated_rawWork
#print axioms SolvesOn.inner_smoothInputGate_affineHighSource_eq_gated_rawWork
#print axioms SolvesOn.inner_smoothInputGate_affineHighSource_add_pressure_eq_projectedWork

end NavierStokes
