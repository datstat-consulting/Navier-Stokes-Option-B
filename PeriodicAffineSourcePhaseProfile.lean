import PeriodicAffineSourceFrequencyIntegral
import PeriodicModePhaseBound

open MeasureTheory Set

namespace NavierStokes

set_option maxHeartbeats 4000000 in
/-- A phase-weighted chart transform is a linear combination of three
    transforms independent of the first input frequency. -/
theorem affineScalarFourierTest_phase_eq_sum
    (B : Space →L[ℝ] Space) (center : Space) (n k : WaveVector)
    {F : Space → ℂ} {V : Space → Space} (hF : Continuous F) (hV : Continuous V)
    (hcompact : ∀ i : Fin 3, HasCompactSupport (fun y => F y * (V y i : ℂ))) :
    affineScalarFourierTest B center (fun y => F y * modePhase n (V y)) k =
      ∑ i : Fin 3, modePhase n (basis i) *
        affineScalarFourierTest B center (fun y => F y * (V y i : ℂ)) k := by
  let G (i : Fin 3) (y : Space) := F y * (V y i : ℂ) * modeCharacter k (B y + center)
  have hG (i : Fin 3) : Integrable (G i) := by
    have hcont : Continuous (G i) :=
      (hF.mul (Complex.continuous_ofReal.comp ((continuous_apply i).comp hV))).mul
        ((smooth_modeCharacter k).continuous.comp (B.continuous.add continuous_const))
    apply hcont.integrable_of_hasCompactSupport
    apply (hcompact i).mono'
    intro y hy
    by_contra hz
    have hzero := image_eq_zero_of_notMem_tsupport hz
    exact hy (by simp [G, hzero])
  have hpoint (y : Space) : F y * modePhase n (V y) * modeCharacter k (B y + center) =
      ∑ i : Fin 3, modePhase n (basis i) * G i y := by
    rw [modePhase_apply n (V y)]
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [modePhase_basis]
    dsimp only [G]
    ring
  unfold affineScalarFourierTest
  calc
    _ = ∫ y, ∑ i : Fin 3, modePhase n (basis i) * G i y := by
      apply integral_congr_ae
      filter_upwards [] with y
      exact hpoint y
    _ = ∑ i : Fin 3, ∫ y, modePhase n (basis i) * G i y :=
      integral_finset_sum _ (fun i _ => (hG i).const_mul _)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      exact integral_const_mul _ _

/-- The linear combination is bounded by three fixed chart profiles times
    the magnitude of the first input frequency. -/
theorem norm_affineScalarFourierTest_phase_le
    (B : Space →L[ℝ] Space) (center : Space) (n k : WaveVector)
    {F : Space → ℂ} {V : Space → Space} (hF : Continuous F) (hV : Continuous V)
    (hcompact : ∀ i : Fin 3, HasCompactSupport (fun y => F y * (V y i : ℂ))) :
    ‖affineScalarFourierTest B center (fun y => F y * modePhase n (V y)) k‖ ≤
      3 * frequencyMagnitude n * ∑ i : Fin 3,
        ‖affineScalarFourierTest B center (fun y => F y * (V y i : ℂ)) k‖ := by
  rw [affineScalarFourierTest_phase_eq_sum B center n k hF hV hcompact]
  calc
    _ ≤ ∑ i : Fin 3, ‖modePhase n (basis i) *
        affineScalarFourierTest B center (fun y => F y * (V y i : ℂ)) k‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin 3, 3 * frequencyMagnitude n *
        ‖affineScalarFourierTest B center (fun y => F y * (V y i : ℂ)) k‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hb : ‖basis i‖ ≤ 1 := by
        apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
        intro j
        by_cases h : j = i <;> simp [basis, Pi.single_apply, h]
      exact ((modePhase n).le_opNorm (basis i)).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hb).trans (norm_modePhase_le_three_frequency n))
    _ = _ := by rw [Finset.mul_sum]

end NavierStokes
