import PeriodicRecordedAffineTerminalCellPairing
import PeriodicLowFrequencyAffine

open MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

/-- The real velocity restricted to a finite annular section of physical modes. -/
noncomputable def periodicTerminalAnnularVelocity
    (O : Finset WaveVector) (w : Space → Space) (x : Space) : Space :=
  fun i => (scalarPolynomial O (fun k => velocityFourierCoeff w k i) x).re

theorem smooth_periodicTerminalAnnularVelocity
    (O : Finset WaveVector) (w : Space → Space) :
    ContDiff ℝ ∞ (periodicTerminalAnnularVelocity O w) := by
  apply contDiff_pi.mpr
  intro i
  exact Complex.reCLM.contDiff.comp (smooth_scalarPolynomial O _)

theorem periodic_periodicTerminalAnnularVelocity
    (O : Finset WaveVector) (w : Space → Space) :
    PeriodicField (periodicTerminalAnnularVelocity O w) := by
  intro x i
  funext j
  simp only [periodicTerminalAnnularVelocity, scalarPolynomial, modeCharacter_periodic]

/-- A symmetric annular section keeps precisely its original velocity modes. -/
theorem velocityFourierCoeff_periodicTerminalAnnularVelocity {w : Space → Space}
    (hw : SmoothPeriodicSolenoidal w) (O : Finset WaveVector)
    (hO : ∀ k, -k ∈ O ↔ k ∈ O) (k : WaveVector) :
    velocityFourierCoeff (periodicTerminalAnnularVelocity O w) k =
      if k ∈ O then velocityFourierCoeff w k else 0 := by
  classical
  let c (j : WaveVector) := if j ∈ O then velocityFourierCoeff w j else 0
  have hc : Summable (fun j => ‖c j‖) :=
    summable_of_ne_finset_zero (s := O) fun j hj => by simp [c, hj]
  have hreal (j : WaveVector) : c (-j) = conjugateVelocity (c j) := by
    by_cases hj : j ∈ O
    · simpa only [c, if_pos hj, if_pos ((hO j).mpr hj)] using velocityFourierCoeff_hermitian hw j
    · have hnj : -j ∉ O := fun h => hj ((hO j).mp h)
      simp [c, hj, hnj]
  have heq : (fun x i => (velocityFourierSeries c x i).re) = periodicTerminalAnnularVelocity O w := by
    funext x i
    change (∑' j, c j i * modeCharacter j x).re = (scalarPolynomial O _ x).re
    rw [tsum_eq_sum (s := O) (fun j hj => by simp [c, hj]), scalarPolynomial]
    exact congrArg Complex.re (Finset.sum_congr rfl fun j hj => by simp only [c, if_pos hj])
  rw [← heq]
  exact velocityFourierCoeff_real_synthesis hc hreal k

/-- Projecting the velocity onto the annulus before any spatial cutoff
    preserves the recorded detector on its original modes. -/
theorem cellIntegral_realFourierDetector_eq_preprojected {w : Space → Space}
    (hw : SmoothPeriodicSolenoidal w) (corner : Space) (D O : Finset WaveVector)
    (hO : ∀ k, -k ∈ O ↔ k ∈ O) (hDO : D ⊆ O) (v : WaveVector → ComplexVelocity) :
    cellIntegral corner (fun x => dotVelocity
      (realFourierPacket D (fun k => conjugateVelocity (v k)) x)
      (periodicTerminalAnnularVelocity O w x)) =
      (periodicBandPairing D v (velocityFourierCoeff w)).re := by
  rw [cellIntegral_realFourierDetector_eq_bandPairing
    (smooth_periodicTerminalAnnularVelocity O w).continuous (periodic_periodicTerminalAnnularVelocity O w)]
  congr 1
  unfold periodicBandPairing
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [velocityFourierCoeff_periodicTerminalAnnularVelocity hw O hO, if_pos (hDO hk)]

private theorem dotVelocity_sub_left_terminal (v z w : Space) :
    dotVelocity (v - z) w = dotVelocity v w - dotVelocity z w := by
  simp only [dotVelocity, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Split the terminal annular pairing on the same physical cell into the
    chosen cutoff, its exterior, and the error in the lifted detector. -/
theorem recordedAnnular_terminal_pairing_eq_cutoff_add_exterior_add_error {w : Space → Space}
    (hw : SmoothPeriodicSolenoidal w) (corner : Space) (D O : Finset WaveVector)
    (hO : ∀ k, -k ∈ O ↔ k ∈ O) (hDO : D ⊆ O) (v : WaveVector → ComplexVelocity)
    (scale : ℝ) (lift : Space → Space) (hLift : Continuous lift)
    (χ : Space → ℝ) (hχ : Continuous χ) :
    let wO := periodicTerminalAnnularVelocity O w
    let detector := realFourierPacket D (fun k => conjugateVelocity (v k))
    let read (g : Space → Space) := Real.sqrt scale * cellIntegral corner (fun x => dotVelocity (g x) (wO x))
    Real.sqrt scale * (periodicBandPairing D v (velocityFourierCoeff w)).re =
      read (fun x => χ x • lift x) + read (fun x => (1 - χ x) • lift x) + read (detector - lift) := by
  intro wO detector read
  have hwO := (smooth_periodicTerminalAnnularVelocity O w).continuous
  have hdet := (smooth_realFourierPacket D (fun k => conjugateVelocity (v k))).continuous
  have hpair := cellIntegral_realFourierDetector_eq_preprojected hw corner D O hO hDO v
  have hcut (x : Space) :
      dotVelocity (χ x • lift x) (wO x) + dotVelocity ((1 - χ x) • lift x) (wO x) =
        dotVelocity (lift x) (wO x) := by
    simp only [dotVelocity, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hsplit := cellIntegral_add (continuous_dotVelocity (hχ.smul hLift) hwO)
    (continuous_dotVelocity (((continuous_const : Continuous (fun _ : Space => (1 : ℝ))).sub hχ).smul hLift)
      hwO) corner
  have hsplit' : read (fun x => χ x • lift x) + read (fun x => (1 - χ x) • lift x) = read lift := by
    simp only [read, ← mul_add]
    congr 1
    exact hsplit.symm.trans (congrArg (cellIntegral corner) (funext hcut))
  have herror : read (detector - lift) = read detector - read lift := by
    simp only [read, ← mul_sub]
    congr 1
    calc
      _ = cellIntegral corner (fun x => dotVelocity (detector x) (wO x) - dotVelocity (lift x) (wO x)) :=
        congrArg (cellIntegral corner) (funext fun x => dotVelocity_sub_left_terminal _ _ _)
      _ = _ := cellIntegral_sub (continuous_dotVelocity hdet hwO) (continuous_dotVelocity hLift hwO) corner
  rw [hsplit', herror]
  have hcancel : read lift + (read detector - read lift) = read detector := by ring
  rw [hcancel]
  exact congrArg (Real.sqrt scale * ·) hpair.symm

/-- If the image error is small, either the cutoff detector retains the
    terminal margin or its exact exterior test has a positive pairing. -/
theorem recordedAnnular_terminal_cutoff_or_exterior_of_error {w : Space → Space}
    (hw : SmoothPeriodicSolenoidal w) (corner : Space) (D O : Finset WaveVector)
    (hO : ∀ k, -k ∈ O ↔ k ∈ O) (hDO : D ⊆ O) (v : WaveVector → ComplexVelocity)
    (scale : ℝ) (lift : Space → Space) (hLift : Continuous lift)
    (χ : Space → ℝ) (hχ : Continuous χ) {frontier error : ℝ} :
    let wO := periodicTerminalAnnularVelocity O w
    let detector := realFourierPacket D (fun k => conjugateVelocity (v k))
    let read (g : Space → Space) := Real.sqrt scale * cellIntegral corner (fun x => dotVelocity (g x) (wO x))
    frontier ≤ |Real.sqrt scale * (periodicBandPairing D v (velocityFourierCoeff w)).re| →
    |read (detector - lift)| ≤ error →
      (frontier - error) / 2 ≤ |read (fun x => χ x • lift x)| ∨
      (frontier - error) / 2 ≤ |read (fun x => (1 - χ x) • lift x)| := by
  intro wO detector read hhit herror
  have hsplit := recordedAnnular_terminal_pairing_eq_cutoff_add_exterior_add_error
    hw corner D O hO hDO v scale lift hLift χ hχ
  change _ = read _ + read _ + read (detector - lift) at hsplit
  rw [hsplit] at hhit
  have hsum := hhit.trans ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) herror))
  rcases le_or_gt ((frontier - error) / 2) |read (fun x => χ x • lift x)| with hcut | hcut
  · exact Or.inl hcut
  · right
    linarith only [hsum, hcut]

end NavierStokes
