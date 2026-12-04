import PeriodicRecordedAffineAnnularSplit
import FourierRecovery

open MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

private theorem uniform_decay_of_single_velocityCoefficients {w : Space → Space}
    (hw : SmoothPeriodicSolenoidal w) :
    UniformFourierDecayOn (univ : Set Unit) (fun _ => velocityFourierCoeff w) := by
  apply uniformFourierDecayOn_of_moments
  intro p
  let a (k : WaveVector) := waveWeight p k * ‖velocityFourierCoeff w k‖
  have hsum : Summable a := summable_weighted_velocityFourierCoeff hw p
  exact ⟨∑' k, a k, tsum_nonneg (fun k => mul_nonneg (waveWeight_nonneg p k) (norm_nonneg _)),
    fun _ _ => ⟨hsum, le_rfl⟩⟩

/-- The coefficient of the actual physical transport is the same full
    convolution used in the periodic mode equation. -/
theorem velocityFourierCoeff_transportVelocity_eq_fullConvection
    {v w : Space → Space} (hv : SmoothPeriodicSolenoidal v) (hw : SmoothPeriodicSolenoidal w)
    (k : WaveVector) : velocityFourierCoeff (transportVelocity v w) k =
      fullConvection (velocityFourierCoeff v) (velocityFourierCoeff w) k := by
  let a := velocityFourierCoeff v
  let b := velocityFourierCoeff w
  let C := fullConvection a b
  have hCdec := (uniform_decay_of_single_velocityCoefficients hv).fullConvection
    (uniform_decay_of_single_velocityCoefficients hw)
  obtain ⟨g, hgs, _, hg⟩ := hCdec.summable_majorant 0
  have hsum : Summable (fun k => ‖C k‖) := hgs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
    simpa only [C, a, b, waveWeight, pow_zero, one_mul] using hg () (mem_univ ()) k)
  have ha (x : Space) (j : Fin 3) : velocityFourierSeries a x j = (v x j : ℂ) :=
    congrFun (velocityFourierSeries_initial hv x) j
  have hb (x : Space) (i : Fin 3) : velocityFourierSeries b x i = (w x i : ℂ) :=
    congrFun (velocityFourierSeries_initial hw x) i
  have hpartial (x : Space) (j i : Fin 3) :
      complexSpatialDerivative j (fun y => velocityFourierSeries b y i) x =
        (coordinateDerivative j (fun y => w y i) x : ℂ) := by
    rw [show (fun y => velocityFourierSeries b y i) = fun y => (w y i : ℂ) from funext fun y => hb y i]
    have hd := Complex.ofRealCLM.hasFDerivAt.comp x
      (((smooth_velocity_component hw.1 i).differentiable (by simp) x).hasFDerivAt)
    exact congrArg (fun L : Space →L[ℝ] ℂ => L (basis j)) hd.fderiv
  have hread : velocityFourierSeries C = fun x => complexifyVelocity (transportVelocity v w x) := by
    funext x i
    change scalarFourierSeries (fun k => fullConvection a b k i) x = (transportVelocity v w x i : ℂ)
    rw [fullConvection_synthesis_advection (summable_weighted_velocityFourierCoeff hv)
      (summable_weighted_velocityFourierCoeff hw) (velocityFourierCoeff_solenoidal hv)]
    change (∑ j : Fin 3, velocityFourierSeries a x j *
      complexSpatialDerivative j (fun y => velocityFourierSeries b y i) x) = _
    simp only [hpartial, ha, transportVelocity, Complex.ofReal_sum, Complex.ofReal_mul]
  change periodicFourierCoeff (fun x => complexifyVelocity (transportVelocity v w x)) k = C k
  rw [← hread]
  exact periodicFourierCoeff_velocityFourierSeries hsum k

/-- Coordinate transport of a smooth field is its spatial derivative in the advecting direction. -/
theorem transportVelocity_eq_fderiv_terminal
    {w : Space → Space} (hw : ContDiff ℝ ∞ w) (v : Space → Space) (x : Space) :
    transportVelocity v w x = fderiv ℝ w x (v x) := by
  have hsum : (∑ j : Fin 3, v x j • basis j) = v x := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basis]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j hj hji
      simp [Pi.single_eq_of_ne (Ne.symm hji)]
    · simp
  have hpart (j i : Fin 3) : coordinateDerivative j (fun y => w y i) x = fderiv ℝ w x (basis j) i := by
    let π : Space →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have h := π.hasFDerivAt.comp x ((hw.differentiable (by simp) x).hasFDerivAt)
    unfold coordinateDerivative
    exact congrArg (fun f : Space →L[ℝ] ℝ => f (basis j)) h.fderiv
  funext i
  rw [← hsum, map_sum]
  simp only [transportVelocity, hpart, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- The low commutator in the preprojected equation is literally the
    difference of the two orders of physical transport and projection. -/
theorem periodicTerminalAnnularLowCommutator_eq_physical
    {w low : Space → Space} (hw : SmoothPeriodicSolenoidal w) (hLow : SmoothPeriodicSolenoidal low)
    (O : Finset WaveVector) (x : Space) :
    periodicTerminalAnnularLowCommutator O low w x =
      fderiv ℝ (periodicTerminalAnnularVelocity O w) x (low x) -
        periodicTerminalAnnularVelocity O (fun y => fderiv ℝ w y (low y)) x := by
  unfold periodicTerminalAnnularLowCommutator
  congr 1
  have h := velocityFourierCoeff_transportVelocity_eq_fullConvection hLow hw
  have hfield : transportVelocity low w = (fun y => fderiv ℝ w y (low y)) :=
    funext (transportVelocity_eq_fderiv_terminal hw.1 low)
  change _ = periodicTerminalSectionRead O (velocityFourierCoeff (fun y => fderiv ℝ w y (low y))) x
  rw [← hfield, funext h]

private theorem periodic_transportVelocity_terminal
    {v w : Space → Space} (hv : PeriodicField v) (hwp : PeriodicField w) (hw : ContDiff ℝ ∞ w) :
    PeriodicField (transportVelocity v w) := by
  intro x k
  funext i
  simp only [transportVelocity]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hv x k, periodic_coordinateDerivative ((smooth_velocity_component hw i).differentiable (by simp))
    (fun y l => congrFun (hwp y l) i) j x k]

private theorem velocityFourierCoeff_sub_terminal
    {v w : Space → Space} (hv : Continuous v) (hw : Continuous w)
    (hvp : PeriodicField v) (hwp : PeriodicField w) (k : WaveVector) :
    velocityFourierCoeff (v - w) k = velocityFourierCoeff v k - velocityFourierCoeff w k := by
  let a (x : Space) := complexifyVelocity (v x)
  let b (x : Space) := complexifyVelocity (w x)
  have hap (x : Space) (j : Fin 3) : a (x + basis j) = a x := congrArg complexifyVelocity (hvp x j)
  have hbp (x : Space) (j : Fin 3) : b (x + basis j) = b x := congrArg complexifyVelocity (hwp x j)
  have hsub (x : Space) (j : Fin 3) : a (x + basis j) - b (x + basis j) = a x - b x := by rw [hap, hbp]
  unfold velocityFourierCoeff
  have heq : (fun x => complexifyVelocity ((v - w) x)) = fun x => a x - b x :=
    funext fun x => complexifyVelocity.map_sub _ _
  rw [heq, periodicFourierCoeff_eq_unitCell hsub, periodicFourierCoeff_eq_unitCell hap,
    periodicFourierCoeff_eq_unitCell hbp]
  simp only [smul_sub]
  exact integral_sub (((smooth_modeCharacter (-k)).continuous.smul
    (complexifyVelocity.continuous.comp hv)).continuousOn.integrableOn_compact isCompact_Icc)
    (((smooth_modeCharacter (-k)).continuous.smul
      (complexifyVelocity.continuous.comp hw)).continuousOn.integrableOn_compact isCompact_Icc)

/-- The other projection term is the exterior output of the original
    high-first-input convection, with the full high input in physical space. -/
theorem periodicTerminalAnnularHighProjectionError_eq_physical
    {w low : Space → Space} (hw : SmoothPeriodicSolenoidal w) (hLow : SmoothPeriodicSolenoidal low)
    (O : Finset WaveVector) (x : Space) :
    periodicTerminalAnnularHighProjectionError O low w x =
      fderiv ℝ w x (w x - low x) -
        periodicTerminalAnnularVelocity O (fun y => fderiv ℝ w y (w y - low y)) x := by
  let f := transportVelocity w w
  let g := transportVelocity low w
  have hfg : f - g = fun y => fderiv ℝ w y (w y - low y) := by
    funext y
    change f y - g y = _
    rw [map_sub, ← transportVelocity_eq_fderiv_terminal hw.1 w, ← transportVelocity_eq_fderiv_terminal hw.1 low]
  have hsub := funext (velocityFourierCoeff_sub_terminal (continuous_transportVelocity hw.1 hw.1)
    (continuous_transportVelocity hLow.1 hw.1) (periodic_transportVelocity_terminal hw.2.1 hw.2.1 hw.1)
    (periodic_transportVelocity_terminal hLow.2.1 hw.2.1 hw.1))
  change velocityFourierCoeff (f - g) = _ at hsub
  unfold periodicTerminalAnnularHighProjectionError
  congr 1
  change _ = periodicTerminalSectionRead O (velocityFourierCoeff _) x
  rw [← hfg, hsub, funext (velocityFourierCoeff_transportVelocity_eq_fullConvection hw hw),
    funext (velocityFourierCoeff_transportVelocity_eq_fullConvection hLow hw)]
  rfl

end NavierStokes
