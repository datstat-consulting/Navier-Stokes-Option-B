import FourierJoint
import LocalModesFromData

/-!
# Joint smoothness of the synthesized velocity and pressure

Differentiating the series in space multiplies its amplitudes by the
frequency. Differentiating in time takes the derivative family of the
amplitudes. Both operations preserve the remaining regularity and decay.
-/

open Set
open scoped ContDiff

namespace NavierStokes

theorem FourierContDiffOn.partialCoefficients {T : ℝ} {n : ℕ} {a : ℝ → WaveVector → ℂ}
    (ha : FourierContDiffOn T n a) (i : Fin 3) :
    FourierContDiffOn T n (fun t => partialFourierCoeff i (a t)) := by
  let L (k : WaveVector) : ℂ →L[ℝ] ℂ := (frequencyUnit * (k i : ℂ)) • ContinuousLinearMap.id ℝ ℂ
  refine ha.map L (by positivity : 0 ≤ 2 * Real.pi) 1 (fun k x => ?_)
  change ‖(frequencyUnit * (k i : ℂ)) * x‖ ≤ _
  rw [norm_mul, norm_mul, norm_frequencyUnit, Complex.norm_intCast]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (by simpa only [pow_one] using wave_coordinate_pow_le_waveWeight 1 k i) (by positivity))
    (norm_nonneg _)

theorem FourierContDiffOn.component {T : ℝ} {n : ℕ} {a : ℝ → WaveVector → ComplexVelocity}
    (ha : FourierContDiffOn T n a) (i : Fin 3) : FourierContDiffOn T n (fun t k => a t k i) := by
  refine ha.map (fun _ => ContinuousLinearMap.proj i) zero_le_one 0 (fun k x => ?_)
  simpa only [ContinuousLinearMap.proj_apply, waveWeight, pow_zero, one_mul] using norm_le_pi_norm x i

theorem FourierContDiffOn.spacetimeSynthesis {T : ℝ} (hT : 0 < T) {n : ℕ} {a : ℝ → WaveVector → ℂ}
    (ha : FourierContDiffOn T n a) : ContDiffOn ℝ n (spacetimeFourierSeries a) ((univ : Set Space) ×ˢ Icc 0 T) := by
  induction n generalizing a with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    obtain ⟨g, hg, _, hm⟩ := ha.decay.summable_majorant 0
    exact continuousOn_scalarFourierSeries_family hg ha.continuousOn
      (fun t ht k => by simpa only [waveWeight, pow_zero, one_mul] using hm t ht k)
  | succ n ih =>
    have han := ha.of_succ
    obtain ⟨ha, d, hder, hd⟩ := ha
    let S : Set Spacetime := (univ : Set Space) ×ˢ Icc 0 T
    let X := ContinuousLinearMap.fst ℝ Space ℝ
    let L (i : Fin 3) := (ContinuousLinearMap.smulRightL ℝ Spacetime ℂ)
      (((ContinuousLinearMap.proj i) : Space →L[ℝ] ℝ).comp X)
    let D := (ContinuousLinearMap.smulRightL ℝ Spacetime ℂ) (ContinuousLinearMap.snd ℝ Space ℝ)
    have huniq : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
    have hFD (z : Spacetime) (hz : z ∈ S) :=
      spacetimeFourierSeries_hasFDerivWithinAt hT.le ha hd.decay hd.continuousOn hder hz
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderivWithin huniq]
    refine ⟨fun z hz => (hFD z hz).differentiableWithinAt, by simp, ?_⟩
    have hspace : ContDiffOn ℝ n
        (fun z => ∑ i : Fin 3, L i (spacetimeFourierSeries (fun t => partialFourierCoeff i (a t)) z)) S :=
      ContDiffOn.sum fun i _ => (L i).contDiff.comp_contDiffOn (ih (han.partialCoefficients i))
    have htime : ContDiffOn ℝ n (fun z => D (spacetimeFourierSeries d z)) S :=
      D.contDiff.comp_contDiffOn (ih hd)
    obtain ⟨_, _, hm₀⟩ := ha.uniform_moment 0
    obtain ⟨_, _, hm₁⟩ := ha.uniform_moment 1
    refine (hspace.add htime).congr fun z hz => ?_
    have h₀ : Summable (fun k => ‖a z.2 k‖) := by
      simpa only [waveWeight, pow_zero, one_mul] using (hm₀ z.2 hz.2).1
    rw [(hFD z hz).fderivWithin (huniq z hz), scalarFourierSeries_fderiv h₀ (hm₁ z.2 hz.2).1]
    apply ContinuousLinearMap.ext
    intro w
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sum_apply]
    rfl

namespace PeriodicFourierSolutionOn

variable {ν T : ℝ} {u₀ : Space → Space} {v : ℝ → WaveVector → ComplexVelocity}

theorem smooth_velocity_spacetime (h : PeriodicFourierSolutionOn ν T u₀ v) (hT : 0 < T) (hν : 0 ≤ ν) :
    ContDiffOn ℝ ∞ (fun z : Spacetime => velocityFourierSeries (v z.2) z.1) ((univ : Set Space) ×ˢ Icc 0 T) := by
  apply contDiffOn_pi.mpr
  intro i
  rw [contDiffOn_infty]
  intro n
  exact ((FourierContDiffOn.solution hT.le hν h.decay h.evolves n).component i).spacetimeSynthesis hT

theorem smooth_pressure_spacetime (h : PeriodicFourierSolutionOn ν T u₀ v) (hT : 0 < T) (hν : 0 ≤ ν) :
    ContDiffOn ℝ ∞ (fun z : Spacetime => pressureFourierSeries (v z.2) z.1) ((univ : Set Space) ×ˢ Icc 0 T) := by
  rw [contDiffOn_infty]
  intro n
  exact ((FourierContDiffOn.solution hT.le hν h.decay h.evolves n).fourierPressure hT.le).spacetimeSynthesis hT

end PeriodicFourierSolutionOn

end NavierStokes
