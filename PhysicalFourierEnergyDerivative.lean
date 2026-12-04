import PhysicalFourierEvolution
import FourierTime
import RecurrentFourierFrontier

open Filter MeasureTheory Set
open scoped ComplexConjugate Topology

namespace NavierStokes

/-- Inside the regular lifespan the actual mode equation is two-sided.
    The continuous Fourier forcing gives its local primitive across the
    observation time. -/
theorem SolvesOn.hasDerivAt_velocityFourierCoeff_of_pos {T ν t : ℝ} {u₀ : Space → Space}
    {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (ht : t ∈ Ioo 0 T) (k : WaveVector) :
    let c (s : ℝ) := velocityFourierCoeff (fun x => u (x, s))
    HasDerivAt (fun s => c s k) (fourierRhs ν (c t) k) t := by
  intro c
  let b := (t + T) / 2
  have htb : t < b := by dsimp only [b]; linarith only [ht.2]
  have hbT : b < T := by dsimp only [b]; linarith only [ht.2]
  have hb : 0 ≤ b := ht.1.le.trans htb.le
  let rhs (s : ℝ) := fourierRhs ν (c s) k
  have hRhs : ContinuousOn rhs (Icc 0 b) :=
    continuousOn_fourierRhs (uniformFourierDecayOn_of_smooth_periodic_prefix hu.velocitySmooth hu.velocityPeriodic hbT)
      (fun j => hu.continuousOn_velocityFourierCoeff hbT j) ν k
  have hDeriv := intervalPrimitiveExtension_hasDerivAt hb (a := fun s => c s k) hRhs t
  rw [projIcc_of_mem hb ⟨ht.1.le, htb.le⟩] at hDeriv
  refine hDeriv.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 htb] with s hs
  have hInt : (∫ q in 0..s, rhs (projIcc 0 b hb q)) = ∫ q in 0..s, rhs q := by
    apply intervalIntegral.integral_congr
    intro q hq
    change rhs (projIcc 0 b hb q) = rhs q
    rw [projIcc_of_mem hb (Icc_subset_Icc_right hs.2.le (uIcc_of_le hs.1.le ▸ hq))]
  rw [intervalPrimitiveExtension, hInt, show (∫ q in 0..s, rhs q) = c s k - c 0 k from
    hu.integral_fourierRhs_eq_sub hν le_rfl hs.1.le (hs.2.trans hbT) k]
  abel

private theorem hasDerivAt_complex_norm_sq {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => ‖f s‖ ^ 2) (2 * (conj (f t) * f').re) t := by
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
  have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h
  change HasDerivAt (fun s => (f s).re) f'.re t at hr
  change HasDerivAt (fun s => (f s).im) f'.im t at hi
  convert (hr.pow 2).add (hi.pow 2) using 1
  · funext s
    rw [Complex.sq_norm, Complex.normSq_apply]
    change (f s).re * (f s).re + (f s).im * (f s).im = (f s).re ^ 2 + (f s).im ^ 2
    ring
  · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring

/-- Differentiating a finite physical Fourier section keeps the exact
    projected Navier--Stokes mode work on that section. -/
theorem SolvesOn.hasDerivAt_sum_velocityModeEnergy {T ν t : ℝ} {u₀ : Space → Space}
    {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (ht : t ∈ Ioo 0 T) (S : Finset WaveVector) :
    let c (s : ℝ) := velocityFourierCoeff (fun x => u (x, s))
    HasDerivAt (fun s => ∑ k ∈ S, velocityModeEnergy (fun x => u (x, s)) k)
      (∑ k ∈ S, ∑ i : Fin 3, 2 * (conj (c t k i) * fourierRhs ν (c t) k i).re) t := by
  intro c
  have hMode (k : WaveVector) := hu.hasDerivAt_velocityFourierCoeff_of_pos hν ht k
  have hComp (k : WaveVector) (i : Fin 3) :=
    (ContinuousLinearMap.proj i : ComplexVelocity →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t (hMode k)
  exact HasDerivAt.fun_sum (fun k _ =>
    HasDerivAt.fun_sum (fun i (_ : i ∈ Finset.univ) => hasDerivAt_complex_norm_sq (hComp k i)))

#print axioms SolvesOn.hasDerivAt_velocityFourierCoeff_of_pos
#print axioms SolvesOn.hasDerivAt_sum_velocityModeEnergy

end NavierStokes
