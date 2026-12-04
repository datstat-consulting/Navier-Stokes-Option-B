import PeriodicRecordedAffineTerminalExterior
import PeriodicCoreEquation

open Set
open scoped ContDiff

namespace NavierStokes

/-- Read the real physical field from a finite section of Fourier modes. -/
noncomputable def periodicTerminalSectionRead
    (O : Finset WaveVector) (c : WaveVector → ComplexVelocity) (x : Space) : Space :=
  fun i => (scalarPolynomial O (fun k => c k i) x).re

theorem smooth_periodicTerminalSectionRead (O : Finset WaveVector) (c : WaveVector → ComplexVelocity) :
    ContDiff ℝ ∞ (periodicTerminalSectionRead O c) :=
  contDiff_pi.mpr fun i => Complex.reCLM.contDiff.comp (smooth_scalarPolynomial O (fun k => c k i))

theorem periodicTerminalSectionRead_add (O : Finset WaveVector)
    (c d : WaveVector → ComplexVelocity) (x : Space) :
    periodicTerminalSectionRead O (c + d) x = periodicTerminalSectionRead O c x + periodicTerminalSectionRead O d x := by
  funext i
  simp only [periodicTerminalSectionRead, scalarPolynomial, Pi.add_apply, add_mul,
    Finset.sum_add_distrib, Complex.add_re]

theorem periodicTerminalSectionRead_sub (O : Finset WaveVector)
    (c d : WaveVector → ComplexVelocity) (x : Space) :
    periodicTerminalSectionRead O (c - d) x = periodicTerminalSectionRead O c x - periodicTerminalSectionRead O d x := by
  funext i
  simp only [periodicTerminalSectionRead, scalarPolynomial, Pi.sub_apply, sub_mul,
    Finset.sum_sub_distrib, Complex.sub_re]

theorem periodicTerminalSectionRead_real_smul (O : Finset WaveVector) (a : ℝ)
    (c : WaveVector → ComplexVelocity) (x : Space) :
    periodicTerminalSectionRead O ((a : ℂ) • c) x = a • periodicTerminalSectionRead O c x := by
  funext i
  simp only [periodicTerminalSectionRead, scalarPolynomial, Pi.smul_apply, smul_eq_mul, mul_assoc,
    ← Finset.mul_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem hasFDerivAt_modeCharacter_terminal (k : WaveVector) (x : Space) :
    HasFDerivAt (modeCharacter k) (modeCharacter k x • modePhase k) x := by
  have h := ((Complex.hasStrictFDerivAt_exp_real (modePhase k x)).hasFDerivAt).comp x (modePhase k).hasFDerivAt
  exact h

/-- Differentiating a synthesized section in any spatial direction is the
    same as multiplying each of its actual Fourier modes by the phase derivative. -/
theorem fderiv_periodicTerminalSectionRead_apply (O : Finset WaveVector)
    (c : WaveVector → ComplexVelocity) (x d : Space) :
    fderiv ℝ (periodicTerminalSectionRead O c) x d =
      periodicTerminalSectionRead O (fun k => modePhase k d • c k) x := by
  let A (i : Fin 3) : Space →L[ℝ] ℝ := Complex.reCLM.comp (∑ k ∈ O, (c k i * modeCharacter k x) • modePhase k)
  have hA (i : Fin 3) : HasFDerivAt (fun y => periodicTerminalSectionRead O c y i) (A i) x := by
    have hterm (k : WaveVector) : HasFDerivAt (fun y => c k i * modeCharacter k y)
        ((c k i * modeCharacter k x) • modePhase k) x := by
      have heq : (c k i • (modeCharacter k x • modePhase k) : Space →L[ℝ] ℂ) =
          (c k i * modeCharacter k x) • modePhase k := by
        ext1 d
        change c k i * (modeCharacter k x * modePhase k d) = (c k i * modeCharacter k x) * modePhase k d
        exact (mul_assoc _ _ _).symm
      rw [← heq]
      exact (hasFDerivAt_modeCharacter_terminal k x).const_mul (c k i)
    have hsum := HasFDerivAt.fun_sum (fun k (_ : k ∈ O) => hterm k)
    exact Complex.reCLM.hasFDerivAt.comp x hsum
  have h := hasFDerivAt_pi.mpr hA
  rw [h.fderiv]
  funext i
  change (Complex.reCLM ((∑ k ∈ O, (c k i * modeCharacter k x) • modePhase k) d)) = _
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    Complex.reCLM_apply, periodicTerminalSectionRead, scalarPolynomial, Pi.smul_apply]
  apply congrArg Complex.re
  exact Finset.sum_congr rfl fun k _ => by ring

set_option maxHeartbeats 2200000 in
/-- The same finite synthesis gives its ordinary chain rule along a moving
    physical point, with the actual derivative of every coefficient. -/
theorem hasDerivWithinAt_periodicTerminalSectionRead_along
    (O : Finset WaveVector) {τ : ℝ} {J : Set ℝ} {c : ℝ → WaveVector → ComplexVelocity}
    {c' : WaveVector → ComplexVelocity} {X : ℝ → Space} {X' : Space}
    (hc : ∀ k ∈ O, HasDerivWithinAt (fun t => c t k) (c' k) J τ)
    (hX : HasDerivWithinAt X X' J τ) :
    HasDerivWithinAt (fun t => periodicTerminalSectionRead O (c t) (X t))
      (periodicTerminalSectionRead O c' (X τ) + fderiv ℝ (periodicTerminalSectionRead O (c τ)) (X τ) X') J τ := by
  rw [fderiv_periodicTerminalSectionRead_apply, ← periodicTerminalSectionRead_add]
  apply hasDerivWithinAt_pi.mpr
  intro i
  have hterm (k : WaveVector) (hk : k ∈ O) :
      HasDerivWithinAt (fun t => c t k i * modeCharacter k (X t))
        ((c' k i + modePhase k X' * c τ k i) * modeCharacter k (X τ)) J τ := by
    have hp := (hasFDerivAt_modeCharacter_terminal k (X τ)).comp_hasDerivWithinAt τ hX
    have hk' := (hasDerivWithinAt_pi.mp (hc k hk)) i
    convert hk'.mul hp using 1
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, Function.comp_apply]
    ring
  have hsum := HasDerivWithinAt.fun_sum (fun k hk => hterm k hk)
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt τ hsum

/-- The actual annular velocity follows the finite section of the original
    momentum equation along a moving point in the physical chart. -/
theorem SolvesOn.hasDerivWithinAt_periodicTerminalAnnularVelocity_along
    {T ν s τ time' : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hs : s < T)
    (O : Finset WaveVector) {clock : ℝ → ℝ} {J : Set ℝ} (hτ : τ ∈ J)
    (hclockMap : MapsTo clock J (Icc 0 s)) (hclock : HasDerivWithinAt clock time' J τ)
    {X : ℝ → Space} {X' : Space} (hX : HasDerivWithinAt X X' J τ) :
    let w (x : Space) := u (x, clock τ)
    HasDerivWithinAt (fun t => periodicTerminalAnnularVelocity O (fun x => u (x, clock t)) (X t))
      (time' • periodicTerminalSectionRead O (fourierRhs ν (velocityFourierCoeff w)) (X τ) +
        fderiv ℝ (periodicTerminalAnnularVelocity O w) (X τ) X') J τ := by
  intro w
  have h := hasDerivWithinAt_periodicTerminalSectionRead_along O
    (c := fun t => velocityFourierCoeff (fun x => u (x, clock t)))
    (c' := (time' : ℂ) • fourierRhs ν (velocityFourierCoeff w))
    (fun k _ => by
      have hk := (hu.hasDerivWithinAt_velocityFourierCoeff_Icc hν hs (hclockMap hτ) k).scomp τ hclock hclockMap
      simpa only [Pi.smul_apply, Complex.real_smul] using hk) hX
  rw [periodicTerminalSectionRead_real_smul] at h
  exact h

/-- The terminal annular channel is the original Fourier section pulled
    back by the moving affine frame. The spatial cutoff is applied after
    that pullback. -/
theorem SolvesOn.hasDerivWithinAt_periodicTerminalAnnular_cutoffOneForm
    {T ν s τ time' : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hs : s < T)
    (O : Finset WaveVector) {clock : ℝ → ℝ} {J : Set ℝ} (hτ : τ ∈ J)
    (hclockMap : MapsTo clock J (Icc 0 s)) (hclock : HasDerivWithinAt clock time' J τ)
    {center : ℝ → Space} {center' : Space}
    (hcenter : HasDerivWithinAt center center' J τ)
    (B : ℝ → Space ≃L[ℝ] Space) {B' : Space →L[ℝ] Space}
    (hB : HasDerivWithinAt (fun t => (B t).toContinuousLinearMap) B' J τ)
    (χ : Space → ℝ) (y : Space) :
    let v : Velocity := fun z => periodicTerminalAnnularVelocity O (fun x => u (x, z.2)) z.1
    let W := affineOneForm clock center B v
    let X := B τ y + center τ
    let w (x : Space) := u (x, clock τ)
    HasDerivWithinAt (fun t => χ y • W (y, t))
      (χ y • (spatialTranspose B' (v (X, clock τ)) + spatialTranspose (B τ).toContinuousLinearMap
        (time' • periodicTerminalSectionRead O (fourierRhs ν (velocityFourierCoeff w)) X +
          fderiv ℝ (periodicTerminalAnnularVelocity O w) X (B' y + center')))) J τ := by
  intro v W X w
  have hlin : HasDerivWithinAt (fun t => B t y) (B' y) J τ := by
    simpa only [map_zero, add_zero] using hB.clm_apply (hasDerivWithinAt_const τ J y)
  have hphys := hu.hasDerivWithinAt_periodicTerminalAnnularVelocity_along hν hs O hτ hclockMap hclock
    (hlin.add hcenter)
  have htranspose : HasDerivWithinAt (fun t => spatialTranspose (B t).toContinuousLinearMap)
      (spatialTranspose B') J τ := spatialTranspose.hasFDerivAt.comp_hasDerivWithinAt τ hB
  exact (htranspose.clm_apply hphys).const_smul (χ y)

end NavierStokes
