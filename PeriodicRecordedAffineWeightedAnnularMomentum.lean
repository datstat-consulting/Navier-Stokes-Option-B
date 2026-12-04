import PeriodicRecordedAffineAnnularSplit

open Set
open scoped ContDiff

namespace NavierStokes

/-- Synthesis of a finite physical Fourier section with a real weight on
    each mode. The same weights act on velocity and force coefficients. -/
noncomputable def periodicTerminalWeightedSectionRead (O : Finset WaveVector)
    (g : WaveVector → ℝ) (c : WaveVector → ComplexVelocity) : Space → Space :=
  periodicTerminalSectionRead O (fun k => (g k : ℂ) • c k)

theorem periodicTerminalWeightedSectionRead_add (O : Finset WaveVector) (g : WaveVector → ℝ)
    (c d : WaveVector → ComplexVelocity) (x : Space) :
    periodicTerminalWeightedSectionRead O g (c + d) x =
      periodicTerminalWeightedSectionRead O g c x + periodicTerminalWeightedSectionRead O g d x := by
  unfold periodicTerminalWeightedSectionRead
  rw [← periodicTerminalSectionRead_add]
  congr 1
  funext k
  exact smul_add _ _ _

theorem periodicTerminalWeightedSectionRead_sub (O : Finset WaveVector) (g : WaveVector → ℝ)
    (c d : WaveVector → ComplexVelocity) (x : Space) :
    periodicTerminalWeightedSectionRead O g (c - d) x =
      periodicTerminalWeightedSectionRead O g c x - periodicTerminalWeightedSectionRead O g d x := by
  unfold periodicTerminalWeightedSectionRead
  rw [← periodicTerminalSectionRead_sub]
  congr 1
  funext k
  exact smul_sub _ _ _

/-- The cutoff of the weighted section, expressed directly in normalized
    time so that the gate and the moving chart use the same clock. -/
noncomputable def periodicTerminalWeightedAnnularCutoffField
    (O : Finset WaveVector) (g : ℝ → WaveVector → ℝ) (clock : ℝ → ℝ)
    (B : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space) (χ : Space → ℝ)
    (u : Velocity) (z : Spacetime) : Space :=
  χ z.1 • spatialTranspose (B z.2).toContinuousLinearMap
    (periodicTerminalWeightedSectionRead O (g z.2)
      (velocityFourierCoeff (fun x => u (x, clock z.2))) (B z.2 z.1 + center z.2))

/-- The exact time derivative before splitting the physical momentum.
    The gate derivative acts on original velocity coefficients, alongside
    the gate applied to the physical momentum. -/
noncomputable def periodicTerminalWeightedAnnularCutoffMomentum
    (ν σ : ℝ) (O : Finset WaveVector) (g dg : ℝ → WaveVector → ℝ) (clock : ℝ → ℝ)
    (B : ℝ → Space ≃L[ℝ] Space) (center center' : ℝ → Space) (B' : ℝ → Space →L[ℝ] Space)
    (χ : Space → ℝ) (u : Velocity) (z : Spacetime) : Space :=
  let t := z.2
  let X := B t z.1 + center t
  let c := velocityFourierCoeff (fun x => u (x, clock t))
  let v := periodicTerminalWeightedSectionRead O (g t) c
  χ z.1 • (spatialTranspose (B' t) (v X) + spatialTranspose (B t).toContinuousLinearMap
    (σ • periodicTerminalWeightedSectionRead O (g t) (fourierRhs ν c) X +
      periodicTerminalWeightedSectionRead O (dg t) c X + fderiv ℝ v X (B' t z.1 + center' t)))

set_option maxHeartbeats 3600000 in
/-- Differentiate the cutoff weighted annular field using the original
    coefficient equation, including the signed rate of each mode weight. -/
theorem SolvesOn.hasDerivWithinAt_periodicTerminalWeightedAnnular_cutoff
    {T ν s τ σ : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hs : s < T)
    (O : Finset WaveVector) (g dg : ℝ → WaveVector → ℝ)
    {J : Set ℝ} (hτ : τ ∈ J)
    (hg : ∀ k ∈ O, HasDerivWithinAt (fun t => g t k) (dg τ k) J τ)
    {clock : ℝ → ℝ} (hClockMap : MapsTo clock J (Icc 0 s))
    (hClock : HasDerivWithinAt clock σ J τ)
    (B : ℝ → Space ≃L[ℝ] Space) (B' : ℝ → Space →L[ℝ] Space)
    (hB : HasDerivWithinAt (fun t => (B t).toContinuousLinearMap) (B' τ) J τ)
    (center center' : ℝ → Space) (hCenter : HasDerivWithinAt center (center' τ) J τ)
    (χ : Space → ℝ) (y : Space) :
    HasDerivWithinAt (fun t => periodicTerminalWeightedAnnularCutoffField O g clock B center χ u (y, t))
      (periodicTerminalWeightedAnnularCutoffMomentum ν σ O g dg clock B center center' B' χ u (y, τ))
      J τ := by
  let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, clock t))
  let X (t : ℝ) := B t y + center t
  let rhs : WaveVector → ComplexVelocity := fourierRhs ν (c τ)
  have hX₀ : HasDerivWithinAt (fun t => B t y) (B' τ y) J τ := by
    simpa only [map_zero, add_zero] using hB.clm_apply (hasDerivWithinAt_const τ J y)
  have hX : HasDerivWithinAt X (B' τ y + center' τ) J τ := hX₀.add hCenter
  have hWeighted (k : WaveVector) (hk : k ∈ O) :
      HasDerivWithinAt (fun t => (g t k : ℂ) • c t k)
        ((((σ : ℂ) • fun k => (g τ k : ℂ) • rhs k) + (fun k => (dg τ k : ℂ) • c τ k)) k) J τ := by
    have hCoeff := (hu.hasDerivWithinAt_velocityFourierCoeff_Icc hν hs (hClockMap hτ) k).scomp
      τ hClock hClockMap
    have hGate := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt τ (hg k hk)
    apply hasDerivWithinAt_pi.mpr
    intro i
    have h := hGate.mul ((hasDerivWithinAt_pi.mp hCoeff) i)
    convert h using 1
    simp only [rhs, c, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Complex.ofRealCLM_apply, Function.comp_apply]
    change (σ : ℂ) * ((g τ k : ℂ) * rhs k i) + (dg τ k : ℂ) * c τ k i =
      (dg τ k : ℂ) * c τ k i + (g τ k : ℂ) * ((σ : ℂ) * rhs k i)
    ring
  have hValue := hasDerivWithinAt_periodicTerminalSectionRead_along O hWeighted hX
  rw [periodicTerminalSectionRead_add, periodicTerminalSectionRead_real_smul] at hValue
  have hTranspose := spatialTranspose.hasFDerivAt.comp_hasDerivWithinAt τ hB
  exact (hTranspose.clm_apply hValue).const_smul (χ y)

#print axioms SolvesOn.hasDerivWithinAt_periodicTerminalWeightedAnnular_cutoff

end NavierStokes
