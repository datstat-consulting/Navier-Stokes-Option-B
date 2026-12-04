import PeriodicCoreSourceContinuity

open Set
open scoped InnerProductSpace

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

/-- The complex core filter is continuous whenever its underlying real
    mode filter is continuous. A finite Fourier basis determines the
    operator continuously from its values on the basis vectors. -/
theorem continuousOn_periodicCoreComplexFilter_of_modeFilter
    {I : Set ℝ} (O : Finset WaveVector)
    (p₀ p₂ : ℝ → WaveVector → ℝ) (Q C : ℝ → PeriodicSignalL2 →L[ℂ] PeriodicSignalL2)
    (hP : ContinuousOn (fun t => periodicCoreModeFilter O
      (periodicCoreSignalFilter O (p₀ t) (p₂ t) ((Q t).restrictScalars ℝ) ((C t).restrictScalars ℝ))) I) :
    ContinuousOn (fun t => periodicCoreComplexFilter O (p₀ t) (p₂ t) (Q t) (C t)) I := by
  let ι := {k // k ∈ O} × Fin 3
  let V := PeriodicCoreEnergySpace O
  let b := EuclideanSpace.basisFun ι ℂ
  let F (t : ℝ) := periodicCoreComplexFilter O (p₀ t) (p₂ t) (Q t) (C t)
  have hvec (i : ι) : ContinuousOn (fun t => F t (b i)) I := by
    simpa only [F, periodicCoreComplexFilter_apply] using
      (periodicCoreEnergyEquiv O).continuous.comp_continuousOn
        (hP.clm_apply (show ContinuousOn (fun _ : ℝ => (periodicCoreEnergyEquiv O).symm (b i)) I from continuousOn_const))
  have hsum : ContinuousOn (fun t => ∑ i : ι, (EuclideanSpace.proj i : V →L[ℂ] ℂ).smulRight (F t (b i))) I := by
    apply continuousOn_finset_sum
    intro i _
    exact ((ContinuousLinearMap.smulRightL ℂ V V) (EuclideanSpace.proj i)).continuous.comp_continuousOn (hvec i)
  have heq (t : ℝ) : F t = ∑ i : ι, (EuclideanSpace.proj i : V →L[ℂ] ℂ).smulRight (F t (b i)) := by
    ext1 x
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply]
    change F t x = ∑ i : ι, x.ofLp i • F t (b i)
    have hx : (∑ i : ι, x.ofLp i • b i) = x := by
      simpa only [b, EuclideanSpace.basisFun_repr] using b.sum_repr x
    calc
      _ = F t (∑ i : ι, x.ofLp i • b i) := congrArg (F t) hx.symm
      _ = _ := by simp only [map_sum, map_smul]
  simpa only [← heq] using hsum

/-- The differentiability assumptions of the core crossing theorem imply
    continuity of the complex filter used in its transposed source test. -/
theorem continuousOn_periodicCoreComplexFilter_of_derivatives
    {I : Set ℝ} (O : Finset WaveVector)
    (p₀ p₂ p'₀ p'₂ : ℝ → WaveVector → ℝ)
    (Q C : ℝ → PeriodicSignalL2 →L[ℂ] PeriodicSignalL2)
    (Q' C' : ℝ → PeriodicSignalL2 →L[ℝ] PeriodicSignalL2)
    (hp : ∀ t ∈ I, ∀ k ∈ O, HasDerivWithinAt (fun q => p₀ q k) (p'₀ t k) I t ∧
      HasDerivWithinAt (fun q => p₂ q k) (p'₂ t k) I t)
    (hQC : ∀ t ∈ I, HasDerivWithinAt (fun q => (Q q).restrictScalars ℝ) (Q' t) I t ∧
      HasDerivWithinAt (fun q => (C q).restrictScalars ℝ) (C' t) I t) :
    ContinuousOn (fun t => periodicCoreComplexFilter O (p₀ t) (p₂ t) (Q t) (C t)) I := by
  apply continuousOn_periodicCoreComplexFilter_of_modeFilter O p₀ p₂ Q C
  intro t ht
  exact (hasDerivWithinAt_periodicCoreModeFilter O (hasDerivWithinAt_periodicCoreSignalFilter O
    (fun k hk => (hp t ht k hk).1) (fun k hk => (hp t ht k hk).2)
    (hQC t ht).1 (hQC t ht).2)).continuousWithinAt

end NavierStokes
