import PeriodicCorePhysicalMixedSource
import PeriodicCoreSourceContinuity

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

/-- Continuity of the source kernel admits independent filters on the two
    Fourier inputs and uses only the output profile on the core band. -/
theorem continuousOn_periodicCoreMixedSourceKernel
    {I : Set ℝ} (O : Finset WaveVector)
    {P Q : ℝ → PeriodicCoreEnergySpace O →L[ℂ] PeriodicCoreEnergySpace O}
    {v : ℝ → WaveVector → ComplexVelocity}
    (hP : ContinuousOn P I) (hQ : ContinuousOn Q I) (hv : ∀ k ∈ O, ContinuousOn (fun t => v t k) I)
    (i : PeriodicSourceIndex) (h₀ : i.1.1 ∈ O) (h₁ : i.2.1 ∈ O) :
    ContinuousOn (fun t => periodicCoreMixedSourceKernel O (P t) (Q t) (v t) i) I := by
  have hkernel (j : PeriodicSourceIndex) :
      ContinuousOn (fun t => fullConvectionSourceKernel O (v t) j) I := by
    let n := j.1.1 + j.2.1
    by_cases hn : n ∈ O
    · have he (t : ℝ) : fullConvectionSourceKernel O (v t) j =
          frequencyUnit * (n j.1.2 : ℂ) * (starRingEnd ℂ) (v t n j.2.2) := by
        rw [fullConvectionSourceKernel, Set.indicator_of_mem
          (show j ∈ {x : PeriodicSourceIndex | x.1.1 + x.2.1 ∈ O} from hn)]
        rfl
      simp_rw [he]
      exact continuousOn_const.mul (Complex.conjCLE.continuous.comp_continuousOn
        ((continuous_apply j.2.2).comp_continuousOn (hv n hn)))
    · have he (t : ℝ) : fullConvectionSourceKernel O (v t) j = 0 :=
        Set.indicator_of_notMem (show j ∉ {x : PeriodicSourceIndex | x.1.1 + x.2.1 ∈ O} from hn) _
      simp_rw [he]
      exact continuousOn_const
  have hbase (x y : {k // k ∈ O} × Fin 3) : ContinuousOn
      (fun t => (starRingEnd ℂ) (fullConvectionSourceKernel O (v t) ((x.1.1, x.2), (y.1.1, y.2)))) I :=
    Complex.conjCLE.continuous.comp_continuousOn (hkernel _)
  have he (t : ℝ) := periodicCoreMixedSourceKernel_apply_of_mem O (P t) (Q t) (v t) i h₀ h₁
  simp_rw [he]
  exact Complex.conjCLE.continuous.comp_continuousOn
    (continuousOn_fourierKernelPullback hP hQ hbase (⟨i.1.1, h₀⟩, i.1.2) (⟨i.2.1, h₁⟩, i.2.2))

theorem continuousOn_periodicCoreMixedSourceTest
    {I : Set ℝ} (O : Finset WaveVector)
    {P Q : ℝ → PeriodicCoreEnergySpace O →L[ℂ] PeriodicCoreEnergySpace O}
    {v : ℝ → WaveVector → ComplexVelocity}
    (hP : ContinuousOn P I) (hQ : ContinuousOn Q I) (hv : ∀ k ∈ O, ContinuousOn (fun t => v t k) I) :
    ContinuousOn (fun t => periodicCoreMixedSourceTest 1 O (P t) (Q t) (v t)) I := by
  simp_rw [periodicCoreMixedSourceTest_eq_finite]
  apply continuousOn_finitePeriodicSourceTest_one
  intro i hi
  exact continuousOn_periodicCoreMixedSourceKernel O hP hQ hv i
    (Finset.mem_product.mp (Finset.mem_product.mp hi).1).1
    (Finset.mem_product.mp (Finset.mem_product.mp hi).2).1

/-- Continuous input filters and detector give a continuous physical test. -/
theorem continuousOn_periodicCorePhysicalMixedSourceTest
    {I J : Set ℝ} (O : Finset WaveVector) (scale origin : ℝ)
    (P Q : ℝ → PeriodicCoreEnergySpace O →L[ℂ] PeriodicCoreEnergySpace O)
    (z : ℝ → PeriodicCoreEnergySpace O)
    (hclock : MapsTo (normalizedTime scale origin) J I)
    (hP : ContinuousOn P I) (hQ : ContinuousOn Q I) (hz : ContinuousOn z I) :
    ContinuousOn (periodicCorePhysicalMixedSourceTest O scale origin P Q z) J := by
  have htest : ContinuousOn (fun t => periodicCoreMixedSourceTest 1 O (P t) (Q t)
      (periodicCoreSourceProfile O scale (z t))) I :=
    continuousOn_periodicCoreMixedSourceTest O hP hQ
      (fun k _ => continuousOn_periodicCoreSourceProfile O scale hz k)
  have hclockc : ContinuousOn (normalizedTime scale origin) J := by
    unfold normalizedTime
    fun_prop
  exact (htest.comp hclockc hclock).const_smul _

end NavierStokes
