import PeriodicCoreSourceRegistry

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

/-- The two adjoint operations in the transposed finite-dimensional kernel
    preserve continuity in the input filters and the output profile. -/
theorem continuousOn_fourierKernelPullback
    {ι : Type*} [Fintype ι] {I : Set ℝ}
    {P Q : ℝ → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι}
    {H : ℝ → ι → ι → ℂ} (hP : ContinuousOn P I) (hQ : ContinuousOn Q I)
    (hH : ∀ i j, ContinuousOn (fun t => H t i j) I) (i j : ι) :
    ContinuousOn (fun t => fourierKernelPullback (P t) (Q t) (H t) i j) I := by
  have hPadj : ContinuousOn (fun t => (P t).adjoint) I :=
    ContinuousLinearMap.adjoint.continuous.comp_continuousOn hP
  have hQadj : ContinuousOn (fun t => (Q t).adjoint) I :=
    ContinuousLinearMap.adjoint.continuous.comp_continuousOn hQ
  have hcol (k : ι) : ContinuousOn
      (fun t => (WithLp.toLp 2 (fun l => H t l k) : EuclideanSpace ℂ ι)) I :=
    (PiLp.continuous_toLp 2 (fun _ : ι => ℂ)).comp_continuousOn
      (continuousOn_pi.mpr fun l => hH l k)
  have hleft (k : ι) : ContinuousOn
      (fun t => ((P t).adjoint (WithLp.toLp 2 (fun l => H t l k))).ofLp i) I :=
    (EuclideanSpace.proj i).continuous.comp_continuousOn (hPadj.clm_apply (hcol k))
  have hrow : ContinuousOn
      (fun t => (WithLp.toLp 2 (fun k => ((P t).adjoint
        (WithLp.toLp 2 (fun l => H t l k))).ofLp i) : EuclideanSpace ℂ ι)) I :=
    (PiLp.continuous_toLp 2 (fun _ : ι => ℂ)).comp_continuousOn
      (continuousOn_pi.mpr hleft)
  change ContinuousOn (fun t => ((Q t).adjoint (WithLp.toLp 2 (fun k =>
    ((P t).adjoint (WithLp.toLp 2 (fun l => H t l k))).ofLp i))).ofLp j) I
  exact (EuclideanSpace.proj j).continuous.comp_continuousOn (hQadj.clm_apply hrow)

/-- Continuity of the source kernel keeps the same core filter on both
    Fourier inputs and uses only the output profile on the core band. -/
theorem continuousOn_periodicCoreSourceKernel
    {I : Set ℝ} (O : Finset WaveVector)
    {P : ℝ → PeriodicCoreEnergySpace O →L[ℂ] PeriodicCoreEnergySpace O}
    {v : ℝ → WaveVector → ComplexVelocity}
    (hP : ContinuousOn P I) (hv : ∀ k ∈ O, ContinuousOn (fun t => v t k) I)
    (i : PeriodicSourceIndex) (h₀ : i.1.1 ∈ O) (h₁ : i.2.1 ∈ O) :
    ContinuousOn (fun t => periodicCoreSourceKernel O (P t) (v t) i) I := by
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
  have he (t : ℝ) := periodicCoreSourceKernel_apply_of_mem O (P t) (v t) i h₀ h₁
  simp_rw [he]
  exact Complex.conjCLE.continuous.comp_continuousOn
    (continuousOn_fourierKernelPullback hP hP hbase (⟨i.1.1, h₀⟩, i.1.2) (⟨i.2.1, h₁⟩, i.2.2))

theorem continuousOn_periodicCoreConvectionSourceTest
    {I : Set ℝ} (O : Finset WaveVector)
    {P : ℝ → PeriodicCoreEnergySpace O →L[ℂ] PeriodicCoreEnergySpace O}
    {v : ℝ → WaveVector → ComplexVelocity}
    (hP : ContinuousOn P I) (hv : ∀ k ∈ O, ContinuousOn (fun t => v t k) I) :
    ContinuousOn (fun t => periodicCoreConvectionSourceTest 1 O (P t) (v t)) I := by
  simp_rw [periodicCoreConvectionSourceTest_eq_finite]
  apply continuousOn_finitePeriodicSourceTest_one
  intro i hi
  exact continuousOn_periodicCoreSourceKernel O hP hv i
    (Finset.mem_product.mp (Finset.mem_product.mp hi).1).1
    (Finset.mem_product.mp (Finset.mem_product.mp hi).2).1

theorem continuousOn_periodicCoreSourceProfile
    {I : Set ℝ} (O : Finset WaveVector) (scale : ℝ)
    {z : ℝ → PeriodicCoreEnergySpace O} (hz : ContinuousOn z I) (k : WaveVector) :
    ContinuousOn (fun t => periodicCoreSourceProfile O scale (z t) k) I := by
  have hx : ContinuousOn (fun t => (periodicCoreEnergyEquiv O).symm (z t)) I :=
    (periodicCoreEnergyEquiv O).symm.continuous.comp_continuousOn hz
  have hm : ContinuousOn (fun t => modeValue O ((periodicCoreEnergyEquiv O).symm (z t)) k) I := by
    by_cases hk : k ∈ O
    · simpa only [modeValue, dif_pos hk, Function.comp_apply] using
        (continuous_apply ⟨k, hk⟩).comp_continuousOn hx
    · simpa only [modeValue, dif_neg hk] using
        (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ComplexVelocity)) I)
  exact ((smooth_lerayMode k).continuous.comp_continuousOn hm).const_smul _

/-- Continuity of the physical-time source test follows from continuity of
    the core filter and backward adjoint on the normalized time interval. -/
theorem continuousOn_periodicCorePhysicalSourceTest
    {I J : Set ℝ} (O : Finset WaveVector) (scale origin : ℝ)
    (p₀ p₂ : ℝ → WaveVector → ℝ) (Q C : ℝ → PeriodicSignalL2 →L[ℂ] PeriodicSignalL2)
    (z : ℝ → PeriodicCoreEnergySpace O)
    (hclock : MapsTo (normalizedTime scale origin) J I)
    (hP : ContinuousOn (fun t => periodicCoreComplexFilter O (p₀ t) (p₂ t) (Q t) (C t)) I)
    (hz : ContinuousOn z I) :
    ContinuousOn (periodicCorePhysicalSourceTest O scale origin p₀ p₂ Q C z) J := by
  have htest : ContinuousOn (fun t => periodicCoreConvectionSourceTest 1 O
      (periodicCoreComplexFilter O (p₀ t) (p₂ t) (Q t) (C t))
      (periodicCoreSourceProfile O scale (z t))) I :=
    continuousOn_periodicCoreConvectionSourceTest O hP
      (fun k _ => continuousOn_periodicCoreSourceProfile O scale hz k)
  have hclockc : ContinuousOn (normalizedTime scale origin) J := by
    unfold normalizedTime
    fun_prop
  exact (htest.comp hclockc hclock).const_smul _

end NavierStokes
