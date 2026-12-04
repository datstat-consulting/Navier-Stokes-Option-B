import AnnularRecurrentParent
import MaskedOutputCluster

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

/-- The physical finite-input source test produced by an output detector. -/
noncomputable def physicalConvectionDetectorTest
    (J : Finset PeriodicSourceIndex) (E : Finset WaveVector)
    (v : WaveVector → ComplexVelocity) : PhysicalPeriodicSource :=
  finitePeriodicSourceTest 1 J (fullConvectionSourceKernel E v)

theorem physicalConvectionDetectorTest_add
    (J : Finset PeriodicSourceIndex) (E : Finset WaveVector)
    (v w : WaveVector → ComplexVelocity) :
    physicalConvectionDetectorTest J E (v + w) =
      physicalConvectionDetectorTest J E v + physicalConvectionDetectorTest J E w := by
  classical
  have hkernel (z : PeriodicSourceIndex) :
      fullConvectionSourceKernel E (v + w) z =
        fullConvectionSourceKernel E v z + fullConvectionSourceKernel E w z := by
    unfold fullConvectionSourceKernel
    by_cases hz : z.1.1 + z.2.1 ∈ E
    · simp only [Set.indicator_of_mem (show z ∈ {z : PeriodicSourceIndex | z.1.1 + z.2.1 ∈ E} from hz)]
      change frequencyUnit * ((z.1.1 + z.2.1) z.1.2 : ℂ) *
          (starRingEnd ℂ) ((v + w) (z.1.1 + z.2.1) z.2.2) =
        frequencyUnit * ((z.1.1 + z.2.1) z.1.2 : ℂ) *
          (starRingEnd ℂ) (v (z.1.1 + z.2.1) z.2.2) +
        frequencyUnit * ((z.1.1 + z.2.1) z.1.2 : ℂ) *
          (starRingEnd ℂ) (w (z.1.1 + z.2.1) z.2.2)
      simp only [Pi.add_apply, map_add, mul_add]
    · simp [hz]
  simp only [physicalConvectionDetectorTest, finitePeriodicSourceTest_one_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  let weight := (frequencyMagnitude z.1.1 : ℂ) * (frequencyMagnitude z.2.1 : ℂ)
  change ((starRingEnd ℂ) (fullConvectionSourceKernel E (v + w) z) / weight) • physicalPeriodicSourceBasis z =
    ((starRingEnd ℂ) (fullConvectionSourceKernel E v z) / weight) • physicalPeriodicSourceBasis z +
      ((starRingEnd ℂ) (fullConvectionSourceKernel E w z) / weight) • physicalPeriodicSourceBasis z
  rw [hkernel, map_add, add_div, add_smul]

theorem physicalConvectionDetectorTest_smul
    (J : Finset PeriodicSourceIndex) (E : Finset WaveVector)
    (a : ℂ) (v : WaveVector → ComplexVelocity) :
    physicalConvectionDetectorTest J E (a • v) = a • physicalConvectionDetectorTest J E v := by
  classical
  have hkernel (z : PeriodicSourceIndex) :
      fullConvectionSourceKernel E (a • v) z =
        (starRingEnd ℂ) a * fullConvectionSourceKernel E v z := by
    unfold fullConvectionSourceKernel
    by_cases hz : z.1.1 + z.2.1 ∈ E
    · simp only [Set.indicator_of_mem (show z ∈ {z : PeriodicSourceIndex | z.1.1 + z.2.1 ∈ E} from hz)]
      change frequencyUnit * ((z.1.1 + z.2.1) z.1.2 : ℂ) *
          (starRingEnd ℂ) ((a • v) (z.1.1 + z.2.1) z.2.2) =
        (starRingEnd ℂ) a * (frequencyUnit * ((z.1.1 + z.2.1) z.1.2 : ℂ) *
          (starRingEnd ℂ) (v (z.1.1 + z.2.1) z.2.2))
      simp only [Pi.smul_apply, smul_eq_mul, map_mul]
      ring
    · simp [hz]
  simp only [physicalConvectionDetectorTest, finitePeriodicSourceTest_one_eq_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  let weight := (frequencyMagnitude z.1.1 : ℂ) * (frequencyMagnitude z.2.1 : ℂ)
  change ((starRingEnd ℂ) (fullConvectionSourceKernel E (a • v) z) / weight) • physicalPeriodicSourceBasis z =
    a • (((starRingEnd ℂ) (fullConvectionSourceKernel E v z) / weight) • physicalPeriodicSourceBasis z)
  rw [hkernel, map_mul]
  simp only [Complex.conj_conj, mul_div_assoc, mul_smul]

end NavierStokes
