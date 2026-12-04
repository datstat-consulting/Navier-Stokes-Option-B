import PeriodicFullSourceOutputSupport
import GalerkinTails

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NavierStokes

/-- Exhaust both input frequency lattices by finite boxes. -/
noncomputable def periodicSourceIndexBox (n : ℕ) : Finset PeriodicSourceIndex :=
  ((waveBox n).product (Finset.univ : Finset (Fin 3))).product
    ((waveBox n).product (Finset.univ : Finset (Fin 3)))

theorem tendsto_periodicSourceIndexBox : Tendsto periodicSourceIndexBox atTop atTop := by
  apply tendsto_atTop.mpr
  intro J
  filter_upwards [(eventually_all_finset J).mpr fun z _ =>
    (eventually_mem_waveBox z.1.1).and (eventually_mem_waveBox z.2.1)] with n hn
  intro z hz
  have h := hn z hz
  change z ∈ ((waveBox n).product (Finset.univ : Finset (Fin 3))).product
    ((waveBox n).product (Finset.univ : Finset (Fin 3)))
  exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨h.1, Finset.mem_univ _⟩,
    Finset.mem_product.mpr ⟨h.2, Finset.mem_univ _⟩⟩

/-- Coordinatewise almost-everywhere strongly measurable kernels give an
    almost-everywhere strongly measurable full source test. -/
theorem aestronglyMeasurable_periodicSourceTest_of_kernel
    {μ : Measure ℝ} (H : ℝ → PeriodicSourceIndex → ℂ)
    (hH : ∀ t, Summable (periodicSourceKernelWeight (H t)))
    (hcoord : ∀ z, AEStronglyMeasurable (fun t => H t z) μ) :
    AEStronglyMeasurable (fun t => periodicSourceTest zero_lt_one (H t) (hH t)) μ := by
  classical
  let J := periodicSourceIndexBox
  have hfinite (n : ℕ) : AEStronglyMeasurable
      (fun t => (finitePeriodicSourceTest 1 (J n) (H t) : PhysicalPeriodicSource)) μ := by
    have hterm (z : PeriodicSourceIndex) : AEStronglyMeasurable (fun t =>
        ((starRingEnd ℂ) (H t z) /
          ((frequencyMagnitude z.1.1 : ℂ) * (frequencyMagnitude z.2.1 : ℂ))) •
            physicalPeriodicSourceBasis z) μ := by
      simpa only [div_eq_mul_inv] using
        (((Complex.conjCLE.continuous.comp_aestronglyMeasurable (hcoord z)).mul
          aestronglyMeasurable_const).smul aestronglyMeasurable_const)
    have hs := Finset.aestronglyMeasurable_sum (J n) (fun z _ => hterm z)
    apply hs.congr
    filter_upwards with t
    rw [finitePeriodicSourceTest_one_eq_sum]
    simp only [Finset.sum_apply]
    rfl
  have hlim (t : ℝ) : Tendsto (fun n => (finitePeriodicSourceTest 1 (J n) (H t) : PhysicalPeriodicSource))
      atTop (𝓝 (periodicSourceTest zero_lt_one (H t) (hH t))) :=
    (tendsto_finitePeriodicSourceTest zero_lt_one (H t) (hH t)).comp tendsto_periodicSourceIndexBox
  exact aestronglyMeasurable_of_tendsto_ae atTop hfinite (Eventually.of_forall hlim)

end NavierStokes
