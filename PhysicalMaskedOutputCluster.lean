import MaskedOutputCluster

open Filter MeasureTheory Set
open scoped Classical

namespace NavierStokes

/-- The physical-time form of a normalized ownership-masked detector. -/
noncomputable def physicalMaskedOutputCluster {ι ρ : Type*} [DecidableEq ι]
    (scale origin : ℝ) (primary : Finset ι) (sectors : Finset ρ) (intervals : ι → Set ℝ)
    (coeff : ι → ℂ) (G : ι → ρ → ℝ → WaveVector → ComplexVelocity)
    (t : ℝ) (k : WaveVector) : ComplexVelocity :=
  (scale : ℂ) • maskedOutputCluster primary sectors intervals coeff G (normalizedTime scale origin t) k

/-- Time normalization and physical scaling recover the original detector. -/
theorem physicalMaskedOutputCluster_represent {ι ρ : Type*} [DecidableEq ι]
    {scale : ℝ} (hscale : 0 < scale) (origin : ℝ)
    (primary : Finset ι) (sectors : Finset ρ) (intervals : ι → Set ℝ)
    (coeff : ι → ℂ) (G : ι → ρ → ℝ → WaveVector → ComplexVelocity)
    (τ : ℝ) (k : WaveVector) :
    ((scale : ℂ)⁻¹) • physicalMaskedOutputCluster scale origin primary sectors intervals coeff G
      (physicalTime scale origin τ) k = maskedOutputCluster primary sectors intervals coeff G τ k := by
  have htime : normalizedTime scale origin (physicalTime scale origin τ) = τ := by
    unfold normalizedTime physicalTime
    field_simp [hscale.ne']
    <;> ring
  have hc : (scale : ℂ) ≠ 0 := by exact_mod_cast hscale.ne'
  simp only [physicalMaskedOutputCluster, htime, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- Measurable sector tests and ownership intervals give a measurable
    physical-time detector, without smoothing the ownership indicators. -/
theorem physicalMaskedOutputCluster_aestronglyMeasurable {ι ρ : Type*} [DecidableEq ι]
    {scale origin : ℝ} {μ : Measure ℝ}
    (primary : Finset ι) (sectors : Finset ρ) (intervals : ι → Set ℝ)
    (coeff : ι → ℂ) (G : ι → ρ → ℝ → WaveVector → ComplexVelocity) (k : WaveVector)
    (hinterval : ∀ i ∈ primary, MeasurableSet (intervals i))
    (hG : ∀ i ∈ primary, ∀ j ∈ sectors,
      AEStronglyMeasurable (fun t => G i j (normalizedTime scale origin t) k) μ) :
    AEStronglyMeasurable (fun t => physicalMaskedOutputCluster scale origin primary sectors intervals coeff G t k) μ := by
  let H (i : ι) (j : ρ) (t : ℝ) := G i j (normalizedTime scale origin t)
  let J (i : ι) := (normalizedTime scale origin) ⁻¹' intervals i
  have htime : Continuous (normalizedTime scale origin) := by unfold normalizedTime; fun_prop
  have hJ : ∀ i ∈ primary, MeasurableSet (J i) := fun i hi => (hinterval i hi).preimage htime.measurable
  have hmask := aestronglyMeasurable_maskedOutputCluster primary sectors J coeff H k hJ hG
  have heq (t : ℝ) : maskedOutputCluster primary sectors J coeff H t k =
      maskedOutputCluster primary sectors intervals coeff G (normalizedTime scale origin t) k := by
    rfl
  have hc : AEStronglyMeasurable (fun t => maskedOutputCluster primary sectors intervals coeff G
      (normalizedTime scale origin t) k) μ := by
    apply hmask.congr
    filter_upwards with t
    exact heq t
  simpa only [physicalMaskedOutputCluster, Pi.smul_apply] using hc.const_smul (scale : ℂ)

/-- Solenoidal sector outputs remain solenoidal after ownership masking
    and physical rescaling. -/
theorem waveDot_physicalMaskedOutputCluster_eq_zero {ι ρ : Type*} [DecidableEq ι]
    (scale origin : ℝ) (primary : Finset ι) (sectors : Finset ρ) (intervals : ι → Set ℝ)
    (coeff : ι → ℂ) (G : ι → ρ → ℝ → WaveVector → ComplexVelocity)
    (t : ℝ) (k : WaveVector)
    (hsol : ∀ i ∈ primary, normalizedTime scale origin t ∈ intervals i → ∀ j ∈ sectors,
      waveDot k (G i j (normalizedTime scale origin t) k) = 0) :
    waveDot k (physicalMaskedOutputCluster scale origin primary sectors intervals coeff G t k) = 0 := by
  classical
  have hsumI (F : Finset ι) (v : ι → ComplexVelocity) :
      waveDot k (∑ a ∈ F, v a) = ∑ a ∈ F, waveDot k (v a) := by
    simp only [waveDot, Finset.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hsumJ (F : Finset ρ) (v : ρ → ComplexVelocity) :
      waveDot k (∑ a ∈ F, v a) = ∑ a ∈ F, waveDot k (v a) := by
    simp only [waveDot, Finset.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [physicalMaskedOutputCluster, waveDot_smul]
  unfold maskedOutputCluster
  rw [hsumI]
  have hz : (∑ i ∈ primary.filter (fun i => normalizedTime scale origin t ∈ intervals i),
      waveDot k (coeff i • ∑ j ∈ sectors, G i j (normalizedTime scale origin t) k)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [waveDot_smul, hsumJ]
    have hi' := Finset.mem_filter.mp hi
    simp only [Finset.sum_eq_zero (fun j hj => hsol i hi'.1 hi'.2 j hj), mul_zero]
  rw [hz, mul_zero]

end NavierStokes
