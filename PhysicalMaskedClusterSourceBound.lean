import MaskedClusterSourceSectorBound
import PhysicalMaskedOutputCluster

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

/-- The normalized sector source bounds imply the physical source bound
    required by the short-window ownership registry. -/
theorem physicalMaskedOutputCluster_sourceBound
    {ι ρ : Type*} [DecidableEq ι] {scale origin : ℝ} {μ : Measure ℝ}
    (hscale : 0 < scale) (J : Finset PeriodicSourceIndex) (E : Finset WaveVector)
    (primary : Finset ι) (sectors : Finset ρ) (intervals : ι → Set ℝ)
    (coeff : ι → ℂ) (G : ι → ρ → ℝ → WaveVector → ComplexVelocity)
    (C : ℝ) (hC : 0 ≤ C) (M : ℕ)
    (hcoeff : ∑ i ∈ primary, ‖coeff i‖ ^ 2 ≤ 1)
    (hoverlap : ∀ᵐ t ∂μ,
      (primary.filter (fun i => normalizedTime scale origin t ∈ intervals i)).card ≤ M)
    (hsector : ∀ᵐ t ∂μ, ∀ i ∈ primary, normalizedTime scale origin t ∈ intervals i → ∀ j ∈ sectors,
      ‖physicalConvectionDetectorTest J E (G i j (normalizedTime scale origin t))‖ ≤ C / scale) :
    ∀ᵐ t ∂μ, ‖(scale : ℂ) • finitePeriodicSourceTest 1 J
      (fullConvectionSourceKernel E (physicalMaskedOutputCluster scale origin primary sectors intervals coeff G t))‖ ≤
      scale * ((sectors.card : ℝ) * C * Real.sqrt M) := by
  filter_upwards [hoverlap, hsector] with t ht hs
  have hpoint := norm_physicalConvectionDetectorTest_maskedCluster_le J E primary sectors intervals coeff G
    (normalizedTime scale origin t) (C / scale) M (div_nonneg hC hscale.le) hcoeff ht hs
  have heq : physicalMaskedOutputCluster scale origin primary sectors intervals coeff G t =
      (scale : ℂ) • (fun k => maskedOutputCluster primary sectors intervals coeff G (normalizedTime scale origin t) k) := by
    funext k
    rfl
  change ‖(scale : ℂ) • physicalConvectionDetectorTest J E
    (physicalMaskedOutputCluster scale origin primary sectors intervals coeff G t)‖ ≤ _
  rw [heq, physicalConvectionDetectorTest_smul, norm_smul, norm_smul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hscale]
  calc
    scale * (scale * ‖physicalConvectionDetectorTest J E
        (fun k => maskedOutputCluster primary sectors intervals coeff G (normalizedTime scale origin t) k)‖) ≤
        scale * (scale * ((sectors.card : ℝ) * (C / scale) * Real.sqrt M)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpoint hscale.le) hscale.le
    _ = scale * ((sectors.card : ℝ) * C * Real.sqrt M) := by field_simp [hscale.ne'] <;> ring

end NavierStokes

