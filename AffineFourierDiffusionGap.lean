import AffineAnnularDiffusionGap
import AffineBandlimitedHilbert

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxHeartbeats 4000000 in
/-- Plancherel transfers the affine diffusion symbol's annular gap to
    its physical-space L² pairing. -/
theorem affineMetricDiffusion_fourier_pairing_gap
    {K : Set V} {r E ν κ : ℝ} (A : V ≃L[ℝ] V)
    (hr : 0 ≤ r) (hE : 0 < E) (hframe : ‖A.toContinuousLinearMap‖ ≤ E) (hν : 0 ≤ ν)
    (hbandRadius : ∀ ξ ∈ K, r ≤ ‖ξ‖)
    (hbudget : κ * E ^ 2 ≤ ν * ((2 * Real.pi) ^ 2 * r ^ 2))
    (u v : Packet) (hu : u ∈ packetFourierBand K)
    (hv : ∀ᵐ ξ ∂(volume : Measure V), (𝓕 v : Packet) ξ =
      ((ν * (-affineMetricDiffusionSymbol A ξ) : ℝ) : ℂ) • (𝓕 u : Packet) ξ) :
    κ * ‖u‖ ^ 2 ≤ ⟪u, v⟫_ℝ := by
  let U : Packet := 𝓕 u
  let V' : Packet := 𝓕 v
  have hpt : ∀ᵐ ξ ∂(volume : Measure V),
      κ * ‖U ξ‖ ^ 2 ≤ (⟪U ξ, V' ξ⟫_ℂ).re := by
    filter_upwards [hu, hv] with ξ huξ hvξ
    by_cases hξ : ξ ∈ K
    · have hgap := affineMetricDiffusionSymbol_coercive_on_annulus A ξ hr hE hframe hν (hbandRadius ξ hξ) hbudget
      have hpair : (⟪U ξ, ((ν * (-affineMetricDiffusionSymbol A ξ) : ℝ) : ℂ) • U ξ⟫_ℂ).re =
          (ν * (-affineMetricDiffusionSymbol A ξ)) * ‖U ξ‖ ^ 2 := by
        rw [inner_smul_right, Complex.mul_re]
        simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        exact congrArg (fun z : ℝ => (ν * (-affineMetricDiffusionSymbol A ξ)) * z)
          (inner_self_eq_norm_sq (𝕜 := ℂ) (U ξ))
      change κ * ‖U ξ‖ ^ 2 ≤ (⟪U ξ, (𝓕 v : Packet) ξ⟫_ℂ).re
      rw [hvξ, hpair]
      exact mul_le_mul_of_nonneg_right hgap (sq_nonneg _)
    · have hz : U ξ = 0 := huξ hξ
      simp only [hz, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, inner_zero_left, Complex.zero_re, le_refl]
  have hU : Integrable (fun ξ : V => ‖U ξ‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable U)).mp (Lp.memLp U)
  have hpairI : Integrable (fun ξ : V => (⟪U ξ, V' ξ⟫_ℂ).re) :=
    Complex.reCLM.integrable_comp (L2.integrable_inner U V')
  have hinnerInt : (∫ ξ : V, (⟪U ξ, V' ξ⟫_ℂ).re) = (⟪U, V'⟫_ℂ).re := by
    rw [L2.inner_def]
    exact Complex.reCLM.integral_comp_comm (L2.integrable_inner U V')
  have h := integral_mono_ae (hU.const_mul κ) hpairI hpt
  rw [integral_const_mul, integral_sq_norm_lp_eq, hinnerInt] at h
  have hnorm : ‖U‖ = ‖u‖ := Lp.norm_fourier_eq u
  have hinner : (⟪U, V'⟫_ℂ).re = ⟪u, v⟫_ℝ := by
    change (⟪(𝓕 u : Packet), (𝓕 v : Packet)⟫_ℂ).re = (⟪u, v⟫_ℂ).re
    rw [Lp.inner_fourier_eq]
  simpa only [hnorm, hinner] using h

end NavierStokes
