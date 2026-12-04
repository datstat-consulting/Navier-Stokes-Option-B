import RootOverlapDiffusionTime
import RootBandlimitedOrderOneTime

open Filter MeasureTheory Set
open scoped ENNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Packet" => AffinePacketVectorL2

local instance : Fact (1 ≤ (4 / 3 : ℝ≥0∞)) := ⟨by
  apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.div_ne_top (by simp) (by norm_num))).mp
  norm_num [ENNReal.toReal_div]⟩

set_option maxHeartbeats 3500000 in
/-- On a bounded root cylinder, the overlap's compact Fourier band and
    radial gradient budget suffice to construct its physical diffusion.
    The upper frequency radius serves only to construct the coordinates. -/
theorem exists_rootBandlimitedOverlapDiffusion_time_bound
    {μ : Measure ℝ} [IsFiniteMeasure μ] {K : Set V} (hK : IsCompact K)
    {s M D B : ℝ} (hs : 3 / 2 ≤ s) (hM : 0 ≤ M)
    (u : ℝ → Packet) (hu : AEStronglyMeasurable u μ)
    (hband : ∀ᵐ t ∂μ, u t ∈ packetFourierBand K) (hsmall : ∀ᵐ t ∂μ, ‖u t‖ ≤ M)
    (hg : Integrable (fun t => ∫ ξ, ‖radialFourierGradient (u t) ξ‖ ^ 2) μ)
    (hgB : (∫ t, (∫ ξ, ‖radialFourierGradient (u t) ξ‖ ^ 2) ∂μ) ≤ B)
    (A : ℝ → V ≃L[ℝ] V) (hA : ∀ᵐ t ∂μ, ‖(A t).symm.toContinuousLinearMap‖ ≤ D)
    (hAc : Continuous fun t => (A t).symm.toContinuousLinearMap) :
    ∃ Q₁ Q₂ : Packet →L[ℝ] Packet,
      (∀ᵐ t ∂μ, RepresentsFourierSobolev 1 (u t) (Q₁ (u t))) ∧
      (∀ᵐ t ∂μ, RepresentsFourierSobolev 2 (u t) (Q₂ (u t))) ∧
      let R (t : ℝ) := affineBesselMetricDiffusion s (by linarith) (A t) (Q₁ (u t))
      (∀ᵐ t ∂μ, RepresentsFourierSobolev (-s) (affinePhysicalMetricDiffusion (A t) (Q₂ (u t))) (R t)) ∧
      ∃ hR : MemLp R (4 / 3) μ,
        ‖hR.toLp R‖ ≤ ((2 * Real.pi) ^ 2 * (3 * D ^ 2)) *
          Real.sqrt (M * Real.sqrt ((μ univ).toReal * M ^ 2 + ((2 * Real.pi) ^ 2)⁻¹ * B)) *
          (μ univ).toReal ^ (1 / 2 : ℝ) := by
  have hu₂ : MemLp u 2 μ := MemLp.of_bound hu M hsmall
  obtain ⟨Q₁, h₁, hz, _, hzbound⟩ :=
    exists_memLp_two_orderOne_of_radialGradient_budget hK u hu₂ hband hg hgB
  obtain ⟨_, _, Q₂, _, hQ₂⟩ := exists_packetFourierBand_sobolevOperator hK 2
  have h₂ : ∀ᵐ t ∂μ, RepresentsFourierSobolev 2 (u t) (Q₂ (u t)) :=
    hband.mono fun t ht => hQ₂ (u t) ht
  let z (t : ℝ) := Q₁ (u t)
  let R (t : ℝ) := affineBesselMetricDiffusion s (by linarith) (A t) (z t)
  have hm : AEStronglyMeasurable R μ := by
    let eval (b : ℝ × Packet) := affineBesselMetricDiffusion s (by linarith) (A b.1) b.2
    have hAc' := continuous_affineBesselMetricDiffusion (by linarith : 1 ≤ s) hAc
    have he : Continuous eval := (hAc'.comp continuous_fst).clm_apply continuous_snd
    have hz' : AEStronglyMeasurable z μ := hz.aestronglyMeasurable
    have hpath : AEStronglyMeasurable (fun t : ℝ => (t, z t)) μ :=
      continuous_id.aestronglyMeasurable.prodMk hz'
    change AEStronglyMeasurable (eval ∘ fun t : ℝ => (t, z t)) μ
    exact he.comp_aestronglyMeasurable hpath
  obtain ⟨hR, hRbound⟩ := exists_rootOverlapDiffusion_time_bound hs hM u z hsmall hz h₁ A hA hm
  refine ⟨Q₁, Q₂, h₁, h₂, ?_, hR, hRbound.trans ?_⟩
  · filter_upwards [h₁, h₂] with t ht₁ ht₂
    exact represents_affineBesselMetricDiffusion_of_orderTwo (by linarith : 1 ≤ s) (A t) ht₁ ht₂
  have huInt := (memLp_two_iff_integrable_sq_norm hu).mp hu₂
  have huBound : ‖hu₂.toLp u‖ ^ 2 ≤ (μ univ).toReal * M ^ 2 := by
    rw [← integral_sq_norm_lp_eq]
    calc
      _ = ∫ t, ‖u t‖ ^ 2 ∂μ := integral_congr_ae (hu₂.coeFn_toLp.mono fun _ ht => by rw [ht])
      _ ≤ ∫ _, M ^ 2 ∂μ := integral_mono_ae huInt (integrable_const _) (hsmall.mono fun _ ht =>
        pow_le_pow_left₀ (norm_nonneg _) ht 2)
      _ = _ := by simp [Measure.real_def]
  have hzNorm : ‖hz.toLp z‖ ≤ Real.sqrt ((μ univ).toReal * M ^ 2 + ((2 * Real.pi) ^ 2)⁻¹ * B) :=
    Real.le_sqrt_of_sq_le (hzbound.trans (add_le_add huBound le_rfl))
  have hroot := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hzNorm hM)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hroot (by positivity)) (by positivity)

end NavierStokes
