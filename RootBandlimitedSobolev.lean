import AffineBandlimitedRegularity
import AffineC1FourierGradient
import RootSpatialSobolev

open Filter MeasureTheory
open scoped ENNReal ContDiff

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol

/-- Compact Fourier support gives a smooth representative of the root
    snapshot. Its physical (L^6) norm is controlled by the radial
    Fourier gradient, with a constant independent of the band. -/
theorem packetFourierBand_memLp_six_and_eLpNorm_le_radialGradient
    {K : Set V} (hK : IsCompact K) {u : Packet} (hu : u ∈ packetFourierBand K)
    (hgrad : MemLp (radialFourierGradient u) 2 vol) :
    MemLp (u : V → C³) 6 vol ∧
      eLpNorm (u : V → C³) 6 vol ≤ (SNormLESNormFDerivOfEqConst C³ vol 2 : ℝ≥0∞) *
        ENNReal.ofReal (Real.sqrt (3 * ∫ ξ, ‖radialFourierGradient u ξ‖ ^ 2)) := by
  obtain ⟨f, hSmooth, hRep⟩ := packetFourierBand_compact_exists_smoothRepresentative hK hu
  have hf : ContDiff ℝ 1 f := hSmooth.of_le (by simp)
  obtain ⟨hI, hB⟩ := integrable_and_integral_fderiv_normSq_le_radialFourierGradient_C1 hf hRep.symm hgrad
  have hDu : MemLp (fderiv ℝ f) 2 vol :=
    (memLp_two_iff_integrable_sq_norm (hf.continuous_fderiv one_ne_zero).aestronglyMeasurable).2 hI
  obtain ⟨hSix, hSob⟩ :=
    memLp_six_and_eLpNorm_le_fderiv_of_contDiff hf ((Lp.memLp u).ae_eq hRep.symm) hDu
  let g := hDu.toLp (fderiv ℝ f)
  have hSq : ‖g‖ ^ 2 ≤ 3 * ∫ ξ, ‖radialFourierGradient u ξ‖ ^ 2 := by
    rw [← integral_sq_norm_lp_eq]
    refine (integral_congr_ae ?_).trans_le hB
    filter_upwards [hDu.coeFn_toLp] with x hx
    exact congrArg (fun A : V →L[ℝ] C³ => ‖A‖ ^ (2 : ℕ)) hx
  have hGnorm : ‖g‖ ≤ Real.sqrt (3 * ∫ ξ, ‖radialFourierGradient u ξ‖ ^ 2) := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _))]
    exact hSq
  have hDnorm : ENNReal.ofReal ‖g‖ = eLpNorm (fderiv ℝ f) 2 vol := by
    rw [show g = hDu.toLp (fderiv ℝ f) from rfl, Lp.norm_toLp,
      ENNReal.ofReal_toReal hDu.eLpNorm_lt_top.ne]
  refine ⟨hSix.ae_eq hRep, ?_⟩
  rw [eLpNorm_congr_ae hRep.symm]
  exact hSob.trans (mul_le_mul_left' (hDnorm ▸ ENNReal.ofReal_le_ofReal hGnorm) _)

end NavierStokes
