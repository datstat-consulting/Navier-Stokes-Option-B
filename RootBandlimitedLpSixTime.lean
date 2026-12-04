import RootBandlimitedLpSix
import AffineBandlimitedHilbert
import LacunaryCompactness

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
local notation "LpSix" => Lp C³ 6 vol

local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
noncomputable local instance : NormedSpace ℝ C³ := NormedSpace.complexToReal
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

/-- The compact-band spatial embedding gives the same velocity in
    `L²` time and `L⁶` space. Its time bound uses the radial gradient
    budget and a constant independent of the Fourier band. -/
theorem exists_memLp_two_lpSix_of_radialGradient_budget
    {T : Type*} [MeasurableSpace T] {μ : Measure T}
    {K : Set V} (hK : IsCompact K) (u : T → packetFourierBand K) (hu : AEStronglyMeasurable u μ)
    {B : ℝ}
    (hi : Integrable (fun t => ∫ ξ, ‖radialFourierGradient (u t : Packet) ξ‖ ^ 2) μ)
    (hbudget : (∫ t, (∫ ξ, ‖radialFourierGradient (u t : Packet) ξ‖ ^ 2) ∂μ) ≤ B) :
    ∃ w : T → LpSix,
      (∀ t, (w t : V → C³) =ᵐ[vol] ((u t : Packet) : V → C³)) ∧
      ∃ hw : MemLp w 2 μ,
        ‖hw.toLp w‖ ≤ (SNormLESNormFDerivOfEqConst C³ vol 2 : ℝ) * Real.sqrt (3 * B) := by
  obtain ⟨_, _, A, _, hrep, hpoint⟩ := exists_packetFourierBand_toLpSix hK
  let w := fun t => A (u t)
  let c : ℝ := SNormLESNormFDerivOfEqConst C³ vol 2
  let g : T → ℝ := fun t => ∫ ξ, ‖radialFourierGradient (u t : Packet) ξ‖ ^ 2
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hg (t : T) : 0 ≤ g t := integral_nonneg (fun _ => sq_nonneg _)
  have hB : 0 ≤ B := (integral_nonneg hg).trans hbudget
  have hmeas : AEStronglyMeasurable w μ := A.continuous.comp_aestronglyMeasurable hu
  have hsquare (t : T) : ‖w t‖ ^ 2 ≤ (c ^ 2 * 3) * g t := by
    calc
      _ ≤ (c * Real.sqrt (3 * g t)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hpoint (u t)) 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) (hg t)), mul_assoc]
  have hmajor : Integrable (fun t => (c ^ 2 * 3) * g t) μ := hi.const_mul _
  have hint : Integrable (fun t => ‖w t‖ ^ 2) μ := hmajor.mono' (hmeas.norm.pow 2)
    (ae_of_all μ fun t => (Real.norm_of_nonneg (sq_nonneg ‖w t‖)).trans_le (hsquare t))
  have hw : MemLp w 2 μ := (memLp_two_iff_integrable_sq_norm hmeas).mpr hint
  have heq : ‖hw.toLp w‖ ^ 2 = ∫ t, ‖w t‖ ^ 2 ∂μ := by
    rw [← integral_sq_norm_lp_eq (hw.toLp w)]
    exact integral_congr_ae (hw.coeFn_toLp.mono fun t ht => congrArg (fun v : LpSix => ‖v‖ ^ 2) ht)
  refine ⟨w, fun t => hrep (u t), hw, ?_⟩
  change ‖hw.toLp w‖ ≤ c * Real.sqrt (3 * B)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (Real.sqrt_nonneg _))).mp
  rw [heq, mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) hB)]
  calc
    _ ≤ ∫ t, (c ^ 2 * 3) * g t ∂μ := integral_mono hint hmajor hsquare
    _ ≤ (c ^ 2 * 3) * B := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hbudget (by positivity)
    _ = _ := mul_assoc _ _ _

/-- Ambient `L²` measurability and common compact Fourier support supply
    the same time readout for an almost-everywhere band-limited family. -/
theorem exists_memLp_two_lpSix_of_ae_band_radialGradient_budget
    {T : Type*} [MeasurableSpace T] {μ : Measure T}
    {K : Set V} (hK : IsCompact K) (u : T → Packet) (hu : AEStronglyMeasurable u μ)
    (hband : ∀ᵐ t ∂μ, u t ∈ packetFourierBand K) {B : ℝ}
    (hi : Integrable (fun t => ∫ ξ, ‖radialFourierGradient (u t) ξ‖ ^ 2) μ)
    (hbudget : (∫ t, (∫ ξ, ‖radialFourierGradient (u t) ξ‖ ^ 2) ∂μ) ≤ B) :
    ∃ w : T → LpSix,
      (∀ᵐ t ∂μ, (w t : V → C³) =ᵐ[vol] (u t : V → C³)) ∧
      ∃ hw : MemLp w 2 μ,
        ‖hw.toLp w‖ ≤ (SNormLESNormFDerivOfEqConst C³ vol 2 : ℝ) * Real.sqrt (3 * B) := by
  let M := packetFourierBand K
  letI : CompleteSpace M := packetFourierBand_completeSpace hK.isClosed.measurableSet
  let P := M.starProjection
  let v (t : T) : M := ⟨P (u t), M.starProjection_apply_mem (u t)⟩
  have hv : AEStronglyMeasurable v μ :=
    (P.continuous.subtype_mk (fun x => M.starProjection_apply_mem x)).comp_aestronglyMeasurable hu
  have hsame : ∀ᵐ t ∂μ, (v t : Packet) = u t := hband.mono fun _ ht =>
    (Submodule.starProjection_eq_self_iff).2 ht
  have henergy : (fun t => ∫ ξ, ‖radialFourierGradient (v t : Packet) ξ‖ ^ 2) =ᵐ[μ]
      fun t => ∫ ξ, ‖radialFourierGradient (u t) ξ‖ ^ 2 := by
    filter_upwards [hsame] with t ht
    rw [ht]
  obtain ⟨w, hw, hwLp, hnorm⟩ := exists_memLp_two_lpSix_of_radialGradient_budget hK v hv
    (hi.congr henergy.symm) ((integral_congr_ae henergy).trans_le hbudget)
  refine ⟨w, ?_, hwLp, hnorm⟩
  filter_upwards [hsame] with t ht
  rw [← ht]
  exact hw t

end NavierStokes
