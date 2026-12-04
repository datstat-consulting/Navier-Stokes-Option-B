import AffineBandlimitedRegularity
import AffineFourierSobolevGradient

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol

/-- For the order-one Bessel coordinate, Plancherel separates the
    velocity norm and the squared Fourier gradient. -/
theorem RepresentsFourierSobolev.norm_sq_eq_one_radialGradient
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {u z : Lp F 2 vol} (hz : RepresentsFourierSobolev 1 u z) :
    ‖z‖ ^ 2 = ‖u‖ ^ 2 +
      ((2 * Real.pi) ^ 2)⁻¹ * (∫ ξ, ‖radialFourierGradient u ξ‖ ^ 2) := by
  let U : Lp F 2 vol := 𝓕 u
  let c : ℝ := 2 * Real.pi
  have hc : 0 < c := by dsimp only [c]; positivity
  have hci : (c ^ 2)⁻¹ * c ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero _ hc.ne')
  have hweight (ξ : V) : annularSobolevWeight 1 ξ ^ 2 = 1 + ‖ξ‖ ^ 2 := by
    unfold annularSobolevWeight
    rw [show (1 : ℝ) / 2 = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (by positivity)]
  have hgradient (ξ : V) :
      ‖radialFourierGradient u ξ‖ ^ 2 = c ^ 2 * (‖ξ‖ ^ 2 * ‖U ξ‖ ^ 2) := by
    change ‖((c * ‖ξ‖ : ℝ) : ℂ) • U ξ‖ ^ 2 = _
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hc.le (norm_nonneg _))]
    ring
  have hpoint : (fun ξ => ‖z ξ‖ ^ 2) =ᵐ[vol]
      fun ξ => ‖U ξ‖ ^ 2 + (c ^ 2)⁻¹ * ‖radialFourierGradient u ξ‖ ^ 2 := by
    filter_upwards [hz] with ξ hξ
    rw [hξ, norm_smul, Real.norm_of_nonneg (annularSobolevWeight_pos 1 ξ).le,
      mul_pow, hweight, hgradient, ← mul_assoc, hci, one_mul, add_mul, one_mul]
  have hU : Integrable (fun ξ => ‖U ξ‖ ^ 2) vol :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable U)).mp (Lp.memLp U)
  have hg := (hz.radialGradient_bound le_rfl).1
  have hgInt : Integrable (fun ξ => ‖radialFourierGradient u ξ‖ ^ 2) vol :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  calc
    ‖z‖ ^ 2 = ∫ ξ, ‖z ξ‖ ^ 2 := (integral_sq_norm_lp_eq z).symm
    _ = ∫ ξ, (‖U ξ‖ ^ 2 + (c ^ 2)⁻¹ * ‖radialFourierGradient u ξ‖ ^ 2) :=
      integral_congr_ae hpoint
    _ = ‖u‖ ^ 2 + (c ^ 2)⁻¹ * (∫ ξ, ‖radialFourierGradient u ξ‖ ^ 2) := by
      rw [integral_add hU (hgInt.const_mul _), integral_const_mul, integral_sq_norm_lp_eq]
      change ‖(𝓕 u : Lp F 2 vol)‖ ^ 2 + _ = _
      rw [Lp.norm_fourier_eq]

private theorem norm_toLp_two_sq_eq_integral
    {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F] {μ : Measure X}
    {f : X → F} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ t, ‖f t‖ ^ 2 ∂μ := by
  rw [← integral_sq_norm_lp_eq (hf.toLp f)]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun _ ht => congrArg (fun x : F => ‖x‖ ^ 2) ht)

set_option maxHeartbeats 700000 in
/-- A compact Fourier band supplies one order-one coordinate operator
    for the time path. Its time estimate uses the actual velocity norm
    and radial gradient budget. -/
theorem exists_memLp_two_orderOne_of_radialGradient_budget
    {T : Type*} [MeasurableSpace T] {μ : Measure T} {K : Set V} (hK : IsCompact K)
    (u : T → Packet) (hu : MemLp u 2 μ) (hband : ∀ᵐ t ∂μ, u t ∈ packetFourierBand K)
    {B : ℝ} (hgInt : Integrable (fun t => ∫ ξ, ‖radialFourierGradient (u t) ξ‖ ^ 2) μ)
    (hgBound : (∫ t, (∫ ξ, ‖radialFourierGradient (u t) ξ‖ ^ 2) ∂μ) ≤ B) :
    ∃ Q : Packet →L[ℝ] Packet,
      let z (t : T) := Q (u t)
      (∀ᵐ t ∂μ, RepresentsFourierSobolev 1 (u t) (z t)) ∧
      ∃ hz : MemLp z 2 μ,
        ‖hz.toLp z‖ ^ 2 = ‖hu.toLp u‖ ^ 2 +
          ((2 * Real.pi) ^ 2)⁻¹ * (∫ t, (∫ ξ, ‖radialFourierGradient (u t) ξ‖ ^ 2) ∂μ) ∧
        ‖hz.toLp z‖ ^ 2 ≤ ‖hu.toLp u‖ ^ 2 + ((2 * Real.pi) ^ 2)⁻¹ * B := by
  obtain ⟨_, _, Q, _, hQ⟩ := exists_packetFourierBand_sobolevOperator hK 1
  let z (t : T) := Q (u t)
  let g (t : T) := ∫ ξ, ‖radialFourierGradient (u t) ξ‖ ^ 2
  let c : ℝ := ((2 * Real.pi) ^ 2)⁻¹
  have hc : 0 ≤ c := inv_nonneg.mpr (sq_nonneg _)
  have hz : MemLp z 2 μ := Q.comp_memLp' hu
  have hrep : ∀ᵐ t ∂μ, RepresentsFourierSobolev 1 (u t) (z t) :=
    hband.mono fun t ht => hQ (u t) ht
  have huInt : Integrable (fun t => ‖u t‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have hEq : ‖hz.toLp z‖ ^ 2 = ‖hu.toLp u‖ ^ 2 + c * (∫ t, g t ∂μ) := by
    calc
      _ = ∫ t, ‖z t‖ ^ 2 ∂μ := norm_toLp_two_sq_eq_integral hz
      _ = ∫ t, (‖u t‖ ^ 2 + c * g t) ∂μ :=
        integral_congr_ae (hrep.mono fun _ ht => ht.norm_sq_eq_one_radialGradient)
      _ = _ := by
        rw [integral_add huInt (hgInt.const_mul c), integral_const_mul,
          ← norm_toLp_two_sq_eq_integral hu]
  exact ⟨Q, hrep, hz, hEq,
    hEq.trans_le (add_le_add le_rfl (mul_le_mul_of_nonneg_left hgBound hc))⟩

end NavierStokes
