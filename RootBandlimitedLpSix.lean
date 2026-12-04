import RootBandlimitedSobolev
import AffineFourierSobolevGradient

open Filter MeasureTheory Set
open scoped ENNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
local notation "LpSix" => Lp C³ 6 vol

local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
noncomputable local instance : NormedSpace ℝ C³ := NormedSpace.complexToReal

set_option maxHeartbeats 3200000 in
/-- The (L^6) representative is a bounded linear map on a compact
    Fourier band. Each slice retains the gradient bound independently
    of the norm of the embedding. -/
theorem exists_packetFourierBand_toLpSix {K : Set V} (hK : IsCompact K) :
    ∃ M ≥ (0 : ℝ), ∃ A : packetFourierBand K →L[ℝ] LpSix,
      (∀ u : packetFourierBand K, ‖A u‖ ≤ M * ‖u‖) ∧
      (∀ u : packetFourierBand K, (A u : V → C³) =ᵐ[vol] ((u : Packet) : V → C³)) ∧
      ∀ u : packetFourierBand K, ‖A u‖ ≤ (SNormLESNormFDerivOfEqConst C³ vol 2 : ℝ) *
        Real.sqrt (3 * ∫ ξ, ‖radialFourierGradient (u : Packet) ξ‖ ^ 2) := by
  obtain ⟨C, hC, B, hB, hrep⟩ := exists_packetFourierBand_sobolevOperator hK 1
  let hgrad (u : packetFourierBand K) := (hrep (u : Packet) u.property).radialGradient_bound le_rfl
  let hSix (u : packetFourierBand K) :=
    packetFourierBand_memLp_six_and_eLpNorm_le_radialGradient hK u.property (hgrad u).1
  let A₀ (u : packetFourierBand K) : LpSix := (hSix u).1.toLp ((u : Packet) : V → C³)
  have hAe (u : packetFourierBand K) : (A₀ u : V → C³) =ᵐ[vol] ((u : Packet) : V → C³) :=
    (hSix u).1.coeFn_toLp
  let D : NNReal := SNormLESNormFDerivOfEqConst C³ vol 2
  have hPoint (u : packetFourierBand K) : ‖A₀ u‖ ≤
      (D : ℝ) * Real.sqrt (3 * ∫ ξ, ‖radialFourierGradient (u : Packet) ξ‖ ^ 2) := by
    have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) (hSix u).2
    simpa [A₀, D, Lp.norm_toLp, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] using hr
  let M : ℝ := (D : ℝ) * (Real.sqrt 3 * (2 * Real.pi) * C)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hNorm (u : packetFourierBand K) : ‖A₀ u‖ ≤ M * ‖u‖ := by
    have hBu : ‖B (u : Packet)‖ ≤ C * ‖u‖ := B.le_of_opNorm_le hB (u : Packet)
    have hG : Real.sqrt (3 * ∫ ξ, ‖radialFourierGradient (u : Packet) ξ‖ ^ 2) ≤
        Real.sqrt 3 * ((2 * Real.pi) * (C * ‖u‖)) := by
      calc
        _ ≤ Real.sqrt (3 * ((2 * Real.pi) ^ 2 * ‖B (u : Packet)‖ ^ 2)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hgrad u).2 (by norm_num))
        _ = Real.sqrt 3 * ((2 * Real.pi) * ‖B (u : Packet)‖) := by
          rw [Real.sqrt_mul (by norm_num : 0 ≤ (3 : ℝ)), ← mul_pow, Real.sqrt_sq (by positivity)]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hBu (by positivity)) (Real.sqrt_nonneg _)
    calc
      _ ≤ (D : ℝ) * (Real.sqrt 3 * ((2 * Real.pi) * (C * ‖u‖))) :=
        (hPoint u).trans (mul_le_mul_of_nonneg_left hG D.coe_nonneg)
      _ = _ := by dsimp only [M]; ring
  let A : packetFourierBand K →ₗ[ℝ] LpSix :=
    { toFun := A₀
      map_add' := by
        intro u w
        apply Lp.ext
        filter_upwards [hAe (u + w), hAe u, hAe w, Lp.coeFn_add (u : Packet) (w : Packet),
          Lp.coeFn_add (A₀ u) (A₀ w)] with x hsum hu hw hadd hsum'
        change A₀ (u + w) x = ((u : Packet) + (w : Packet)) x at hsum
        change A₀ (u + w) x = (A₀ u + A₀ w) x
        rw [hsum, hsum', hadd]
        simp only [Pi.add_apply, hu, hw]
      map_smul' := by
        intro c u
        apply Lp.ext
        filter_upwards [hAe (c • u), hAe u, Lp.coeFn_smul c (u : Packet),
          Lp.coeFn_smul c (A₀ u)] with x hcu hu hsmul hsmul'
        change A₀ (c • u) x = (c • (u : Packet)) x at hcu
        change A₀ (c • u) x = (c • A₀ u) x
        rw [hcu, hsmul, hsmul']
        simp only [Pi.smul_apply, hu] }
  exact ⟨M, hM, A.mkContinuous M hNorm, hNorm, hAe, hPoint⟩

end NavierStokes
