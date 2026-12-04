import AffineProjectedBesselDiffusion
import AffineSobolevEnergyTest

open Filter MeasureTheory
open scoped ENNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2

local instance : Fact (1 ≤ (4 / 3 : ℝ≥0∞)) := ⟨by
  apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.div_ne_top (by simp) (by norm_num))).mp
  norm_num [ENNReal.toReal_div]⟩

/-- At negative orders at most minus three halves, the viscous residual
    factors through the order-one-half coordinate of the same velocity. -/
theorem affineBesselMetricDiffusion_eq_lowerHalf
    {s : ℝ} (hs : 3 / 2 ≤ s) (A : V ≃L[ℝ] V) (z : Packet) :
    affineBesselMetricDiffusion s (by linarith) A z =
      affineBesselMetricDiffusion (s - 1 / 2) (by linarith) A
        (lowerFourierSobolev (1 / 2) 1 (by norm_num) z) := by
  apply Lp.ext
  filter_upwards [coeFn_affineBesselMetricDiffusion (by linarith : 1 ≤ s) A z,
    coeFn_affineBesselMetricDiffusion (by linarith : 1 ≤ s - 1 / 2) A
      (lowerFourierSobolev (1 / 2) 1 (by norm_num) z),
    coeFn_lowerFourierSobolev (1 / 2) 1 (by norm_num) z] with ξ h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  let a := weightedAffineMetricDiffusionSymbol (s - 1 / 2) A ξ
  let b := annularSobolevWeight (1 / 2 - 1) ξ
  have hcoef : weightedAffineMetricDiffusionSymbol s A ξ = a * b := by
    dsimp only [a, b, weightedAffineMetricDiffusionSymbol]
    rw [mul_right_comm, ← annularSobolevWeight_add]
    rw [show -(s - 1 / 2) - 1 + (1 / 2 - 1) = -s - 1 by ring]
  exact (congrArg (fun r : ℝ => r • (z ξ : C³)) hcoef).trans (mul_smul a b (z ξ : C³))

/-- The overlap affects diffusion by at most the geometric mean of its
    snapshot norm and its order-one time norm, times the finite-cylinder
    factor. The bound is uniform in the upper Fourier radius. -/
theorem exists_rootOverlapDiffusion_time_bound
    {μ : Measure ℝ} [IsFiniteMeasure μ] {s M D : ℝ} (hs : 3 / 2 ≤ s) (hM : 0 ≤ M)
    (u z : ℝ → Packet) (hu : ∀ᵐ t ∂μ, ‖u t‖ ≤ M) (hz : MemLp z 2 μ)
    (hrep : ∀ᵐ t ∂μ, RepresentsFourierSobolev 1 (u t) (z t))
    (A : ℝ → V ≃L[ℝ] V) (hA : ∀ᵐ t ∂μ, ‖(A t).symm.toContinuousLinearMap‖ ≤ D)
    (hm : AEStronglyMeasurable (fun t => affineBesselMetricDiffusion s (by linarith) (A t) (z t)) μ) :
    let R (t : ℝ) := affineBesselMetricDiffusion s (by linarith) (A t) (z t)
    ∃ hR : MemLp R (4 / 3) μ,
      ‖hR.toLp R‖ ≤ ((2 * Real.pi) ^ 2 * (3 * D ^ 2)) *
        Real.sqrt (M * ‖hz.toLp z‖) * (μ Set.univ).toReal ^ (1 / 2 : ℝ) := by
  intro R
  let w (t : ℝ) := lowerFourierSobolev (1 / 2) 1 (by norm_num) (z t)
  let C : ℝ := (2 * Real.pi) ^ 2 * (3 * D ^ 2)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hW : MemLp w 4 μ ∧ eLpNorm w 4 μ ^ (2 : ℕ) ≤ ENNReal.ofReal M * eLpNorm z 2 μ :=
    memLp_lowerFourierSobolev_four (by norm_num) (by norm_num) hM hu hz hrep
  have hpoint : ∀ᵐ t ∂μ, ‖R t‖ ≤ ‖(C • w) t‖ := by
    filter_upwards [hA] with t ht
    have hnorm := norm_affineBesselMetricDiffusion_le (by linarith : 1 ≤ s - 1 / 2) (A t)
    have hnorm' : ‖affineBesselMetricDiffusion (s - 1 / 2) (by linarith) (A t)‖ ≤ C := by
      apply hnorm.trans
      dsimp only [C]
      gcongr
    have h := (affineBesselMetricDiffusion (s - 1 / 2) (by linarith) (A t)).le_of_opNorm_le hnorm' (w t)
    change ‖affineBesselMetricDiffusion s (by linarith) (A t) (z t)‖ ≤ ‖C • w t‖
    rw [affineBesselMetricDiffusion_eq_lowerHalf hs, norm_smul, Real.norm_of_nonneg hC]
    exact h
  have hmajor := hW.1.const_smul C
  have hR₄ : MemLp R 4 μ := hmajor.of_le hm hpoint
  have hp : (4 / 3 : ℝ≥0∞) ≤ 4 := by
    apply (ENNReal.toReal_le_toReal (ENNReal.div_ne_top (by simp) (by norm_num)) (by simp)).mp
    norm_num [ENNReal.toReal_div]
  let hR := hR₄.mono_exponent hp
  have hWsq : (eLpNorm w 4 μ).toReal ^ 2 ≤ M * ‖hz.toLp z‖ := by
    have hfinite : ENNReal.ofReal M * eLpNorm z 2 μ ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hz.eLpNorm_lt_top.ne
    simpa only [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofReal hM, Lp.norm_toLp] using
      ENNReal.toReal_mono hfinite hW.2
  have hR4bound : (eLpNorm R 4 μ).toReal ≤ C * Real.sqrt (M * ‖hz.toLp z‖) := by
    calc
      _ ≤ (eLpNorm (C • w) 4 μ).toReal :=
        ENNReal.toReal_mono hmajor.eLpNorm_lt_top.ne (eLpNorm_mono_ae hpoint)
      _ = C * (eLpNorm w 4 μ).toReal := by
        rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hC, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hWsq) hC
  have htime := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hm
  have hexp : 1 / (4 / 3 : ℝ≥0∞).toReal - 1 / (4 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by
    norm_num [ENNReal.toReal_div]
  rw [hexp] at htime
  have htimeFinite : eLpNorm R 4 μ * (μ Set.univ) ^ (1 / 2 : ℝ) ≠ ∞ :=
    ENNReal.mul_ne_top hR₄.eLpNorm_lt_top.ne
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ Set.univ))
  have hTimeNorm := ENNReal.toReal_mono htimeFinite htime
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at hTimeNorm
  refine ⟨hR, ?_⟩
  rw [Lp.norm_toLp]
  exact hTimeNorm.trans (mul_le_mul_of_nonneg_right hR4bound (by positivity))

end NavierStokes
