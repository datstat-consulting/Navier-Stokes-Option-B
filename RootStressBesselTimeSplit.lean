import RootStressBesselSplit

open Filter MeasureTheory
open scoped ENNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "L¹" F:max => Lp F 1 vol
local notation "L²" F:max => Lp F 2 vol

/-- Integrate the exact low- and high-frequency stress bounds on the
    root time domain, with one frame bound on that domain. -/
theorem memLp_root_affineBesselStressDivergence_of_frequency_split
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s R K : ℝ} (hs : 1 ≤ s) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (G : X → C³ ≃L[ℂ] C³)
    (S : X → L¹ ComplexPressureStress) (T : X → L² ComplexPressureStress)
    (hframe : ∀ᵐ t ∂μ, ‖(G t).symm.toContinuousLinearMap‖ * ‖(G t).toContinuousLinearMap‖ ≤ K)
    (hST : ∀ᵐ t ∂μ, (S t : V → ComplexPressureStress) =ᵐ[vol] (T t : V → ComplexPressureStress))
    (hS : MemLp S (4 / 3) μ)
    (hT : MemLp (fun t => affineBesselStressDivergence (G t) 1 le_rfl (T t)) (4 / 3) μ)
    (hm : AEStronglyMeasurable (fun t => affineBesselStressDivergence (G t) s hs (T t)) μ) :
    let C := K * (3 * ((2 * Real.pi) * Real.sqrt (4 * Real.pi / 3))) * R ^ (5 / 2 : ℝ)
    let D := (1 + R ^ 2) ^ (-(s - 1) / 2)
    let z := fun t => affineBesselStressDivergence (G t) s hs (T t)
    let z₁ := fun t => affineBesselStressDivergence (G t) 1 le_rfl (T t)
    MemLp z (4 / 3) μ ∧ eLpNorm z (4 / 3) μ ≤
      ENNReal.ofReal C * eLpNorm S (4 / 3) μ + ENNReal.ofReal D * eLpNorm z₁ (4 / 3) μ := by
  intro C D z z₁
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  let lo := C • (fun t => ‖S t‖)
  let hi := D • (fun t => ‖z₁ t‖)
  have hLo : MemLp lo (4 / 3) μ := hS.norm.const_smul C
  have hHi : MemLp hi (4 / 3) μ := hT.norm.const_smul D
  have hPoint : ∀ᵐ t ∂μ, ‖z t‖ ≤ ‖(lo + hi) t‖ := by
    filter_upwards [hframe, hST] with t hGt hst
    have hLowConstant : 0 ≤ (3 * ((2 * Real.pi) * Real.sqrt (4 * Real.pi / 3))) *
        R ^ (5 / 2 : ℝ) * ‖S t‖ := by positivity
    calc
      _ ≤ _ := norm_root_affineBesselStressDivergence_le_of_frequency_split hs hR (G t) (S t) (T t) hst
      _ ≤ C * ‖S t‖ + D * ‖z₁ t‖ := by
        apply add_le_add _ le_rfl
        simpa only [C, mul_assoc] using mul_le_mul_of_nonneg_right hGt hLowConstant
      _ = _ := by
        change C * ‖S t‖ + D * ‖z₁ t‖ = ‖C * ‖S t‖ + D * ‖z₁ t‖‖
        rw [Real.norm_of_nonneg (add_nonneg (mul_nonneg hC (norm_nonneg _))
          (mul_nonneg hD (norm_nonneg _)))]
  have hp : 1 ≤ (4 / 3 : ℝ≥0∞) := by
    apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.div_ne_top (by simp) (by norm_num))).mp
    norm_num [ENNReal.toReal_div]
  refine ⟨(hLo.add hHi).of_le hm hPoint, (eLpNorm_mono_ae hPoint).trans ?_⟩
  have hsum := eLpNorm_add_le hLo.aestronglyMeasurable hHi.aestronglyMeasurable hp
  dsimp only [lo, hi] at hsum
  repeat rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (by assumption)] at hsum
  simpa only [eLpNorm_norm] using hsum

end NavierStokes
