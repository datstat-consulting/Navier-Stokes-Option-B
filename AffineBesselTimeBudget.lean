import AffineBesselTimeFTC

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "L²" F:max => Lp F 2 (volume : Measure V)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [IsScalarTower ℝ ℂ F]

set_option maxHeartbeats 1100000 in
/-- A bounded principal part and an integrable residual in the signed
    Bessel derivative produce the weak time estimate on a whole strip
    and the exact increment on every closed subinterval. -/
theorem weak_momentum_and_budget_of_signedBesselDerivative
    {s left right C : ℝ} (hs : 0 ≤ s) {u du principal residual : ℝ → L² F} :
    let J := Icc left right
    let μ := (volume : Measure ℝ).restrict (Ioc left right)
    let g (t : ℝ) := principal t + residual t
    (∀ t ∈ J, HasDerivWithinAt u (du t) J t) →
    AEStronglyMeasurable principal μ →
    (∀ᵐ t ∂μ, ‖principal t‖ ≤ C) →
    MemLp residual (4 / 3) μ →
    (fun t => negativeBesselSnapshot s hs (du t)) =ᵐ[μ] g →
    MemLp g (4 / 3) μ ∧
      eLpNorm g (4 / 3) μ ≤ ENNReal.ofReal C * (μ univ) ^ (3 / 4 : ℝ) + eLpNorm residual (4 / 3) μ ∧
      ∀ a b, a ∈ J → b ∈ J → a ≤ b →
        ∀ (φ : 𝓢(V, F)) (z : L² F), RepresentsFourierSobolev s (φ.toLp 2 volume) z →
          (⟪u b - u a, φ.toLp 2 volume⟫_ℂ).re = ∫ t in a..b, (⟪g t, z⟫_ℂ).re := by
  intro J μ g hd hMeas hBound hResidual hEq
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hp : (1 : ℝ≥0∞) ≤ 4 / 3 := by
    apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.div_ne_top (by simp) (by norm_num))).mp
    norm_num [ENNReal.toReal_div]
  have hPrincipal : MemLp principal (4 / 3) μ := MemLp.of_bound hMeas C hBound
  have hG : MemLp g (4 / 3) μ := hPrincipal.add hResidual
  have hExponent : ((4 / 3 : ℝ≥0∞).toReal)⁻¹ = (3 / 4 : ℝ) := by norm_num [ENNReal.toReal_div]
  have hBudget : eLpNorm principal (4 / 3) μ ≤ ENNReal.ofReal C * (μ univ) ^ (3 / 4 : ℝ) := by
    rw [← hExponent, mul_comm]
    exact eLpNorm_le_of_ae_bound hBound
  have hTriangle : eLpNorm g (4 / 3) μ ≤ eLpNorm principal (4 / 3) μ + eLpNorm residual (4 / 3) μ :=
    eLpNorm_add_le hMeas hResidual.aestronglyMeasurable hp
  refine ⟨hG, hTriangle.trans (add_le_add hBudget le_rfl), ?_⟩
  intro a b ha hb hab φ z hz
  have hJ : Icc a b ⊆ J := Icc_subset_Icc ha.1 hb.2
  have hWindow : (volume : Measure ℝ).restrict (Ioc a b) ≤ μ :=
    Measure.restrict_mono (Ioc_subset_Ioc ha.1 hb.2) le_rfl
  have hg : IntervalIntegrable g volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact (hG.mono_measure hWindow).integrable hp
  exact weak_momentum_of_negativeBesselDerivative hs hab
    (fun t ht => (hd t (hJ ht)).mono hJ) hg (hEq.filter_mono (MeasureTheory.ae_mono hWindow)) φ hz

#print axioms weak_momentum_and_budget_of_signedBesselDerivative

end NavierStokes
