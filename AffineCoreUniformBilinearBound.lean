import AffineCoreDetectedBilinear

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (MeasureTheory.volume : MeasureTheory.Measure V)
local notation "Packet" => MeasureTheory.Lp C³ 2 vol

/-- A compact family of frame and inverse-metric coefficients bounds the
    convection constant by one explicit stage constant. -/
theorem affineBesselConvectionL1Bound_le_of_uniform_bounds
    {E A : ℝ} (hE : 0 ≤ E) (G : C³ ≃L[ℂ] C³) (gInv : C³ →L[ℂ] C³)
    (hG : ‖G.toContinuousLinearMap‖ ≤ E) (hGi : ‖G.symm.toContinuousLinearMap‖ ≤ E)
    (hgInv : ‖gInv‖ ≤ A) :
    affineBesselConvectionL1Bound G gInv ≤
      E ^ 2 * (3 * ((2 * Real.pi) * inverseBesselWeightTwoNorm)) * A := by
  let K := 3 * ((2 * Real.pi) * inverseBesselWeightTwoNorm)
  have hK : 0 ≤ K := by dsimp [K, inverseBesselWeightTwoNorm]; positivity
  have hframe : ‖G.symm.toContinuousLinearMap‖ * ‖G.toContinuousLinearMap‖ ≤ E * E :=
    mul_le_mul hGi hG (norm_nonneg _) hE
  unfold affineBesselConvectionL1Bound
  change (‖G.symm.toContinuousLinearMap‖ * ‖G.toContinuousLinearMap‖ * K) * ‖gInv‖ ≤ _
  calc
    _ ≤ (E * E * K) * ‖gInv‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hframe hK) (norm_nonneg _)
    _ ≤ (E * E * K) * A := mul_le_mul_of_nonneg_left hgInv (by positivity)
    _ = _ := by dsimp only [K]; ring

/-- The same stage constant bounds the detector norm times the affine
    convection constant, before taking any operator norm. -/
theorem affineCoreDetectedBilinearBudget_le_of_uniform_bounds
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E A D : ℝ} (hE : 0 ≤ E) (hD : 0 ≤ D)
    (G : C³ ≃L[ℂ] C³) (gInv : C³ →L[ℂ] C³) (L : Packet →L[ℝ] F)
    (hG : ‖G.toContinuousLinearMap‖ ≤ E) (hGi : ‖G.symm.toContinuousLinearMap‖ ≤ E)
    (hgInv : ‖gInv‖ ≤ A) (hL : ‖L‖ ≤ D) :
    ‖L‖ * affineBesselConvectionL1Bound G gInv ≤
      D * E ^ 2 * (3 * ((2 * Real.pi) * inverseBesselWeightTwoNorm)) * A := by
  calc
    _ ≤ D * (E ^ 2 * (3 * ((2 * Real.pi) * inverseBesselWeightTwoNorm)) * A) :=
      mul_le_mul hL (affineBesselConvectionL1Bound_le_of_uniform_bounds hE G gInv hG hGi hgInv)
        (affineBesselConvectionL1Bound_nonneg G gInv) hD
    _ = _ := by ring

/-- The bilinear budget is fixed before selecting any frame, metric or
    detector satisfying the stage bounds. -/
theorem exists_affineCoreDetectedBilinearBudget
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E A D : ℝ} (hE : 0 ≤ E) (hA : 0 ≤ A) (hD : 0 ≤ D) :
    ∃ C > (0 : ℝ), ∀ (G : C³ ≃L[ℂ] C³) (gInv : C³ →L[ℂ] C³) (L : Packet →L[ℝ] F),
      ‖G.toContinuousLinearMap‖ ≤ E → ‖G.symm.toContinuousLinearMap‖ ≤ E →
      ‖gInv‖ ≤ A → ‖L‖ ≤ D → ‖L‖ * affineBesselConvectionL1Bound G gInv ≤ C := by
  let K := 3 * ((2 * Real.pi) * inverseBesselWeightTwoNorm)
  have hK : 0 ≤ K := by dsimp [K, inverseBesselWeightTwoNorm]; positivity
  let C := 1 + D * E ^ 2 * K * A
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro G gInv L hG hGi hgInv hL
  have h := affineCoreDetectedBilinearBudget_le_of_uniform_bounds hE hD G gInv L hG hGi hgInv hL
  dsimp only [C, K]
  linarith only [h]

/-- Uniform frame, inverse metric and detector bounds give one bilinear
    constant for every affine convection test in the stage. -/
theorem norm_affineCoreDetectedBilinear_le_of_uniform_bounds
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E A D : ℝ} (hE : 0 ≤ E) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (G : C³ ≃L[ℂ] C³) (gInv : C³ →L[ℂ] C³) (L : Packet →L[ℝ] F)
    (hG : ‖G.toContinuousLinearMap‖ ≤ E) (hGi : ‖G.symm.toContinuousLinearMap‖ ≤ E)
    (hgInv : ‖gInv‖ ≤ A) (hL : ‖L‖ ≤ D) :
    ‖affineCoreDetectedBilinear G gInv L‖ ≤
      D * E ^ 2 * (3 * ((2 * Real.pi) * inverseBesselWeightTwoNorm)) * A := by
  let K := 3 * ((2 * Real.pi) * inverseBesselWeightTwoNorm)
  have hK : 0 ≤ K := by dsimp [K, inverseBesselWeightTwoNorm]; positivity
  have hframe : ‖G.symm.toContinuousLinearMap‖ * ‖G.toContinuousLinearMap‖ ≤ E * E :=
    mul_le_mul hGi hG (norm_nonneg _) hE
  have hbase : affineBesselConvectionL1Bound G gInv ≤ (E * E * K) * A := by
    unfold affineBesselConvectionL1Bound
    change (‖G.symm.toContinuousLinearMap‖ * ‖G.toContinuousLinearMap‖ * K) * ‖gInv‖ ≤ _
    calc
      _ ≤ (E * E * K) * ‖gInv‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hframe hK) (norm_nonneg _)
      _ ≤ (E * E * K) * A := mul_le_mul_of_nonneg_left hgInv (by positivity)
  calc
    _ ≤ ‖L‖ * affineBesselConvectionL1Bound G gInv := norm_affineCoreDetectedBilinear_le G gInv L
    _ ≤ D * ((E * E * K) * A) := mul_le_mul hL hbase
      (affineBesselConvectionL1Bound_nonneg G gInv) hD
    _ = _ := by dsimp only [K]; ring

end NavierStokes
