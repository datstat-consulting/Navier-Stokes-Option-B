import AffineBandStretchUpper
import AffineCoreUniformBilinearBound
import AffineCoreWeakDiffusion
import AffineBesselTimeBudget
import RootCollarOverlapDerivative

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
noncomputable local instance : NormedSpace ℝ (C³ →L[ℂ] C³) := NormedSpace.complexToReal
local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet

private noncomputable abbrev negThree : Packet →L[ℝ] Packet :=
  @negativeBesselSnapshotCLM C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³) 3 (by norm_num)

/-- The principal terms of the affine momentum in the same order-minus-three
    coordinate as the signed root ledger. Diffusion here acts on the
    unweighted Fourier transform of the retained velocity. -/
noncomputable def rootAffineMomentumPrincipal (ν : ℝ) (F : Space ≃L[ℝ] Space)
    (F' : Space →L[ℝ] Space) (w : Packet) : Packet :=
  let D := affineFrameInverseTranspose F
  let M := D.toContinuousLinearMap.adjoint.comp D.toContinuousLinearMap
  negThree (affineFramePacketStretch F F' w) +
    ν • affineBesselMetricDiffusion 2 (by norm_num) (affineEuclideanFrame F) (𝓕 w) -
    affineBesselConvectionL1 D M w w

private theorem norm_negThree_le (u : Packet) : ‖negThree u‖ ≤ ‖u‖ := by
  have hN : ‖negThree‖ ≤ 1 := @norm_negativeBesselSnapshotCLM_le_one C³ _ _ _
    (IsScalarTower.restrictScalars ℝ ℂ C³) 3 (by norm_num)
  simpa only [one_mul] using negThree.le_of_opNorm_le hN u

private theorem rootAffineMomentumPrincipal_eq_of_orderTwo
    (ν : ℝ) (F : Space ≃L[ℝ] Space) (F' : Space →L[ℝ] Space)
    {w z : Packet} (hz : RepresentsFourierSobolev 2 w z) :
    let D := affineFrameInverseTranspose F
    let M := D.toContinuousLinearMap.adjoint.comp D.toContinuousLinearMap
    rootAffineMomentumPrincipal ν F F' w =
      negThree (affineFramePacketStretch F F' w +
        ν • affinePhysicalMetricDiffusion (affineEuclideanFrame F) z) -
      affineBesselConvectionL1 D M w w := by
  intro D M
  let A := affineEuclideanFrame F
  have hz₁ := hz.lower (by norm_num : (1 : ℝ) ≤ 2)
  have hp := (represents_affineBesselMetricDiffusion_of_orderTwo (by norm_num : (1 : ℝ) ≤ 3) A hz₁ hz).unique
    (represents_negativeBesselSnapshot 3 (by norm_num) (affinePhysicalMetricDiffusion A z))
  change affineBesselMetricDiffusion 3 (by norm_num) A _ = negThree (affinePhysicalMetricDiffusion A z) at hp
  unfold rootAffineMomentumPrincipal
  dsimp only
  rw [map_add, map_smul, ← hp, affineBesselMetricDiffusion_three_eq_two_fourier A hz₁]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
/-- Uniform strip bounds for the principal terms use the snapshot energy,
    the frame and inverse frame, and the frame derivative. This estimate
    uses no upper frequency bound on the retained field. -/
theorem exists_norm_rootAffineMomentumPrincipal_le {ν E U : ℝ} (hE : 0 ≤ E) (hU : 0 ≤ U) :
    ∃ C ≥ (0 : ℝ), ∀ (F : Space ≃L[ℝ] Space) (F' : Space →L[ℝ] Space) (w : Packet),
      ‖F.toContinuousLinearMap‖ ≤ E → ‖F.symm.toContinuousLinearMap‖ ≤ E →
      ‖F'‖ ≤ E → ‖w‖ ≤ U → ‖rootAffineMomentumPrincipal ν F F' w‖ ≤ C := by
  let B := ‖complexAffineOperator‖ * ‖spatialTranspose‖ * E
  let A := ‖(EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap‖ *
    E * ‖(EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap‖
  let C₁ := ‖complexAffineOperator‖ * ((‖spatialTranspose‖ * E) * (‖spatialTranspose‖ * E))
  let C₂ := (2 * Real.pi) ^ 2 * (3 * A ^ 2)
  let C₃ := B ^ 2 * (3 * ((2 * Real.pi) * inverseBesselWeightTwoNorm)) * B ^ 2
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hC₃ : 0 ≤ C₃ := by dsimp [C₃, inverseBesselWeightTwoNorm]; positivity
  refine ⟨C₁ * U + |ν| * (C₂ * U) + C₃ * U * U, by dsimp only [C₁, C₂]; positivity, ?_⟩
  intro F F' w hF hFi hD hW
  let G := affineFrameInverseTranspose F
  let M := G.toContinuousLinearMap.adjoint.comp G.toContinuousLinearMap
  have hCoefficient : 0 ≤ ‖complexAffineOperator‖ * ‖spatialTranspose‖ :=
    mul_nonneg (norm_nonneg complexAffineOperator) (norm_nonneg spatialTranspose)
  have hG : ‖G.toContinuousLinearMap‖ ≤ B := (norm_affineFrameInverseTranspose_le F).trans
    (mul_le_mul_of_nonneg_left hFi hCoefficient)
  have hGi : ‖G.symm.toContinuousLinearMap‖ ≤ B := (norm_affineFrameInverseTranspose_inv_le F).trans
    (mul_le_mul_of_nonneg_left hF hCoefficient)
  have hM : ‖M‖ ≤ B ^ 2 := by
    unfold M
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [ContinuousLinearMap.adjoint.norm_map, pow_two]
    exact mul_le_mul hG hG (norm_nonneg _) hB
  have hConv : ‖affineBesselConvectionL1 G M w w‖ ≤ C₃ * U * U := by
    have hc := affineBesselConvectionL1Bound_le_of_uniform_bounds hB G M hG hGi hM
    have hs : ‖w‖ * ‖w‖ ≤ U * U := mul_le_mul hW hW (norm_nonneg w) hU
    calc
      _ ≤ affineBesselConvectionL1Bound G M * (‖w‖ * ‖w‖) := norm_affineBesselConvectionL1_le G M w w
      _ ≤ C₃ * (U * U) := mul_le_mul hc hs (mul_nonneg (norm_nonneg w) (norm_nonneg w)) hC₃
      _ = _ := (mul_assoc _ _ _).symm
  have hFrame : ‖(affineEuclideanFrame F).symm.toContinuousLinearMap‖ ≤ A := by
    let chart := EuclideanSpace.equiv (Fin 3) ℝ
    let U := chart.symm.toContinuousLinearMap
    let V₀ := chart.toContinuousLinearMap
    let L := F.symm.toContinuousLinearMap
    change ‖U.comp (L.comp V₀)‖ ≤ ‖U‖ * E * ‖V₀‖
    calc
      _ ≤ ‖U‖ * ‖L.comp V₀‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖U‖ * (‖L‖ * ‖V₀‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg U)
      _ ≤ ‖U‖ * (E * ‖V₀‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hFi (norm_nonneg V₀)) (norm_nonneg U)
      _ = _ := (mul_assoc _ _ _).symm
  have hDiff : ‖affineBesselMetricDiffusion 2 (by norm_num) (affineEuclideanFrame F) (𝓕 w)‖ ≤ C₂ * U := by
    let P := affineBesselMetricDiffusion 2 (by norm_num) (affineEuclideanFrame F)
    have hP : ‖P‖ ≤ C₂ := (norm_affineBesselMetricDiffusion_le (by norm_num) _).trans (by
      dsimp only [C₂]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hFrame 2) (by norm_num))
        (sq_nonneg _))
    refine (P.le_of_opNorm_le hP _).trans ?_
    rw [Lp.norm_fourier_eq]
    exact mul_le_mul_of_nonneg_left hW (by dsimp only [C₂]; positivity)
  have hStretch : ‖negThree (affineFramePacketStretch F F' w)‖ ≤ C₁ * U :=
    (norm_negThree_le _).trans (((affineFramePacketStretch F F').le_of_opNorm_le
      (norm_affineFramePacketStretch_le F F' hE hE hD hFi) w).trans
      (mul_le_mul_of_nonneg_left hW (by positivity)))
  unfold rootAffineMomentumPrincipal
  apply (norm_sub_le _ _).trans
  refine add_le_add ((norm_add_le _ _).trans (add_le_add hStretch ?_)) hConv
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hDiff (abs_nonneg _)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
/-- Integrate the actual signed order-minus-three affine ledger. Its
    surviving Lp residual contributes additively to the uniform weak
    time bound, and the same signed coordinate gives every Schwartz
    momentum increment on the strip. -/
theorem exists_rootWeakMomentum_of_signedAffineLedger {ν E U : ℝ} (hE : 0 ≤ E) (hU : 0 ≤ U) :
    ∃ C ≥ (0 : ℝ), ∀ {left right : ℝ}
      (F : ℝ → Space ≃L[ℝ] Space) (F' : ℝ → Space →L[ℝ] Space)
      (w dw z₂ residual : ℝ → Packet),
    let J := Icc left right
    let μ := (volume : Measure ℝ).restrict (Ioc left right)
    (∀ t ∈ J, HasDerivWithinAt w (dw t) J t) →
    (∀ t ∈ J, ‖(F t).toContinuousLinearMap‖ ≤ E ∧
      ‖(F t).symm.toContinuousLinearMap‖ ≤ E ∧ ‖F' t‖ ≤ E ∧ ‖w t‖ ≤ U) →
    (∀ᵐ t ∂μ, RepresentsFourierSobolev 2 (w t) (z₂ t)) →
    MemLp residual (4 / 3) μ →
    (∀ᵐ t ∂μ,
      let D := affineFrameInverseTranspose (F t)
      let M := D.toContinuousLinearMap.adjoint.comp D.toContinuousLinearMap
      negThree (dw t) - negThree (affineFramePacketStretch (F t) (F' t) (w t) +
        ν • affinePhysicalMetricDiffusion (affineEuclideanFrame (F t)) (z₂ t)) +
          affineBesselConvectionL1 D M (w t) (w t) = residual t) →
    let g (t : ℝ) := rootAffineMomentumPrincipal ν (F t) (F' t) (w t) + residual t
    MemLp g (4 / 3) μ ∧
    eLpNorm g (4 / 3) μ ≤ ENNReal.ofReal C * (μ univ) ^ (3 / 4 : ℝ) + eLpNorm residual (4 / 3) μ ∧
    ∀ a b, a ∈ J → b ∈ J → a ≤ b →
      ∀ (φ : 𝓢(V, C³)) (z : Packet), RepresentsFourierSobolev 3 (φ.toLp 2 vol) z →
        (⟪w b - w a, φ.toLp 2 vol⟫_ℂ).re = ∫ r in a..b, (⟪g r, z⟫_ℂ).re := by
  obtain ⟨C, hC, hBound⟩ := exists_norm_rootAffineMomentumPrincipal_le (ν := ν) hE hU
  refine ⟨C, hC, ?_⟩
  intro left right F F' w dw z₂ residual J μ hDerivative hCap hz hResidual hLedger g
  let principal (t : ℝ) := rootAffineMomentumPrincipal ν (F t) (F' t) (w t)
  have hPoint : ∀ᵐ t ∂μ, ‖principal t‖ ≤ C := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := left) (b := right))] with t ht
    obtain ⟨hFt, hFit, hF't, hWt⟩ := hCap t (Ioc_subset_Icc_self ht)
    exact hBound (F t) (F' t) (w t) hFt hFit hF't hWt
  have hAE : (fun t => negativeBesselSnapshot 3 (by norm_num) (dw t)) =ᵐ[μ] g := by
    filter_upwards [hz, hLedger] with t hzt ht
    change negThree (dw t) = rootAffineMomentumPrincipal ν (F t) (F' t) (w t) + residual t
    rw [rootAffineMomentumPrincipal_eq_of_orderTwo ν (F t) (F' t) hzt]
    let D := affineFrameInverseTranspose (F t)
    let M := D.toContinuousLinearMap.adjoint.comp D.toContinuousLinearMap
    let L := negThree (affineFramePacketStretch (F t) (F' t) (w t) +
      ν • affinePhysicalMetricDiffusion (affineEuclideanFrame (F t)) (z₂ t))
    let B := affineBesselConvectionL1 D M (w t) (w t)
    change negThree (dw t) - L + B = residual t at ht
    change negThree (dw t) = L - B + residual t
    calc
      _ = (negThree (dw t) - L + B) + L - B := by abel
      _ = _ := by rw [ht]; abel
  have hMeas : AEStronglyMeasurable principal μ := by
    by_cases hab : left < right
    · let dt := derivWithin w J
      have hDt : AEStronglyMeasurable (fun t => negThree (dt t)) μ :=
        negThree.continuous.comp_aestronglyMeasurable
          (stronglyMeasurable_packet_derivWithin_Icc w hab).aestronglyMeasurable
      refine (hDt.sub hResidual.aestronglyMeasurable).congr ?_
      filter_upwards [hAE, ae_restrict_mem (measurableSet_Ioc (a := left) (b := right))] with t ht hWin
      have hIn : t ∈ J := Ioc_subset_Icc_self hWin
      have hDtValue : dt t = dw t := (hDerivative t hIn).derivWithin (uniqueDiffOn_Icc hab t hIn)
      change negThree (dt t) - residual t = principal t
      change negThree (dw t) = principal t + residual t at ht
      rw [hDtValue, ht, add_sub_cancel_right]
    · have hEmpty : Ioc left right = ∅ :=
        eq_empty_iff_forall_notMem.mpr (fun _ h => hab (h.1.trans_le h.2))
      have hZero : μ = 0 := by dsimp only [μ]; rw [hEmpty, Measure.restrict_empty]
      rw [hZero]
      have hZeroMeas : AEStronglyMeasurable (fun _ : ℝ => (0 : Packet)) (0 : Measure ℝ) :=
        aestronglyMeasurable_const
      apply hZeroMeas.congr
      simp [Filter.EventuallyEq]
  exact @weak_momentum_and_budget_of_signedBesselDerivative C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³)
    3 left right C (by norm_num) w dw principal residual hDerivative hMeas hPoint hResidual hAE

#print axioms exists_rootWeakMomentum_of_signedAffineLedger

end NavierStokes
