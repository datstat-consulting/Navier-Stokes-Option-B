import RootUniformWeakProjectedMask
import RootChannelMovingMaskMeasurability
import AffineBesselPullback

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
noncomputable local instance : NormedSpace ℝ (C³ →L[ℂ] C³) := NormedSpace.complexToReal

private theorem continuous_rootTimeMask_metric
    (F : ℝ → Space ≃L[ℝ] Space)
    (hFi : Continuous fun t => (F t).symm.toContinuousLinearMap) :
    Continuous fun t => (affineFrameInverseTranspose (F t)).toContinuousLinearMap :=
  complexAffineOperator.continuous.comp (spatialTranspose.continuous.comp hFi)

private theorem continuous_rootTimeMask_metric_inv
    (F : ℝ → Space ≃L[ℝ] Space)
    (hF : Continuous fun t => (F t).toContinuousLinearMap) :
    Continuous fun t => (affineFrameInverseTranspose (F t)).symm.toContinuousLinearMap :=
  complexAffineOperator.continuous.comp (spatialTranspose.continuous.comp hF)

private theorem continuous_rootTimeMask_projection (D : ℝ → C³ ≃L[ℂ] C³)
    (hD : Continuous fun t => (D t).toContinuousLinearMap)
    (hDi : Continuous fun t => (D t).symm.toContinuousLinearMap) :
    Continuous fun x : ℝ × Packet => rootPacketRealProjection (affinePhysicalLeray (D x.1) x.2) := by
  let FT := Lp.fourierTransformₗᵢ V C³
  exact rootPacketRealProjection.continuous.comp (FT.symm.continuous.comp
    (((continuous_affineBesselLerayCoordinate hD hDi).comp continuous_fst).clm_apply
      (FT.continuous.comp continuous_snd)))

attribute [local irreducible] affineFrameInverseTranspose affinePhysicalLeray rootPacketRealProjection
  finiteRootVelocity

private theorem timeLp_of_ae_norm_le_mul {μ : Measure ℝ} {M : ℝ} (hM : 0 ≤ M)
    {f g : ℝ → Packet} (hf : MemLp f (4 / 3) μ) (hg : AEStronglyMeasurable g μ)
    (hNorm : ∀ᵐ t ∂μ, ‖g t‖ ≤ M * ‖f t‖) :
    MemLp g (4 / 3) μ ∧ eLpNorm g (4 / 3) μ ≤ ENNReal.ofReal M * eLpNorm f (4 / 3) μ := by
  let major := M • fun t : ℝ => ‖f t‖
  have hMajor : MemLp major (4 / 3) μ := hf.norm.const_smul M
  have hPoint : ∀ᵐ t ∂μ, ‖g t‖ ≤ ‖major t‖ := hNorm.mono fun t ht =>
    ht.trans_eq (Real.norm_of_nonneg (mul_nonneg hM (norm_nonneg _))).symm
  refine ⟨hMajor.of_le hg hPoint, (eLpNorm_mono_ae hPoint).trans_eq ?_⟩
  change eLpNorm major (4 / 3) μ = _
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hM, eLpNorm_norm]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
/-- The actual moving mask has an exact weak-coordinate action on every
    signed source. A jointly measurable collar gives a measurable time
    action with the same uniform bound as the single-slice operator. -/
theorem exists_timeLp_negativeBessel_realAffineLeray_finiteMask
    {ι : Type*} (I : Finset ι) (p : ι → V → ℝ)
    (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (hpartition : ∀ ξ, ∑ j ∈ I, p j ξ ^ 2 ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (a : ℝ → ι → V × V → ℝ)
    (hJoint : ∀ j ∈ I, Measurable (fun z : ℝ × (V × V) => a z.1 j z.2))
    (ha : ∀ t j, Measurable (a t j)) (hab : ∀ t j z, |a t j z| ≤ 1)
    (ha₀ : ∀ t j z, 0 ≤ a t j z)
    (F : ℝ → Space ≃L[ℝ] Space)
    (hF : Continuous fun t => (F t).toContinuousLinearMap)
    (hFi : Continuous fun t => (F t).symm.toContinuousLinearMap)
    {K : Set V} (hK : IsCompact K) (hOff : ∀ j ∈ I, ∀ ξ ∉ K, p j ξ = 0)
    {s ρ R : ℝ} (hs : 0 ≤ s) (hρ : 0 < ρ) (hR : ρ ≤ R)
    (scale : ι → ℝ) (hScale : ∀ j ∈ I, 0 ≤ scale j)
    (hCollar : ∀ j ∈ I, ∀ ξ, p j ξ ≠ 0 → ρ * scale j ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ R * scale j) :
    let D (t : ℝ) := affineFrameInverseTranspose (F t)
    let W (t : ℝ) (u : Packet) := rootPacketRealProjection
      (affinePhysicalLeray (D t) (finiteRootVelocity I p hp hb ψ hψ (a t) (ha t) (hab t) u))
    let neg := negativeBesselSnapshot (F := C³) s hs
    ∃ P : ℝ → Packet →+ Packet,
      (∀ t u, P t (neg u) = neg (W t u)) ∧
      ∀ {μ : Measure ℝ} {A : ℝ}, 0 ≤ A →
        (∀ᵐ t ∂μ, ‖(D t).symm.toContinuousLinearMap‖ * ‖(D t).toContinuousLinearMap‖ ≤ A) →
        ∀ f : ℝ → Packet, MemLp f (4 / 3) μ →
          MemLp (fun t => P t (f t)) (4 / 3) μ ∧
          eLpNorm (fun t => P t (f t)) (4 / 3) μ ≤
            ENNReal.ofReal (A * (R / ρ) ^ s) * eLpNorm f (4 / 3) μ := by
  intro D W neg
  let C := rootCoordinateCutoffAddHom hK.isClosed.measurableSet
  let FT := Lp.fourierTransformₗᵢ V C³
  have hC : Continuous C := continuous_cutoffL2 hK.isClosed.measurableSet
  obtain ⟨B, hB⟩ := exists_root_bandedForce_realization hK s hs
  have hBC (z : Packet) : neg (B (C z)) = C z := by
    apply (hB (C z) ?_).2
    filter_upwards [ae_cutoffL2_eq hK.isClosed.measurableSet z] with ξ hCut hOut
    exact hCut.trans (indicator_of_notMem hOut _)
  let N := @negativeBesselSnapshotCLM C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³) s hs
  let Q (t : ℝ) := finiteRootVelocityAddHom I p hp hb ψ hψ (a t) (ha t) (hab t)
  let project (t : ℝ) := rootPacketRealProjection.toAddMonoidHom.comp (affinePhysicalLeray (D t)).toAddMonoidHom
  let P (t : ℝ) := N.toAddMonoidHom.comp ((project t).comp ((Q t).comp (B.toAddMonoidHom.comp C)))
  have hFormula (t : ℝ) (z : Packet) : P t z = neg (W t (B (C z))) := rfl
  have hP (t : ℝ) (u : Packet) : P t (neg u) = neg (W t u) := by
    have hInput : B (C (neg u)) = FT.symm (C (FT u)) := by
      apply negativeBesselSnapshot_injective s hs
      exact (hBC (neg u)).trans
        (negativeBesselSnapshot_fourier_restriction s hs hK.isClosed.measurableSet u).symm
    rw [hFormula, hInput]
    exact congrArg (fun v => rootPacketRealProjection (affinePhysicalLeray (D t) v))
      (finiteRootVelocity_fourier_restriction_eq I p hp hb ψ hψ (a t) (ha t) (hab t)
        hK.isClosed.measurableSet hOff u) |> congrArg neg
  refine ⟨P, hP, ?_⟩
  intro μ A hA hFrame f hf
  let Bf (t : ℝ) := B (C (f t))
  let Qf (t : ℝ) := finiteRootVelocity I p hp hb ψ hψ (a t) (ha t) (hab t) (Bf t)
  have hInput : AEStronglyMeasurable Bf μ :=
    (B.continuous.comp hC).comp_aestronglyMeasurable hf.aestronglyMeasurable
  have hQ : AEStronglyMeasurable Qf μ :=
    aestronglyMeasurable_finiteRootVelocity_of_joint_mask I p hp hb ψ hψ a hJoint ha hab hInput
  have hD : Continuous fun t => (D t).toContinuousLinearMap :=
    continuous_rootTimeMask_metric F hFi
  have hDi : Continuous fun t => (D t).symm.toContinuousLinearMap :=
    continuous_rootTimeMask_metric_inv F hF
  let applyProject (x : ℝ × Packet) := rootPacketRealProjection (affinePhysicalLeray (D x.1) x.2)
  have hProject : Continuous applyProject := continuous_rootTimeMask_projection D hD hDi
  have hMasked : AEStronglyMeasurable (fun t => W t (Bf t)) μ :=
    hProject.comp_aestronglyMeasurable (continuous_id.aestronglyMeasurable.prodMk hQ)
  have hMap : AEStronglyMeasurable (fun t => P t (f t)) μ :=
    (continuous_negativeBesselSnapshot s hs).comp_aestronglyMeasurable hMasked |>.congr
      (Eventually.of_forall fun t => (hFormula t (f t)).symm)
  have hScale₀ : 0 ≤ (R / ρ) ^ s := Real.rpow_nonneg (div_nonneg (hρ.le.trans hR) hρ.le) _
  refine timeLp_of_ae_norm_le_mul (mul_nonneg hA hScale₀) hf hMap ?_
  exact hFrame.mono fun t ht => by
    have hBound : ‖neg (W t (B (C (f t))))‖ ≤
        ((‖(D t).symm.toContinuousLinearMap‖ * ‖(D t).toContinuousLinearMap‖) * (R / ρ) ^ s) *
          ‖neg (B (C (f t)))‖ :=
      norm_negativeBessel_realAffineLeray_finiteMask_le I p hp hb hpartition ψ hψ (a t) (ha t) (hab t)
        (ha₀ t) (F t) hK hOff hs hρ hR scale hScale hCollar (B (C (f t)))
    rw [hFormula]
    have hCoeff := mul_le_mul_of_nonneg_right ht hScale₀
    exact hBound.trans (mul_le_mul hCoeff ((congrArg norm (hBC (f t))).trans_le
      (norm_cutoffL2_le hK.isClosed.measurableSet (f t)))
      (norm_nonneg _) (mul_nonneg hA hScale₀))

#print axioms exists_timeLp_negativeBessel_realAffineLeray_finiteMask

end NavierStokes
