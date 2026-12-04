import RootCompactBandGradientTime
import RootPacketRealProjectionBand
import AffineLerayAdjointRange
import RootRealMaskTimeMomentum

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform Pointwise Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2

private theorem radialGradient_norm_sq (u : Packet) (ξ : V) :
    ‖radialFourierGradient u ξ‖ ^ 2 =
      (2 * Real.pi * ‖ξ‖) ^ 2 * ‖(𝓕 u : Packet) ξ‖ ^ 2 := by
  rw [radialFourierGradient, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]

private theorem integral_radialGradient_eq_norm_sq_of_rep {u z : Packet}
    (h : (z : V → C³) =ᵐ[vol] radialFourierGradient u) :
    (∫ ξ, ‖radialFourierGradient u ξ‖ ^ 2) = ‖z‖ ^ 2 :=
  (integral_congr_ae (h.symm.mono fun _ hξ => congrArg (fun v : C³ => ‖v‖ ^ 2) hξ)).trans
    (integral_sq_norm_lp_eq z)

/-- The real physical readout preserves the radial gradient budget of a
    compact-band packet. Reflection preserves the weighted spatial integral. -/
theorem integral_radialGradient_rootPacketRealProjection_le
    {K : Set V} (hK : IsCompact K) {u : Packet} (hu : u ∈ packetFourierBand K) :
    (∫ ξ, ‖radialFourierGradient (rootPacketRealProjection u) ξ‖ ^ 2) ≤
      ∫ ξ, ‖radialFourierGradient u ξ‖ ^ 2 := by
  obtain ⟨_, _, A, _, hA⟩ := exists_radialFourierGradient_operator hK
  obtain ⟨_, _, B, _, hB⟩ := exists_radialFourierGradient_operator (hK.union hK.neg)
  let w := rootPacketRealProjection u
  have hBand := rootPacketRealProjection_mem_packetFourierBand_union_neg hK hu
  let e (ξ : V) := ‖radialFourierGradient u ξ‖ ^ 2
  let f (ξ : V) := ‖radialFourierGradient w ξ‖ ^ 2
  have he : Integrable e vol := ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (A u))).1
    (Lp.memLp (A u))).congr ((hA u hu).mono fun _ hξ => congrArg (fun v : C³ => ‖v‖ ^ 2) hξ)
  have hf : Integrable f vol := ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (B w))).1
    (Lp.memLp (B w))).congr ((hB w hBand).mono fun _ hξ => congrArg (fun v : C³ => ‖v‖ ^ 2) hξ)
  have hneg : Integrable (fun ξ => e (-ξ)) vol :=
    (volume : Measure V).measurePreserving_neg.integrable_comp_of_integrable he
  have hpoint : ∀ᵐ ξ ∂vol, f ξ ≤ (e ξ + e (-ξ)) / 2 := by
    filter_upwards [ae_rootPacketRealProjection_fourier_of_packetFourierBand hK hu] with ξ hξ
    let a : C³ := (𝓕 u : Packet) ξ
    let b : C³ := (𝓕 u : Packet) (-ξ)
    let v : C³ := (𝓕 w : Packet) ξ
    have hSq : ‖v‖ ^ 2 ≤ (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.sum_add_distrib, Finset.sum_div]
      apply Finset.sum_le_sum
      intro i _
      have hNorm : ‖v i‖ ≤ (‖a i‖ + ‖b i‖) / 2 := by
        change ‖(𝓕 (rootPacketRealProjection u) : Packet) ξ i‖ ≤ _
        rw [hξ i, norm_div]
        have htwo : ‖(2 : ℂ)‖ = 2 := by norm_num
        rw [htwo]
        apply div_le_div_of_nonneg_right _ (by norm_num)
        simpa only [norm_star] using norm_add_le (a i) (star (b i))
      exact (pow_le_pow_left₀ (norm_nonneg _) hNorm 2).trans
        (by nlinarith [sq_nonneg (‖a i‖ - ‖b i‖)])
    simp only [e, f, radialGradient_norm_sq, norm_neg]
    calc
      _ ≤ (2 * Real.pi * ‖ξ‖) ^ 2 * ((‖a‖ ^ 2 + ‖b‖ ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left hSq (sq_nonneg _)
      _ = _ := by dsimp only [a, b]; ring
  have hm : Integrable (fun ξ => (e ξ + e (-ξ)) / 2) vol := (he.add hneg).div_const 2
  change (∫ ξ, f ξ) ≤ ∫ ξ, e ξ
  calc
    _ ≤ ∫ ξ, (e ξ + e (-ξ)) / 2 := integral_mono_ae hf hm hpoint
    _ = _ := by
      rw [integral_div, integral_add he hneg, integral_neg_eq_self (μ := vol) (f := e)]
      ring

/-- Affine Leray multiplies the radial gradient budget by at most the
    squared condition number of the frame. This factor is independent of
    the size of the compact Fourier band. -/
theorem integral_radialGradient_affinePhysicalLeray_le
    {K : Set V} (hK : IsCompact K) {u : Packet} (hu : u ∈ packetFourierBand K)
    (D : C³ ≃L[ℂ] C³) :
    (∫ ξ, ‖radialFourierGradient (affinePhysicalLeray D u) ξ‖ ^ 2) ≤
      (‖D.symm.toContinuousLinearMap‖ * ‖D.toContinuousLinearMap‖) ^ 2 *
        ∫ ξ, ‖radialFourierGradient u ξ‖ ^ 2 := by
  obtain ⟨_, _, A, _, hA⟩ := exists_radialFourierGradient_operator hK
  let w := affinePhysicalLeray D u
  have hw : w ∈ packetFourierBand K := affinePhysicalLeray_mem_packetFourierBand D K hu
  have hOp : A w = affineBesselLerayCoordinate D (A u) := by
    apply Lp.ext
    filter_upwards [hA w hw, hA u hu, coeFn_affineBesselLerayCoordinate D (A u),
      coeFn_affineBesselLerayCoordinate D (𝓕 u)] with ξ hwξ huξ hLeft hRight
    rw [hwξ, hLeft, huξ, radialFourierGradient, radialFourierGradient,
      show (𝓕 w : Packet) = affineBesselLerayCoordinate D (𝓕 u) from fourier_affinePhysicalLeray D u,
      hRight, map_smul]
  rw [integral_radialGradient_eq_norm_sq_of_rep (hA w hw),
    integral_radialGradient_eq_norm_sq_of_rep (hA u hu), hOp, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((affineBesselLerayCoordinate D).le_of_opNorm_le (norm_affineBesselLerayCoordinate_le D) _) 2

set_option maxHeartbeats 2000000 in
/-- The finite-mask tube budgets pass to the real solenoidal field on
    the strip, with constants controlled by the affine frame. -/
theorem rootProjectedVelocity_time_budgets
    {T : Type*} [MeasurableSpace T] {μ : Measure T}
    {K : Set V} (hK : IsCompact K) (u : T → Packet) (hu : AEStronglyMeasurable u μ)
    (hband : ∀ t, u t ∈ packetFourierBand K)
    (D : T → C³ ≃L[ℂ] C³)
    (hD : AEStronglyMeasurable (fun t => affineBesselLerayCoordinate (D t)) μ)
    {M E B : ℝ} (hM : 0 ≤ M)
    (hframe : ∀ᵐ t ∂μ, ‖(D t).symm.toContinuousLinearMap‖ * ‖(D t).toContinuousLinearMap‖ ≤ M)
    (hEnergy : ∀ᵐ t ∂μ, ‖u t‖ ≤ E)
    (hGrad : Integrable (fun t => ∫ ξ, ‖radialFourierGradient (u t) ξ‖ ^ 2) μ)
    (hBudget : (∫ t, (∫ ξ, ‖radialFourierGradient (u t) ξ‖ ^ 2) ∂μ) ≤ B) :
    let w (t : T) := rootPacketRealProjection (affinePhysicalLeray (D t) (u t))
    AEStronglyMeasurable w μ ∧ (∀ t, w t ∈ packetFourierBand (K ∪ -K)) ∧
    (∀ᵐ t ∂μ, ‖w t‖ ≤ M * E) ∧
    Integrable (fun t => ∫ ξ, ‖radialFourierGradient (w t) ξ‖ ^ 2) μ ∧
    (∫ t, (∫ ξ, ‖radialFourierGradient (w t) ξ‖ ^ 2) ∂μ) ≤ M ^ 2 * B := by
  intro w
  let v (t : T) := affinePhysicalLeray (D t) (u t)
  let F := Lp.fourierTransformₗᵢ V C³
  have hv : AEStronglyMeasurable v μ := F.symm.continuous.comp_aestronglyMeasurable
    ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hD.prodMk (F.continuous.comp_aestronglyMeasurable hu)))
  have hvBand (t : T) : v t ∈ packetFourierBand K :=
    affinePhysicalLeray_mem_packetFourierBand (D t) K (hband t)
  have hw : AEStronglyMeasurable w μ := rootPacketRealProjection.continuous.comp_aestronglyMeasurable hv
  have hwBand (t : T) : w t ∈ packetFourierBand (K ∪ -K) :=
    rootPacketRealProjection_mem_packetFourierBand_union_neg hK (hvBand t)
  have hBound : ∀ᵐ t ∂μ, ‖w t‖ ≤ M * E := by
    filter_upwards [hframe, hEnergy] with t htFrame htE
    calc
      ‖w t‖ ≤ ‖v t‖ := by
        simpa only [one_mul] using
          rootPacketRealProjection.le_of_opNorm_le norm_rootPacketRealProjection_le_one (v t)
      _ ≤ M * ‖u t‖ := (affinePhysicalLeray (D t)).le_of_opNorm_le
        ((norm_affinePhysicalLeray_le (D t)).trans htFrame) _
      _ ≤ M * E := mul_le_mul_of_nonneg_left htE hM
  let g (t : T) := ∫ ξ, ‖radialFourierGradient (w t) ξ‖ ^ 2
  let f (t : T) := ∫ ξ, ‖radialFourierGradient (u t) ξ‖ ^ 2
  obtain ⟨_, _, Q, _, hQ⟩ := exists_radialFourierGradient_operator (hK.union hK.neg)
  have hg : AEStronglyMeasurable g μ :=
    ((Q.continuous.comp_aestronglyMeasurable hw).norm.pow 2).congr
      (Eventually.of_forall fun t => (integral_radialGradient_eq_norm_sq_of_rep (hQ (w t) (hwBand t))).symm)
  have hf₀ (t : T) : 0 ≤ f t := integral_nonneg fun _ => sq_nonneg _
  have hg₀ (t : T) : 0 ≤ g t := integral_nonneg fun _ => sq_nonneg _
  have hpoint : ∀ᵐ t ∂μ, g t ≤ M ^ 2 * f t := by
    filter_upwards [hframe] with t ht
    exact (integral_radialGradient_rootPacketRealProjection_le hK (hvBand t)).trans
      ((integral_radialGradient_affinePhysicalLeray_le hK (hband t) (D t)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht 2) (hf₀ t)))
  have hmajor : Integrable (fun t => M ^ 2 * f t) μ := hGrad.const_mul _
  have hgInt : Integrable g μ := hmajor.mono' hg (hpoint.mono fun t ht =>
    (Real.norm_of_nonneg (hg₀ t)).trans_le ht)
  refine ⟨hw, hwBand, hBound, hgInt, (integral_mono_ae hgInt hmajor hpoint).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hBudget (sq_nonneg _)

set_option maxHeartbeats 1700000 in
/-- The real root velocity reconstructed from the projected snapshots
    carries the same stripwise physical dissipation bound. This is the
    tensor used by the cutoff gradient extraction. -/
theorem memLp_and_integral_projectedRootVelocity_physicalGradient
    {s t : ℝ} {K : Set V} (hK : IsCompact K)
    (u : ℝ → Packet) (D : ℝ → C³ ≃L[ℂ] C³)
    {M E B : ℝ} (hM : 0 ≤ M)
    (hband : ∀ r, u r ∈ packetFourierBand K) :
    let μ := (volume : Measure ℝ).restrict (Ioc s t)
    let a (r : ℝ) := rootPacketRealProjection (affinePhysicalLeray (D r) (u r))
    let w := rootBandRealVelocity (K ∪ -K) (hK.union hK.neg) a
    AEStronglyMeasurable u μ →
    AEStronglyMeasurable (fun r => affineBesselLerayCoordinate (D r)) μ →
    (∀ᵐ r ∂μ, ‖(D r).symm.toContinuousLinearMap‖ * ‖(D r).toContinuousLinearMap‖ ≤ M) →
    (∀ᵐ r ∂μ, ‖u r‖ ≤ E) →
    Integrable (fun r => ∫ ξ, ‖radialFourierGradient (u r) ξ‖ ^ 2) μ →
    (∫ r, (∫ ξ, ‖radialFourierGradient (u r) ξ‖ ^ 2) ∂μ) ≤ B →
    ContDiff ℝ ∞ w →
    let g (z : Spacetime) := spatialGradientTensor (spatialFDeriv w z)
    MemLp g 2 ((volume : Measure Space).prod μ) ∧
      (∫ z, ‖g z‖ ^ 2 ∂(volume : Measure Space).prod μ) ≤ M ^ 2 * B := by
  intro μ a w hu hD hframe hE hGrad hBudget hw g
  obtain ⟨_, haBand, _, haGrad, haBudget⟩ :=
    rootProjectedVelocity_time_budgets hK u hu hband D hD hM hframe hE hGrad hBudget
  have haRep (r : ℝ) : ∀ᵐ x ∂vol, a r x = complexAffineVelocity
      (w ((EuclideanSpace.equiv (Fin 3) ℝ) x, r)) := by
    let q := affinePhysicalLeray (D r) (u r)
    have hself : rootPacketRealProjection (a r) = a r :=
      rootPacketRealProjection_eq_self_of_real_input (a r)
        (fun x => complexPacketRealVelocity (q x)) (coeFn_rootPacketRealProjection q)
    have h := ae_rootPacketRealProjection_eq_rootBandRealEvaluation (hK.union hK.neg) (haBand r)
    rw [hself] at h
    exact h
  obtain ⟨_, _, Q, _, hQ⟩ := exists_radialFourierGradient_operator (hK.union hK.neg)
  have hweight (r : ℝ) : MemLp (radialFourierGradient (a r)) 2 vol :=
    (Lp.memLp (Q (a r))).ae_eq (hQ (a r) (haBand r))
  have hphysical := memLp_and_integral_spatialGradientTensor_eq_radialFourierGradient hw
    (Eventually.of_forall haRep : ∀ᵐ r ∂μ, ∀ᵐ x ∂vol, a r x =
      complexAffineVelocity (w ((EuclideanSpace.equiv (Fin 3) ℝ) x, r)))
    (Eventually.of_forall hweight) haGrad
  exact ⟨hphysical.1, hphysical.2.trans_le haBudget⟩

end NavierStokes
