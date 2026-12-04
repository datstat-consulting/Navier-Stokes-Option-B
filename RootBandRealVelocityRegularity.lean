import AffineBandContinuumTest
import AffineBandContinuousRepresentative
import AffinePacketRepresentativeDerivative
import PeriodicAffineComplexMovingWeak

/-!
# Differentiable compact-band velocity representatives

Fourier reconstruction and real readout turn a differentiable packet path
into a pointwise velocity on the physical coordinates of the momentum equation.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace NNReal Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)

private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

noncomputable local instance : NormedSpace ℝ C³ := NormedSpace.complexToReal
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner
local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet

private noncomputable def packetRealMap {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℂ E] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ F] (A : E →L[ℂ] F) : E →L[ℝ] F :=
  A.restrictScalars ℝ

private noncomputable def compactBandProjection (K : Set V) (hK : IsCompact K) :
    Packet →L[ℝ] Packet := by
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  exact (packetFourierBand K).starProjection

private theorem compactBandProjection_mem (K : Set V) (hK : IsCompact K) (u : Packet) :
    compactBandProjection K hK u ∈ packetFourierBand K := by
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  unfold compactBandProjection
  exact (packetFourierBand K).starProjection_apply_mem u

private theorem compactBandProjection_eq {K : Set V} (hK : IsCompact K)
    {u : Packet} (hu : u ∈ packetFourierBand K) : compactBandProjection K hK u = u := by
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  unfold compactBandProjection
  exact Submodule.starProjection_eq_self_iff.mpr hu

private theorem norm_compactBandProjection_le (K : Set V) (hK : IsCompact K) (u : Packet) :
    ‖compactBandProjection K hK u‖ ≤ ‖u‖ := by
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  unfold compactBandProjection
  exact (packetFourierBand K).norm_starProjection_apply_le u

/-- Evaluation in real physical coordinates after projecting to a fixed compact Fourier band. -/
noncomputable def rootBandRealEvaluation (K : Set V) (hK : IsCompact K) (x : Space) :
    Packet →L[ℝ] Space :=
  let F := (Lp.fourierTransformₗᵢ V C³).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  let B := @packetRealMap Packet C³ _ _ _ _
    (IsScalarTower.restrictScalars ℝ ℂ Packet) (IsScalarTower.restrictScalars ℝ ℂ C³)
    (bandReconstruction K hK (chart.symm x))
  (complexPacketRealVelocity.comp B).comp (F.comp (compactBandProjection K hK))

private theorem rootBandRealEvaluation_apply (K : Set V) (hK : IsCompact K) (x : Space)
    (u : Packet) : rootBandRealEvaluation K hK x u =
      complexPacketRealVelocity
        (bandReconstruction K hK (chart.symm x) (𝓕 (compactBandProjection K hK u))) := rfl

/-- The canonical real velocity of a packet path in a fixed compact Fourier band. -/
noncomputable def rootBandRealVelocity (K : Set V) (hK : IsCompact K) (u : ℝ → Packet) :
    Velocity := fun z => rootBandRealEvaluation K hK z.1 (u z.2)

/-- Band packets and their real evaluations agree almost everywhere on the spatial slice. -/
theorem ae_rootBandRealEvaluation {K : Set V} (hK : IsCompact K)
    {u : Packet} (hu : u ∈ packetFourierBand K) :
    ∀ᵐ x ∂vol, complexPacketRealVelocity (u x) = rootBandRealEvaluation K hK (chart x) u := by
  filter_upwards [ae_bandReconstruction_fourier_eq hK u hu] with x hx
  rw [rootBandRealEvaluation_apply, compactBandProjection_eq hK hu,
    ContinuousLinearEquiv.symm_apply_apply]
  exact congrArg complexPacketRealVelocity hx.symm

private theorem contDiff_projectedBandReconstruction (K : Set V) (hK : IsCompact K) (u : Packet) :
    ContDiff ℝ ∞
      (fun y : V => bandReconstruction K hK y (𝓕 (compactBandProjection K hK u))) :=
  continuous_representative_of_compact_packetBand_smooth hK (compactBandProjection_mem K hK u)
    (continuous_bandReconstruction hK _) (ae_bandReconstruction_fourier_eq hK _ (compactBandProjection_mem K hK u))

/-- Each real reconstructed slice is smooth in the physical spatial variable. -/
theorem contDiff_rootBandRealEvaluation (K : Set V) (hK : IsCompact K) (u : Packet) :
    ContDiff ℝ ∞ (fun x => rootBandRealEvaluation K hK x u) := by
  simp only [rootBandRealEvaluation_apply]
  exact complexPacketRealVelocity.contDiff.comp
    ((contDiff_projectedBandReconstruction K hK u).comp chart.symm.contDiff)

/-- The time derivative at a fixed spatial point uses the same reconstruction. -/
theorem HasDerivWithinAt.rootBandRealVelocity_timeSlice
    {K : Set V} (hK : IsCompact K) {u : ℝ → Packet} {u' : Packet}
    {J : Set ℝ} {t : ℝ} (hu : HasDerivWithinAt u u' J t) (x : Space) :
    HasDerivWithinAt (fun s => rootBandRealVelocity K hK u (x, s))
      (rootBandRealEvaluation K hK x u') J t :=
  (rootBandRealEvaluation K hK x).hasFDerivAt.comp_hasDerivWithinAt t hu


private theorem exists_bound_fderiv_rootBandRealEvaluation (K : Set V) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u x, ‖fderiv ℝ (fun y => rootBandRealEvaluation K hK y u) x‖ ≤ C * ‖u‖ := by
  obtain ⟨r₀, hball₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : V)).mp hK.isBounded
  let r := max r₀ 0
  have hr : 0 ≤ r := le_max_right _ _
  have hball : K ⊆ Metric.closedBall (0 : V) r :=
    hball₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  let C := (2 * Real.pi) * r * Real.sqrt (vol (Metric.closedBall (0 : V) r)).toReal
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by positivity) hr) (Real.sqrt_nonneg _)
  refine ⟨‖complexPacketRealVelocity‖ * (C * ‖chart.symm.toContinuousLinearMap‖),
    mul_nonneg (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)), ?_⟩
  intro u x
  let v := compactBandProjection K hK u
  let F (y : V) := bandReconstruction K hK y (𝓕 v)
  have hF : ContDiff ℝ ∞ F := contDiff_projectedBandReconstruction K hK u
  have hv : v ∈ packetFourierBand K := compactBandProjection_mem K hK u
  have hbound : ‖fderiv ℝ F (chart.symm x)‖ ≤ C * ‖u‖ :=
    (norm_fderiv_continuous_packetRepresentative_le hr hball hv hF.continuous
      (ae_bandReconstruction_fourier_eq hK v hv) (chart.symm x)).trans
        (mul_le_mul_of_nonneg_left (norm_compactBandProjection_le K hK u) hC)
  have hderiv := complexPacketRealVelocity.hasFDerivAt.comp x
    (((hF.differentiable (by simp) (chart.symm x)).hasFDerivAt).comp x
      chart.symm.toContinuousLinearMap.hasFDerivAt)
  simp only [rootBandRealEvaluation_apply]
  change ‖fderiv ℝ (complexPacketRealVelocity ∘ F ∘ chart.symm) x‖ ≤ _
  rw [hderiv.fderiv]
  calc
    _ ≤ ‖complexPacketRealVelocity‖ *
        (‖fderiv ℝ F (chart.symm x)‖ * ‖chart.symm.toContinuousLinearMap‖) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ ‖complexPacketRealVelocity‖ * ((C * ‖u‖) * ‖chart.symm.toContinuousLinearMap‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbound (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

private theorem exists_lipschitzWith_rootBandRealEvaluation (K : Set V) (hK : IsCompact K) :
    ∃ C : ℝ≥0, LipschitzWith C (rootBandRealEvaluation K hK) := by
  obtain ⟨C, hC, hbound⟩ := exists_bound_fderiv_rootBandRealEvaluation K hK
  refine ⟨⟨C, hC⟩, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (norm_nonneg _))
  intro u
  let c : ℝ≥0 := ⟨C * ‖u‖, mul_nonneg hC (norm_nonneg _)⟩
  have hlip : LipschitzWith c (fun z => rootBandRealEvaluation K hK z u) :=
    lipschitzWith_of_nnnorm_fderiv_le ((contDiff_rootBandRealEvaluation K hK u).differentiable (by simp))
      (fun z => NNReal.coe_le_coe.mp (hbound u z))
  calc
    ‖(rootBandRealEvaluation K hK x - rootBandRealEvaluation K hK y) u‖
        ≤ (C * ‖u‖) * ‖x - y‖ := by
          simpa only [ContinuousLinearMap.sub_apply, dist_eq_norm, c] using hlip.dist_le_mul x y
    _ = _ := by ring


private theorem hasFDerivWithinAt_bandEvaluationCross {K : Set V} (hK : IsCompact K)
    {u : ℝ → Packet} {J : Set ℝ} {x : Space} {t : ℝ} (ht : ContinuousWithinAt u J t) :
    HasFDerivWithinAt
      (fun q : Space × ℝ =>
        (rootBandRealEvaluation K hK q.1 - rootBandRealEvaluation K hK x) (u q.2 - u t))
      (0 : (Space × ℝ) →L[ℝ] Space) (univ ×ˢ J) (x, t) := by
  obtain ⟨L, hL⟩ := exists_lipschitzWith_rootBandRealEvaluation K hK
  have hsnd : ContinuousWithinAt (fun q : Space × ℝ => q.2) (univ ×ˢ J) (x, t) :=
    continuous_snd.continuousAt.continuousWithinAt
  have hmaps : MapsTo (fun q : Space × ℝ => q.2) (univ ×ˢ J) J := fun _ hq => hq.2
  have hcont : Tendsto (fun q : Space × ℝ => u q.2) (𝓝[univ ×ˢ J] (x, t)) (𝓝 (u t)) :=
    ht.tendsto.comp (hsnd.tendsto_nhdsWithin hmaps)
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hLipPos : 0 < (L : ℝ) + 1 := by positivity
  filter_upwards [Metric.tendsto_nhds.mp hcont (ε / ((L : ℝ) + 1)) (div_pos hε hLipPos)] with q hq
  have hεq : (L : ℝ) * ‖u q.2 - u t‖ ≤ ε := by
    rw [dist_eq_norm] at hq
    calc
      (L : ℝ) * ‖u q.2 - u t‖ ≤ ((L : ℝ) + 1) * ‖u q.2 - u t‖ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
      _ ≤ ε := by rw [mul_comm]; exact (le_div_iff₀ hLipPos).mp hq.le
  have hspace : ‖q.1 - x‖ ≤ ‖q - (x, t)‖ := by
    change ‖q.1 - x‖ ≤ max ‖q.1 - x‖ ‖q.2 - t‖
    exact le_max_left _ _
  have hdist : ‖rootBandRealEvaluation K hK q.1 - rootBandRealEvaluation K hK x‖ ≤
      (L : ℝ) * ‖q.1 - x‖ := by
    simpa only [dist_eq_norm] using hL.dist_le_mul q.1 x
  simp only [sub_self, ContinuousLinearMap.zero_apply, sub_zero]
  calc
    _ ≤ ‖rootBandRealEvaluation K hK q.1 - rootBandRealEvaluation K hK x‖ * ‖u q.2 - u t‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ ((L : ℝ) * ‖q.1 - x‖) * ‖u q.2 - u t‖ :=
      mul_le_mul_of_nonneg_right hdist (norm_nonneg _)
    _ = ((L : ℝ) * ‖u q.2 - u t‖) * ‖q.1 - x‖ := by ring
    _ ≤ ε * ‖q - (x, t)‖ := mul_le_mul hεq hspace (norm_nonneg _) hε.le

/-- Joint within-derivative of the real velocity, with the spatial derivative and
    the readout of the packet derivative in the two slots. -/
theorem HasDerivWithinAt.hasFDerivWithinAt_rootBandRealVelocity
    {K : Set V} (hK : IsCompact K) {u : ℝ → Packet} {u' : Packet}
    {J : Set ℝ} {t : ℝ} (hu : HasDerivWithinAt u u' J t) (x : Space) :
    HasFDerivWithinAt (rootBandRealVelocity K hK u)
      ((fderiv ℝ (fun y => rootBandRealEvaluation K hK y (u t)) x).comp
        (ContinuousLinearMap.fst ℝ Space ℝ) +
        (ContinuousLinearMap.toSpanSingleton ℝ (rootBandRealEvaluation K hK x u')).comp
          (ContinuousLinearMap.snd ℝ Space ℝ)) (univ ×ˢ J) (x, t) := by
  let fst := ContinuousLinearMap.fst ℝ Space ℝ
  let snd := ContinuousLinearMap.snd ℝ Space ℝ
  have hx := ((contDiff_rootBandRealEvaluation K hK (u t)).differentiable (by simp) x).hasFDerivAt
  have hspace := (hx.comp (x, t) fst.hasFDerivAt).hasFDerivWithinAt (s := univ ×ˢ J)
  have hmaps : MapsTo snd (univ ×ˢ J) J := fun _ hq => hq.2
  have htime := (HasDerivWithinAt.rootBandRealVelocity_timeSlice hK hu x).hasFDerivWithinAt.comp
    (x, t) snd.hasFDerivAt.hasFDerivWithinAt hmaps
  have hconstant := hasFDerivWithinAt_const (𝕜 := ℝ) (rootBandRealEvaluation K hK x (u t)) (x, t) (univ ×ˢ J)
  have hcross := hasFDerivWithinAt_bandEvaluationCross hK (x := x) hu.continuousWithinAt
  have h := ((hspace.add htime).sub hconstant).add hcross
  simp only [sub_zero, add_zero] at h
  let R := rootBandRealEvaluation K hK
  have hpoint (q : Space × ℝ) : rootBandRealVelocity K hK u q =
      (R q.1 (u t) + R x (u q.2) - R x (u t)) + (R q.1 - R x) (u q.2 - u t) := by
    change R q.1 (u q.2) = _
    simp only [ContinuousLinearMap.sub_apply, map_sub]
    abel
  exact h.congr (fun q _ => hpoint q) (hpoint (x, t))


/-- The reconstructed velocity is continuous on a strip whenever the packet path is continuous there. -/
theorem continuousOn_rootBandRealVelocity {K : Set V} (hK : IsCompact K)
    {u : ℝ → Packet} {J : Set ℝ} (hu : ContinuousOn u J) :
    ContinuousOn (rootBandRealVelocity K hK u) (univ ×ˢ J) := by
  obtain ⟨L, hL⟩ := exists_lipschitzWith_rootBandRealEvaluation K hK
  have htime := hu.comp continuous_snd.continuousOn
    (show MapsTo (fun q : Space × ℝ => q.2) (univ ×ˢ J) J from fun _ hq => hq.2)
  exact (hL.continuous.comp continuous_fst).continuousOn.clm_apply htime

end NavierStokes
