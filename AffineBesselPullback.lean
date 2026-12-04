import AffineBesselTime
import AffineSlabBounds
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Topology.UniformSpace.Ascoli

/-!
# Determinant-one pullback on the negative Bessel coordinate

Fourier covariance composes the spectrum with the inverse adjoint.
Conjugation by the Bessel weight adds a bounded ratio of the weights at
the two frequencies. The inverse pullback cancels this ratio.
-/

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform NNReal Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "L²" F:max => Lp F 2 (volume : Measure V)

/-- An upper bound for the change of the negative Bessel weight under
    the inverse-adjoint frequency map. -/
noncomputable def affineBesselPullbackBound (s : ℝ) (A : V ≃L[ℝ] V) : ℝ :=
  (max 1 ‖A.symm.toContinuousLinearMap‖ ^ (2 : ℕ)) ^ (s / 2)

/-- The output weight divided by the weight at the transported frequency. -/
noncomputable def affineBesselWeightRatio (s : ℝ) (A : V ≃L[ℝ] V) (ξ : V) : ℝ :=
  annularSobolevWeight (-s) ξ / annularSobolevWeight (-s) (A.symm.toContinuousLinearMap.adjoint ξ)

private theorem continuous_affineBesselWeightRatio (s : ℝ) (A : V ≃L[ℝ] V) :
    Continuous (affineBesselWeightRatio s A) :=
  (continuous_annularSobolevWeight (-s)).div
    ((continuous_annularSobolevWeight (-s)).comp A.symm.toContinuousLinearMap.adjoint.continuous)
    (fun _ => (annularSobolevWeight_pos _ _).ne')

private theorem affineBesselWeightRatio_pos (s : ℝ) (A : V ≃L[ℝ] V) (ξ : V) :
    0 < affineBesselWeightRatio s A ξ :=
  div_pos (annularSobolevWeight_pos _ _) (annularSobolevWeight_pos _ _)

private theorem affineBesselWeightRatio_le {s : ℝ} (hs : 0 ≤ s) (A : V ≃L[ℝ] V) (ξ : V) :
    affineBesselWeightRatio s A ξ ≤ affineBesselPullbackBound s A := by
  let η := A.symm.toContinuousLinearMap.adjoint ξ
  let c := max 1 ‖A.symm.toContinuousLinearMap‖
  have hc : 1 ≤ c := le_max_left _ _
  have hη : ‖η‖ ≤ c * ‖ξ‖ := by
    refine (A.symm.toContinuousLinearMap.adjoint.le_opNorm ξ).trans ?_
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  have hsq₁ : (1 : ℝ) ≤ c ^ 2 := one_le_pow₀ hc
  have hsq₂ : ‖η‖ ^ 2 ≤ c ^ 2 * ‖ξ‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg η) hη 2
  have hbase : 1 + ‖η‖ ^ 2 ≤ c ^ 2 * (1 + ‖ξ‖ ^ 2) := by
    rw [mul_add, mul_one]
    exact add_le_add hsq₁ hsq₂
  have hmul (x : V) : annularSobolevWeight s x * annularSobolevWeight (-s) x = 1 := by
    rw [← annularSobolevWeight_add, add_neg_cancel, annularSobolevWeight_zero]
  have hratio : affineBesselWeightRatio s A ξ = annularSobolevWeight s η / annularSobolevWeight s ξ := by
    apply (div_eq_div_iff (annularSobolevWeight_pos (-s) η).ne'
      (annularSobolevWeight_pos s ξ).ne').2
    rw [mul_comm (annularSobolevWeight (-s) ξ), hmul ξ, hmul η]
  rw [hratio, div_le_iff₀ (annularSobolevWeight_pos s ξ)]
  change annularSobolevWeight s η ≤ (c ^ (2 : ℕ)) ^ (s / 2) * annularSobolevWeight s ξ
  unfold annularSobolevWeight
  exact (Real.rpow_le_rpow (by positivity) hbase (by positivity)).trans_eq
    (Real.mul_rpow (by positivity) (by positivity))

private theorem affineBesselPullbackBound_nonneg (s : ℝ) (A : V ≃L[ℝ] V) :
    0 ≤ affineBesselPullbackBound s A := by
  unfold affineBesselPullbackBound
  positivity

section Pullback

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

private noncomputable def affineBesselMultiplier (s : ℝ) (A : V ≃L[ℝ] V) (ξ : V) : F →L[ℝ] F :=
  affineBesselWeightRatio s A ξ • ContinuousLinearMap.id ℝ F

omit [CompleteSpace F] in
private theorem aestronglyMeasurable_affineBesselMultiplier (s : ℝ) (A : V ≃L[ℝ] V) :
    AEStronglyMeasurable (affineBesselMultiplier (F := F) s A) (volume : Measure V) :=
  ((continuous_affineBesselWeightRatio s A).smul continuous_const).aestronglyMeasurable

omit [CompleteSpace F] in
private theorem norm_affineBesselMultiplier_le {s : ℝ} (hs : 0 ≤ s) (A : V ≃L[ℝ] V) :
    ∀ᵐ ξ ∂(volume : Measure V), ‖affineBesselMultiplier (F := F) s A ξ‖ ≤ affineBesselPullbackBound s A :=
  Eventually.of_forall fun ξ => by
    rw [affineBesselMultiplier, norm_smul, Real.norm_of_nonneg (affineBesselWeightRatio_pos s A ξ).le]
    exact (mul_le_of_le_one_right (affineBesselWeightRatio_pos s A ξ).le ContinuousLinearMap.norm_id_le).trans
      (affineBesselWeightRatio_le hs A ξ)

private noncomputable def affineFrequencyPullback (A : V ≃L[ℝ] V)
    (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) : L² F →ₗᵢ[ℝ] L² F :=
  Lp.compMeasurePreservingₗᵢ ℝ A.symm.toContinuousLinearMap.adjoint
    (affine_inverse_adjoint_measurePreserving_of_det_one A hdet)

/-- Spatial pullback by a determinant-one frame on the negative
    Fourier Bessel coordinate. -/
noncomputable def negativeBesselAffinePullback (s : ℝ) (hs : 0 ≤ s) (A : V ≃L[ℝ] V)
    (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) : L² F →L[ℝ] L² F :=
  (pointwiseL2Operator (affineBesselMultiplier s A) (aestronglyMeasurable_affineBesselMultiplier s A)
    (affineBesselPullbackBound_nonneg s A) (norm_affineBesselMultiplier_le hs A)).comp
      (affineFrequencyPullback A hdet).toContinuousLinearMap

omit [CompleteSpace F] in
theorem coeFn_negativeBesselAffinePullback (s : ℝ) (hs : 0 ≤ s) (A : V ≃L[ℝ] V)
    (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) (z : L² F) :
    (negativeBesselAffinePullback s hs A hdet z : V → F) =ᵐ[volume]
      fun ξ => affineBesselWeightRatio s A ξ • z (A.symm.toContinuousLinearMap.adjoint ξ) := by
  have hη := affine_inverse_adjoint_measurePreserving_of_det_one A hdet
  have ha := Lp.coeFn_compMeasurePreserving z hη
  have hb := coeFn_pointwiseL2Operator (aestronglyMeasurable_affineBesselMultiplier s A)
    (affineBesselPullbackBound_nonneg s A) (norm_affineBesselMultiplier_le hs A)
    (affineFrequencyPullback A hdet z)
  filter_upwards [ha, hb] with ξ hξ hB
  rw [show negativeBesselAffinePullback s hs A hdet z ξ =
    affineBesselWeightRatio s A ξ • affineFrequencyPullback A hdet z ξ from hB]
  exact congrArg (fun v : F => affineBesselWeightRatio s A ξ • v) hξ

omit [CompleteSpace F] in
theorem norm_negativeBesselAffinePullback_le (s : ℝ) (hs : 0 ≤ s) (A : V ≃L[ℝ] V)
    (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) :
    ‖negativeBesselAffinePullback (F := F) s hs A hdet‖ ≤ affineBesselPullbackBound s A := by
  apply ContinuousLinearMap.opNorm_le_bound _ (affineBesselPullbackBound_nonneg s A)
  intro z
  let B : L² F →L[ℝ] L² F :=
    pointwiseL2Operator (affineBesselMultiplier s A) (aestronglyMeasurable_affineBesselMultiplier s A)
      (affineBesselPullbackBound_nonneg s A) (norm_affineBesselMultiplier_le hs A)
  change ‖B (affineFrequencyPullback A hdet z)‖ ≤ _
  have hB : ‖B‖ ≤ affineBesselPullbackBound s A :=
    norm_pointwiseL2Operator_le (aestronglyMeasurable_affineBesselMultiplier s A)
      (affineBesselPullbackBound_nonneg s A) (norm_affineBesselMultiplier_le hs A)
  simpa only [LinearIsometry.norm_map] using B.le_of_opNorm_le hB (affineFrequencyPullback A hdet z)

theorem negativeBesselAffinePullback_snapshot (s : ℝ) (hs : 0 ≤ s) (A : V ≃L[ℝ] V)
    (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) (u : L² F) :
    negativeBesselAffinePullback s hs A hdet (negativeBesselSnapshot s hs u) =
      negativeBesselSnapshot s hs (Lp.compMeasurePreserving A (affine_measurePreserving_of_det_one A hdet) u) := by
  let z := negativeBesselSnapshot s hs u
  let U := Lp.compMeasurePreserving A (affine_measurePreserving_of_det_one A hdet) u
  let B := A.symm.toContinuousLinearMap.adjoint
  have hη := affine_inverse_adjoint_measurePreserving_of_det_one A hdet
  have hF : (𝓕 U : L² F) = Lp.compMeasurePreserving B hη (𝓕 u) :=
    fourierLp_affine_pullback A (affine_measurePreserving_of_det_one A hdet) hη u
  have hU := represents_negativeBesselSnapshot s hs U
  rw [RepresentsFourierSobolev, hF] at hU
  have hz := (represents_negativeBesselSnapshot s hs u).comp_tendsto hη.quasiMeasurePreserving.tendsto_ae
  apply Lp.ext
  filter_upwards [coeFn_negativeBesselAffinePullback s hs A hdet z, hU, hz,
    Lp.coeFn_compMeasurePreserving (𝓕 u) hη] with ξ hleft hright hzξ hf
  change negativeBesselAffinePullback s hs A hdet z ξ = negativeBesselSnapshot s hs U ξ
  change z (B ξ) = annularSobolevWeight (-s) (B ξ) • (𝓕 u) (B ξ) at hzξ
  rw [hleft, hright, hf, Function.comp_apply, hzξ, smul_smul, affineBesselWeightRatio,
    div_mul_cancel₀ _ (annularSobolevWeight_pos _ _).ne']

theorem affine_frame_det_symm_eq_one (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) :
    LinearMap.det A.symm.toLinearEquiv.toLinearMap = 1 := by
  change LinearMap.det (A.toLinearEquiv.symm : V →ₗ[ℝ] V) = 1
  rw [LinearEquiv.det_coe_symm, hdet, inv_one]

omit [CompleteSpace F] in
theorem negativeBesselAffinePullback_symm_apply (s : ℝ) (hs : 0 ≤ s) (A : V ≃L[ℝ] V)
    (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    (hdetSymm : LinearMap.det A.symm.toLinearEquiv.toLinearMap = 1) (z : L² F) :
    negativeBesselAffinePullback s hs A.symm hdetSymm (negativeBesselAffinePullback s hs A hdet z) = z := by
  have hcomp : A.toContinuousLinearMap.comp A.symm.toContinuousLinearMap = ContinuousLinearMap.id ℝ V :=
    ContinuousLinearMap.ext A.apply_symm_apply
  have hadj : A.symm.toContinuousLinearMap.adjoint.comp A.toContinuousLinearMap.adjoint =
      ContinuousLinearMap.id ℝ V := by
    rw [← ContinuousLinearMap.adjoint_comp, hcomp, ContinuousLinearMap.adjoint_id]
  have hη := affine_inverse_adjoint_measurePreserving_of_det_one A.symm hdetSymm
  have h := (coeFn_negativeBesselAffinePullback s hs A hdet z).comp_tendsto hη.quasiMeasurePreserving.tendsto_ae
  apply Lp.ext
  filter_upwards [coeFn_negativeBesselAffinePullback s hs A.symm hdetSymm
    (negativeBesselAffinePullback s hs A hdet z), h] with ξ hξ h'
  change negativeBesselAffinePullback s hs A.symm hdetSymm (negativeBesselAffinePullback s hs A hdet z) ξ = z ξ
  rw [hξ]
  change negativeBesselAffinePullback s hs A hdet z (A.toContinuousLinearMap.adjoint ξ) =
    affineBesselWeightRatio s A (A.toContinuousLinearMap.adjoint ξ) •
      z (A.symm.toContinuousLinearMap.adjoint (A.toContinuousLinearMap.adjoint ξ)) at h'
  have hB : A.symm.toContinuousLinearMap.adjoint (A.toContinuousLinearMap.adjoint ξ) = ξ :=
    congrArg (fun L : V →L[ℝ] V => L ξ) hadj
  rw [ContinuousLinearEquiv.symm_symm, h', smul_smul]
  have hratio : affineBesselWeightRatio s A.symm ξ * affineBesselWeightRatio s A
      (A.toContinuousLinearMap.adjoint ξ) = 1 := by
    change (annularSobolevWeight (-s) ξ / annularSobolevWeight (-s) (A.toContinuousLinearMap.adjoint ξ)) *
      (annularSobolevWeight (-s) (A.toContinuousLinearMap.adjoint ξ) /
        annularSobolevWeight (-s) (A.symm.toContinuousLinearMap.adjoint (A.toContinuousLinearMap.adjoint ξ))) = 1
    rw [hB]
    field_simp [(annularSobolevWeight_pos (-s) ξ).ne',
      (annularSobolevWeight_pos (-s) (A.toContinuousLinearMap.adjoint ξ)).ne']
  rw [hB, hratio, one_smul]

omit [CompleteSpace F] in
theorem norm_negativeBesselAffinePullback_le_of_inverse_norm_le (s : ℝ) (hs : 0 ≤ s)
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    {M : ℝ} (hM : ‖A.symm.toContinuousLinearMap‖ ≤ M) :
    ‖negativeBesselAffinePullback (F := F) s hs A hdet‖ ≤ (max 1 M ^ (2 : ℕ)) ^ (s / 2) := by
  apply (norm_negativeBesselAffinePullback_le (F := F) s hs A hdet).trans
  unfold affineBesselPullbackBound
  exact Real.rpow_le_rpow (by positivity)
    (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) (max_le_max le_rfl hM) 2) (by positivity)

theorem denseRange_negativeBesselSnapshot (s : ℝ) (hs : 0 ≤ s) :
    DenseRange (negativeBesselSnapshot (F := F) s hs) := by
  refine (dense_fourierSobolevCoordinates_schwartz (F := F) (-s)).mono ?_
  rintro z ⟨φ, hφ⟩
  exact ⟨φ.toLp 2 volume, (represents_negativeBesselSnapshot s hs _).unique hφ⟩

set_option maxHeartbeats 600000 in
/-- Strong continuity of the pullback in the frame and the Bessel
    coordinate, with a common inverse-frame bound. -/
theorem continuous_negativeBesselAffinePullback {X : Type*} [TopologicalSpace X]
    (s : ℝ) (hs : 0 ≤ s) {A : X → V ≃L[ℝ] V}
    (hdet : ∀ x, LinearMap.det (A x).toLinearEquiv.toLinearMap = 1)
    (hA : Continuous (fun x => (A x).toContinuousLinearMap))
    {M : ℝ} (hM : ∀ x, ‖(A x).symm.toContinuousLinearMap‖ ≤ M) {z : X → L² F} (hz : Continuous z) :
    Continuous (fun x => negativeBesselAffinePullback s hs (A x) (hdet x) (z x)) := by
  let P (x : X) : L² F →L[ℝ] L² F := negativeBesselAffinePullback s hs (A x) (hdet x)
  let C : ℝ≥0 := ⟨(max 1 M ^ (2 : ℕ)) ^ (s / 2), by positivity⟩
  have hP (x : X) : ‖P x‖ ≤ (C : ℝ) :=
    norm_negativeBesselAffinePullback_le_of_inverse_norm_le s hs (A x) (hdet x) (hM x)
  have hLip (x : X) : LipschitzWith C (P x) :=
    (P x).lipschitz.weaken (show ‖P x‖₊ ≤ C from hP x)
  have hEq := (LipschitzWith.uniformEquicontinuous (fun x u => P x u) C hLip).equicontinuous
  have hphys (u : L² F) :
      Continuous (fun x => Lp.compMeasurePreserving (A x) (affine_measurePreserving_of_det_one (A x) (hdet x)) u) := by
    let f (x : X) : C(V, V) := ⟨A x, (A x).continuous⟩
    have hf : Continuous f := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact (hA.comp continuous_fst).clm_apply continuous_snd
    exact continuous_const.compMeasurePreservingLp hf
      (fun x => affine_measurePreserving_of_det_one (A x) (hdet x)) ENNReal.ofNat_ne_top
  have hfixed (u : L² F) : Continuous (fun x => P x u) := by
    apply continuous_iff_continuousAt.2
    intro x
    have hclosed : IsClosed {u | Tendsto (fun y => P y u) (𝓝 x) (𝓝 (P x u))} :=
      hEq.isClosed_setOf_tendsto (P x).continuous
    refine (denseRange_negativeBesselSnapshot (F := F) s hs).induction_on u hclosed fun v => ?_
    change Tendsto (fun y => P y (negativeBesselSnapshot s hs v)) (𝓝 x)
      (𝓝 (P x (negativeBesselSnapshot s hs v)))
    simpa only [P, negativeBesselAffinePullback_snapshot] using
      ((continuous_negativeBesselSnapshot s hs).comp (hphys v)).tendsto x
  apply continuous_iff_continuousAt.2
  intro x
  have hdelta : Tendsto (fun y => ‖z y - z x‖) (𝓝 x) (𝓝 0) := by
    have hconst : Tendsto (fun _ : X => z x) (𝓝 x) (𝓝 (z x)) := tendsto_const_nhds
    simpa only [sub_self, norm_zero] using ((hz.tendsto x).sub hconst).norm
  have hsmall : Tendsto (fun y => P y (z y - z x)) (𝓝 x) (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    have hlim : Tendsto (fun y => (C : ℝ) * ‖z y - z x‖) (𝓝 x) (𝓝 0) := by
      simpa only [mul_zero] using hdelta.const_mul (C : ℝ)
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun y => (P y).le_of_opNorm_le (hP y) _) hlim
  simpa only [map_sub, sub_add_cancel, zero_add] using hsmall.add ((hfixed (z x)).tendsto x)

end Pullback

end NavierStokes
