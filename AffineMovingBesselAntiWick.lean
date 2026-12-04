import AffineBesselPullback
import VectorBesselAntiWick

/-!
# Co-moving anti-Wick exhaustion

Transporting the window and both phase variables is conjugation by the
spatial pullback. This identity holds in the negative Bessel
coordinate. Compactness of the pulled-back inputs then makes the
expanding-mask convergence uniform over a compact family of frames.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Signal" => SignalL2 V
local notation "Packet" => AffinePacketVectorL2
private noncomputable abbrev phaseVolume := (volume : Measure V).prod (volume : Measure V)

noncomputable abbrev transportedWindow (A : V ≃L[ℝ] V) (ψ : 𝓢(V, ℂ)) : 𝓢(V, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A ψ

noncomputable abbrev transportedPhase (A : V ≃L[ℝ] V) : V × V → V × V :=
  Prod.map A A.symm.toContinuousLinearMap.adjoint

theorem measurePreserving_transportedPhase (A : V ≃L[ℝ] V)
    (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) :
    MeasurePreserving (transportedPhase A) phaseVolume phaseVolume :=
  (affine_measurePreserving_of_det_one A hdet).prod (affine_inverse_adjoint_measurePreserving_of_det_one A hdet)

theorem transportedWindow_normalized (ψ : 𝓢(V, ℂ))
    (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1) (A : V ≃L[ℝ] V)
    (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) :
    (∫⁻ y : V, ‖transportedWindow A ψ y‖ₑ ^ (2 : ℕ)) = 1 :=
  (lintegral_sq_schwartz_pullback ψ A (affine_measurePreserving_of_det_one A hdet)).trans hψ

theorem shortTimeAntiWick_transported_apply (ψ : 𝓢(V, ℂ))
    (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1) (A : V ≃L[ℝ] V)
    (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    {a : V × V → ℝ} (ha : Measurable a) (hb : ∀ x, |a x| ≤ 1) (u : Signal) :
    let hA := affine_measurePreserving_of_det_one A hdet
    shortTimeAntiWick (transportedWindow A ψ) (transportedWindow_normalized ψ hψ A hdet)
      (a ∘ transportedPhase A) (ha.comp (measurePreserving_transportedPhase A hdet).measurable)
      (fun p => hb (transportedPhase A p)) (Lp.compMeasurePreserving A hA u) =
    Lp.compMeasurePreserving A hA (shortTimeAntiWick ψ hψ a ha hb u) := by
  intro hA
  let hAinv := affine_measurePreserving_of_det_one A.symm (affine_frame_det_symm_eq_one A hdet)
  let U : Signal →ₗᵢ[ℂ] Signal := Lp.compMeasurePreservingₗᵢ ℂ A hA
  let Ui : Signal →ₗᵢ[ℂ] Signal := Lp.compMeasurePreservingₗᵢ ℂ A.symm hAinv
  have hUi (v : Signal) : U (Ui v) = v := by
    have hv := (Lp.coeFn_compMeasurePreserving v hAinv).comp_tendsto hA.quasiMeasurePreserving.tendsto_ae
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (Ui v) hA, hv] with x hx hx'
    change (Ui v) (A x) = v (A.symm (A x)) at hx'
    rw [show (U (Ui v)) x = (Ui v) (A x) from hx, hx', A.symm_apply_apply]
  let Q := shortTimeAntiWick ψ hψ a ha hb
  let QA := shortTimeAntiWick (transportedWindow A ψ) (transportedWindow_normalized ψ hψ A hdet)
    (a ∘ transportedPhase A) (ha.comp (measurePreserving_transportedPhase A hdet).measurable)
    (fun p => hb (transportedPhase A p))
  have hp (v : Signal) : ⟪QA (U u), v⟫_ℂ = ⟪U (Q u), v⟫_ℂ := by
    rw [← hUi v, U.inner_map_map]
    exact shortTimeAntiWick_pullback_inner ψ hψ A hA
      (affine_inverse_adjoint_measurePreserving_of_det_one A hdet) ha hb u (Ui v)
  have hzero : ⟪QA (U u) - U (Q u), QA (U u) - U (Q u)⟫_ℂ = 0 := by
    rw [inner_sub_left, hp, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

private theorem negativeBesselAntiWick_transported_apply (ψ : 𝓢(V, ℂ))
    (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1) (s : ℝ) (hs : 0 ≤ s)
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    {a : V × V → ℝ} (ha : Measurable a) (hb : ∀ x, |a x| ≤ 1) (z : Signal) :
    negativeBesselAntiWick (transportedWindow A ψ) (transportedWindow_normalized ψ hψ A hdet) s hs
      (a ∘ transportedPhase A) (ha.comp (measurePreserving_transportedPhase A hdet).measurable)
      (fun p => hb (transportedPhase A p)) (negativeBesselAffinePullback s hs A hdet z) =
    negativeBesselAffinePullback s hs A hdet (negativeBesselAntiWick ψ hψ s hs a ha hb z) := by
  let P : Signal →L[ℝ] Signal := negativeBesselAffinePullback s hs A hdet
  let Q := negativeBesselAntiWick ψ hψ s hs a ha hb
  let QA := negativeBesselAntiWick (transportedWindow A ψ) (transportedWindow_normalized ψ hψ A hdet)
    s hs (a ∘ transportedPhase A) (ha.comp (measurePreserving_transportedPhase A hdet).measurable)
    (fun p => hb (transportedPhase A p))
  change QA (P z) = P (Q z)
  refine (denseRange_negativeBesselSnapshot (F := ℂ) s hs).induction_on z
    (isClosed_eq (QA.continuous.comp P.continuous) (P.continuous.comp Q.continuous)) fun u => ?_
  simp only [P, Q, QA, negativeBesselAffinePullback_snapshot, negativeBesselAntiWick_apply_snapshot]
  rw [shortTimeAntiWick_transported_apply ψ hψ A hdet ha hb u]

private theorem vectorL2Coordinates_negativeBesselAffinePullback (s : ℝ) (hs : 0 ≤ s)
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) (z : Packet) (i : Fin 3) :
    vectorL2Coordinates volume (negativeBesselAffinePullback s hs A hdet z) i =
      negativeBesselAffinePullback s hs A hdet (vectorL2Coordinates volume z i) := by
  let w := negativeBesselAffinePullback s hs A hdet z
  let v := vectorL2Coordinates volume z i
  have hη := affine_inverse_adjoint_measurePreserving_of_det_one A hdet
  have hv := (ae_vectorL2Coordinates volume z i).comp_tendsto hη.quasiMeasurePreserving.tendsto_ae
  apply Lp.ext
  filter_upwards [ae_vectorL2Coordinates volume w i, coeFn_negativeBesselAffinePullback s hs A hdet z,
    coeFn_negativeBesselAffinePullback s hs A hdet v, hv] with ξ hw hW hV hvξ
  change vectorL2Coordinates volume w i ξ = negativeBesselAffinePullback s hs A hdet v ξ
  rw [hw, hW, hV]
  change v (A.symm.toContinuousLinearMap.adjoint ξ) = z (A.symm.toContinuousLinearMap.adjoint ξ) i at hvξ
  exact congrArg (fun a : ℂ => affineBesselWeightRatio s A ξ • a) hvξ.symm

/-- The weighted vector anti-Wick operator intertwines with
    determinant-one pullback when its window and mask are transported. -/
theorem vectorNegativeBesselAntiWick_transported_apply (ψ : 𝓢(V, ℂ))
    (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1) (s : ℝ) (hs : 0 ≤ s)
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    {a : V × V → ℝ} (ha : Measurable a) (hb : ∀ x, |a x| ≤ 1) (z : Packet) :
    let ψA := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A ψ
    let κ := Prod.map A A.symm.toContinuousLinearMap.adjoint
    let hA := affine_measurePreserving_of_det_one A hdet
    let hκ := hA.prod (affine_inverse_adjoint_measurePreserving_of_det_one A hdet)
    vectorNegativeBesselAntiWick ψA ((lintegral_sq_schwartz_pullback ψ A hA).trans hψ) s hs (a ∘ κ)
      (ha.comp hκ.measurable) (fun p => hb (κ p)) (negativeBesselAffinePullback s hs A hdet z) =
    negativeBesselAffinePullback s hs A hdet (vectorNegativeBesselAntiWick ψ hψ s hs a ha hb z) := by
  dsimp only
  apply (vectorL2Coordinates volume).injective
  apply WithLp.ofLp_injective 2
  funext i
  simp only [vectorL2Coordinates_vectorNegativeBesselAntiWick, vectorL2Coordinates_negativeBesselAffinePullback]
  exact negativeBesselAntiWick_transported_apply ψ hψ s hs A hdet ha hb (vectorL2Coordinates volume z i)

/-- The expanding masks conjugated into the moving frame. -/
noncomputable def movingVectorNegativeBesselAntiWick (ψ : 𝓢(V, ℂ))
    (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1) (s : ℝ) (hs : 0 ≤ s)
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) (n : ℕ) : Packet →L[ℝ] Packet :=
  (negativeBesselAffinePullback s hs A hdet).comp ((expandingVectorNegativeBesselAntiWick ψ hψ s hs n).comp
    (negativeBesselAffinePullback s hs A.symm (affine_frame_det_symm_eq_one A hdet)))

theorem norm_movingVectorNegativeBesselAntiWick_le (ψ : 𝓢(V, ℂ))
    (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1) (s : ℝ) (hs : 0 ≤ s)
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) (n : ℕ) :
    ‖movingVectorNegativeBesselAntiWick ψ hψ s hs A hdet n‖ ≤
      affineBesselPullbackBound s A *
        (‖expandingVectorNegativeBesselAntiWick ψ hψ s hs n‖ * affineBesselPullbackBound s A.symm) := by
  let U : Packet →L[ℝ] Packet := negativeBesselAffinePullback s hs A hdet
  let P : Packet →L[ℝ] Packet := negativeBesselAffinePullback s hs A.symm (affine_frame_det_symm_eq_one A hdet)
  let Q := expandingVectorNegativeBesselAntiWick ψ hψ s hs n
  change ‖U.comp (Q.comp P)‖ ≤ affineBesselPullbackBound s A * (‖Q‖ * affineBesselPullbackBound s A.symm)
  have hU : ‖U‖ ≤ affineBesselPullbackBound s A := norm_negativeBesselAffinePullback_le s hs A hdet
  have hP : ‖P‖ ≤ affineBesselPullbackBound s A.symm :=
    norm_negativeBesselAffinePullback_le s hs A.symm (affine_frame_det_symm_eq_one A hdet)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hU ((ContinuousLinearMap.opNorm_comp_le Q P).trans
      (mul_le_mul_of_nonneg_left hP (norm_nonneg Q))) (norm_nonneg _) (norm_nonneg U |>.trans hU))

/-- Conjugation realizes the transported expanding window and phase
    mask as the moving negative-order operator. -/
theorem movingVectorNegativeBesselAntiWick_eq_transported (ψ : 𝓢(V, ℂ))
    (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1) (s : ℝ) (hs : 0 ≤ s)
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) (n : ℕ) :
    let ψA := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A ψ
    let κ := Prod.map A A.symm.toContinuousLinearMap.adjoint
    let hA := affine_measurePreserving_of_det_one A hdet
    let hκ := hA.prod (affine_inverse_adjoint_measurePreserving_of_det_one A hdet)
    movingVectorNegativeBesselAntiWick ψ hψ s hs A hdet n =
      vectorNegativeBesselAntiWick ψA ((lintegral_sq_schwartz_pullback ψ A hA).trans hψ) s hs
        (expandingAntiWickMask n ∘ κ) ((measurable_expandingAntiWickMask n).comp hκ.measurable)
        (fun p => by
          change |expandingAntiWickMask n (κ p)| ≤ 1
          rw [abs_of_nonneg (expandingAntiWickMask_mem_Icc n (κ p)).1]
          exact (expandingAntiWickMask_mem_Icc n (κ p)).2) := by
  dsimp only
  apply ContinuousLinearMap.ext
  intro z
  let w : Packet := negativeBesselAffinePullback s hs A.symm (affine_frame_det_symm_eq_one A hdet) z
  have hback : negativeBesselAffinePullback s hs A hdet w = z :=
    negativeBesselAffinePullback_symm_apply s hs A.symm (affine_frame_det_symm_eq_one A hdet)
      (by simpa only [ContinuousLinearEquiv.symm_symm] using hdet) z
  have h := vectorNegativeBesselAntiWick_transported_apply ψ hψ s hs A hdet
    (measurable_expandingAntiWickMask n)
    (fun p => abs_le.mpr ⟨by linarith [(expandingAntiWickMask_mem_Icc n p).1],
      (expandingAntiWickMask_mem_Icc n p).2⟩) w
  dsimp only at h
  rw [hback] at h
  exact h.symm

/-- Exhaustion is uniform jointly over a compact family of moving frames
    and a compact family of negative Bessel coordinates. -/
theorem eventually_uniform_movingVectorNegativeBesselAntiWick
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1) (s : ℝ) (hs : 0 ≤ s)
    {X : Type*} [TopologicalSpace X] [CompactSpace X] {A : X → V ≃L[ℝ] V}
    (hdet : ∀ x, LinearMap.det (A x).toLinearEquiv.toLinearMap = 1)
    (hA : Continuous fun x => (A x).toContinuousLinearMap)
    (hI : Continuous fun x => (A x).symm.toContinuousLinearMap)
    {K : Set Packet} (hK : IsCompact K) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ x : X, ∀ z ∈ K,
      ‖z - movingVectorNegativeBesselAntiWick ψ hψ s hs (A x) (hdet x) n z‖ < ε := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hA.continuousOn
  obtain ⟨N, hN⟩ := isCompact_univ.exists_bound_of_continuousOn hI.continuousOn
  let C : ℝ := (max 1 N ^ (2 : ℕ)) ^ (s / 2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let invdet (x : X) := affine_frame_det_symm_eq_one (A x) (hdet x)
  let U (x : X) : Packet →L[ℝ] Packet := negativeBesselAffinePullback s hs (A x) (hdet x)
  let P (x : X) : Packet →L[ℝ] Packet := negativeBesselAffinePullback s hs (A x).symm (invdet x)
  let Q := expandingVectorNegativeBesselAntiWick ψ hψ s hs
  have hU (x : X) : ‖U x‖ ≤ C :=
    norm_negativeBesselAffinePullback_le_of_inverse_norm_le s hs (A x) (hdet x) (hN x (mem_univ x))
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let f (q : X × K) := P q.1 q.2.val
  have hf : Continuous f := by
    apply continuous_negativeBesselAffinePullback s hs (fun q : X × K => invdet q.1) (hI.comp continuous_fst)
      (M := M) ?_ (continuous_subtype_val.comp continuous_snd)
    intro q
    simpa only [ContinuousLinearEquiv.symm_symm] using hM q.1 (mem_univ q.1)
  obtain ⟨B, hB⟩ := exists_norm_expandingVectorNegativeBesselAntiWick_le ψ hψ s hs
  intro ε hε
  let δ := ε / (C + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hsmall := eventually_uniformly_small_projection_error (isCompact_range hf) Q hB
    (tendsto_expandingVectorNegativeBesselAntiWick ψ hψ s hs) δ hδ
  filter_upwards [hsmall] with n hn x z hz
  let u := P x z
  have hu : u ∈ range f := ⟨(x, ⟨z, hz⟩), rfl⟩
  have hback : U x u = z :=
    negativeBesselAffinePullback_symm_apply s hs (A x).symm (invdet x)
      (by simpa only [ContinuousLinearEquiv.symm_symm] using hdet x) z
  change ‖z - U x (Q n u)‖ < ε
  calc
    _ = ‖U x (u - Q n u)‖ := by rw [map_sub, hback]
    _ ≤ C * ‖u - Q n u‖ := (U x).le_of_opNorm_le (hU x) _
    _ ≤ (C + 1) * ‖u - Q n u‖ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
    _ < (C + 1) * δ := mul_lt_mul_of_pos_left (hn u hu) (by positivity)
    _ = ε := by dsimp [δ]; field_simp [show C + 1 ≠ 0 by positivity]

/-- The two Leray factors of the moving channel in a negative Fourier coordinate. -/
noncomputable def movingProjectedNegativeBesselAntiWick (ψ : 𝓢(V, ℂ))
    (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1) (s : ℝ) (hs : 0 ≤ s)
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    (D : C³ ≃L[ℂ] C³) (m : ℕ) : Packet →L[ℝ] Packet :=
  let P := affineBesselLerayCoordinate D
  P.comp ((movingVectorNegativeBesselAntiWick ψ hψ s hs A hdet m).comp P)

/-- The two Leray factors contribute the square of the frame condition
    bound to the norm of the moving mask. -/
theorem norm_movingProjectedNegativeBesselAntiWick_le (ψ : 𝓢(V, ℂ))
    (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1) (s : ℝ) (hs : 0 ≤ s)
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    (D : C³ ≃L[ℂ] C³) (m : ℕ) :
    ‖movingProjectedNegativeBesselAntiWick ψ hψ s hs A hdet D m‖ ≤
      (‖D.symm.toContinuousLinearMap‖ * ‖D.toContinuousLinearMap‖) ^ 2 *
        ‖movingVectorNegativeBesselAntiWick ψ hψ s hs A hdet m‖ := by
  let P := affineBesselLerayCoordinate D
  let Q := movingVectorNegativeBesselAntiWick ψ hψ s hs A hdet m
  let K := ‖D.symm.toContinuousLinearMap‖ * ‖D.toContinuousLinearMap‖
  have hP : ‖P‖ ≤ K := norm_affineBesselLerayCoordinate_le D
  change ‖P.comp (Q.comp P)‖ ≤ K ^ 2 * ‖Q‖
  calc
    _ ≤ ‖P‖ * (‖Q‖ * ‖P‖) := (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ K * (‖Q‖ * K) := mul_le_mul hP (mul_le_mul_of_nonneg_left hP (norm_nonneg _))
      (by positivity) ((norm_nonneg P).trans hP)
    _ = _ := by ring

theorem continuous_movingProjectedNegativeBesselAntiWick_apply
    (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1) {s : ℝ} (hs : 0 ≤ s)
    {X : Type*} [TopologicalSpace X]
    {A : X → V ≃L[ℝ] V} (hdet : ∀ t, LinearMap.det (A t).toLinearEquiv.toLinearMap = 1)
    (hA : Continuous fun t => (A t).toContinuousLinearMap)
    (hAi : Continuous fun t => (A t).symm.toContinuousLinearMap)
    {L I : ℝ} (hL : ∀ t, ‖(A t).toContinuousLinearMap‖ ≤ L) (hI : ∀ t, ‖(A t).symm.toContinuousLinearMap‖ ≤ I)
    {D : X → C³ ≃L[ℂ] C³}
    (hD : Continuous fun t => (D t).toContinuousLinearMap)
    (hDi : Continuous fun t => (D t).symm.toContinuousLinearMap)
    (m : ℕ) {z : X → Packet} (hz : Continuous z) :
    Continuous fun t => movingProjectedNegativeBesselAntiWick ψ hψ s hs (A t) (hdet t) (D t) m (z t) := by
  have hP := continuous_affineBesselLerayCoordinate hD hDi
  have h₁ := @continuous_negativeBesselAffinePullback C³ _ _ _ X _ s hs
    (fun t => (A t).symm) (fun t => affine_frame_det_symm_eq_one (A t) (hdet t)) hAi L
    (fun t => by simpa only [ContinuousLinearEquiv.symm_symm] using hL t) _ (hP.clm_apply hz)
  have h₂ := (expandingVectorNegativeBesselAntiWick ψ hψ s hs m).continuous.comp h₁
  have h₃ := @continuous_negativeBesselAffinePullback C³ _ _ _ X _ s hs A hdet hA I hI _ h₂
  exact hP.clm_apply h₃

/-- Expanding projected masks approach the Leray projection on compact
    families of Fourier coordinates and frame parameters. -/
theorem eventually_uniform_movingProjectedNegativeBesselAntiWick_sub_leray
    (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1) {s : ℝ} (hs : 0 ≤ s)
    {X : Type*} [TopologicalSpace X] [CompactSpace X] {A : X → V ≃L[ℝ] V}
    (hdet : ∀ x, LinearMap.det (A x).toLinearEquiv.toLinearMap = 1)
    (hA : Continuous fun x => (A x).toContinuousLinearMap)
    (hAi : Continuous fun x => (A x).symm.toContinuousLinearMap)
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] {D : Y → C³ ≃L[ℂ] C³}
    (hD : Continuous fun y => (D y).toContinuousLinearMap)
    (hDi : Continuous fun y => (D y).symm.toContinuousLinearMap)
    {K : Set Packet} (hK : IsCompact K) :
    ∀ ε > (0 : ℝ), ∀ᶠ m in atTop, ∀ x : X, ∀ y : Y, ∀ z ∈ K,
      ‖movingProjectedNegativeBesselAntiWick ψ hψ s hs (A x) (hdet x) (D y) m z -
        affineBesselLerayCoordinate (D y) z‖ < ε := by
  let P (y : Y) := affineBesselLerayCoordinate (D y)
  have hP : Continuous P := continuous_affineBesselLerayCoordinate hD hDi
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let f (b : Y × K) := P b.1 b.2.val
  have hf : Continuous f := (hP.comp continuous_fst).clm_apply (continuous_subtype_val.comp continuous_snd)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hP.continuousOn
  let M := max 0 C + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos (le_max_left _ _) zero_lt_one
  intro ε hε
  let δ := ε / M
  have hδ : 0 < δ := div_pos hε hM
  have hsmall := eventually_uniform_movingVectorNegativeBesselAntiWick ψ hψ s hs
    hdet hA hAi (isCompact_range hf) δ hδ
  filter_upwards [hsmall] with m hm x y z hz
  let Q := movingVectorNegativeBesselAntiWick ψ hψ s hs (A x) (hdet x) m
  have hzP : P y z ∈ range f := ⟨(y, ⟨z, hz⟩), rfl⟩
  have hyp : ‖Q (P y z) - P y z‖ < δ := by rw [norm_sub_rev]; exact hm x _ hzP
  have hMy : ‖P y‖ ≤ M := (hC y (mem_univ y)).trans ((le_max_right _ _).trans (by dsimp [M]; linarith))
  change ‖P y (Q (P y z)) - P y z‖ < ε
  calc
    _ = ‖P y (Q (P y z) - P y z)‖ := by
      rw [map_sub, show P y (P y z) = P y z from affineBesselLerayCoordinate_idempotent (D y) z]
    _ ≤ M * ‖Q (P y z) - P y z‖ := (P y).le_of_opNorm_le hMy _
    _ < M * δ := mul_lt_mul_of_pos_left hyp hM
    _ = ε := by dsimp [δ]; field_simp [hM.ne']

/-- The internal projected quadratic stress on compact snapshot and
    metric families has vanishing error under the moving closure masks. -/
theorem eventually_uniform_movingAntiWick_internal_projection_error
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1) {s : ℝ} (hs : 1 ≤ s)
    {X : Type*} [TopologicalSpace X] [CompactSpace X] {A : X → V ≃L[ℝ] V}
    (hdet : ∀ x, LinearMap.det (A x).toLinearEquiv.toLinearMap = 1)
    (hA : Continuous fun x => (A x).toContinuousLinearMap)
    (hI : Continuous fun x => (A x).symm.toContinuousLinearMap)
    {K : Set Packet} (hK : IsCompact K) {M : ℝ≥0}
    (hM : ∀ u ∈ K, ∀ᵐ x ∂(volume : Measure V), ‖u x‖ ≤ (M : ℝ))
    {G : Set ((C³ →L[ℂ] C³) × (C³ →L[ℂ] C³))} (hG : IsCompact G)
    (hvalid : ∀ a ∈ G, Function.LeftInverse a.2 a.1 ∧ Function.RightInverse a.2 a.1) :
    ∃ S : K → Lp ComplexPressureStress 2 (volume : Measure V),
      (∀ u : K, (S u : V → ComplexPressureStress) =ᵐ[volume] fun x => velocityPressureStress (u.val x) (u.val x)) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ (x : X) (D : C³ ≃L[ℂ] C³),
        (D.toContinuousLinearMap, D.symm.toContinuousLinearMap) ∈ G → ∀ u : K,
        let z := affineBesselStressDivergence D s hs (S u)
        ‖z - movingVectorNegativeBesselAntiWick ψ hψ s (zero_le_one.trans hs) (A x) (hdet x) n z‖ < ε := by
  obtain ⟨S, hS, hrep⟩ := exists_lipschitz_quadraticStress hM
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨C, hC, hmem⟩ := exists_compact_affineBesselStressDivergence_of_compact_families hs
    (isCompact_range hS.continuous) hG hvalid
  refine ⟨S, hrep, fun ε hε => ?_⟩
  exact (eventually_uniform_movingVectorNegativeBesselAntiWick ψ hψ s (zero_le_one.trans hs)
    hdet hA hI hC ε hε).mono fun n hn x D hD u => hn x _ (hmem D hD (S u) ⟨u, rfl⟩)

end NavierStokes
