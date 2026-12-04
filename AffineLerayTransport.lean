import AffineDriftTimeResidual

/-!
# Leray and anti-Wick operators under affine covector transport

The spatial pullback transports Fourier arguments by the inverse
adjoint. The matching covector change transports the Leray symbol
by the same frame, so projection intertwines with the full pullback.
-/

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- The same spatial frame in the Euclidean coordinates used for Fourier transforms. -/
noncomputable def affineEuclideanFrame (e : Space ≃L[ℝ] Space) : V ≃L[ℝ] V :=
  chart.trans (e.trans chart.symm)

private theorem inner_eq_dotVelocity_chart (x y : V) : ⟪x, y⟫_ℝ = dotVelocity (chart x) (chart y) := by
  rw [PiLp.inner_apply, dotVelocity]
  apply Finset.sum_congr rfl
  intro i _
  change ⟪x i, y i⟫_ℝ = x i * y i
  exact mul_comm _ _

private theorem chart_adjoint_affineEuclideanFrame (e : Space ≃L[ℝ] Space) (ξ : V) :
    chart ((affineEuclideanFrame e).toContinuousLinearMap.adjoint ξ) =
      spatialTranspose e.toContinuousLinearMap (chart ξ) := by
  apply chart.symm.injective
  rw [chart.symm_apply_apply]
  apply ext_inner_left ℝ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right, inner_eq_dotVelocity_chart, inner_eq_dotVelocity_chart,
    chart.apply_symm_apply]
  change dotVelocity (e (chart x)) (chart ξ) =
    dotVelocity (chart x) (spatialTranspose e.toContinuousLinearMap (chart ξ))
  calc
    _ = dotVelocity (chart ξ) (e (chart x)) := by simp only [dotVelocity, mul_comm]
    _ = dotVelocity (spatialTranspose e.toContinuousLinearMap (chart ξ)) (chart x) :=
      (dotVelocity_spatialTranspose e.toContinuousLinearMap (chart ξ) (chart x)).symm
    _ = _ := by simp only [dotVelocity, mul_comm]

/-- The inverse-transpose covector frame acts on frequencies by the
    inverse adjoint of the spatial frame. -/
theorem affineFrameInverseTranspose_frequency (e : Space ≃L[ℝ] Space) (ξ : V) :
    affineFrameInverseTranspose e (affineFrequencyCovector ξ) =
      affineFrequencyCovector ((affineEuclideanFrame e).symm.toContinuousLinearMap.adjoint ξ) := by
  change affineFrameInverseTranspose e (complexAffineVelocity (chart ξ)) =
    complexAffineVelocity (chart ((affineEuclideanFrame e.symm).toContinuousLinearMap.adjoint ξ))
  rw [affineFrameInverseTranspose_apply_real, chart_adjoint_affineEuclideanFrame]

/-- Pull back a physical velocity as a covector. The matrix `G` is
    the inverse transpose, so components are multiplied by its inverse. -/
noncomputable def affinePacketCovectorPullback (A : V ≃L[ℝ] V)
    (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) (G : C³ ≃L[ℂ] C³) (u : Packet) : Packet :=
  G.symm.toContinuousLinearMap.compLpL 2 vol
    (Lp.compMeasurePreserving A (affine_measurePreserving_of_det_one A hdet) u)

theorem coeFn_affinePacketCovectorPullback (A : V ≃L[ℝ] V)
    (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) (G : C³ ≃L[ℂ] C³) (u : Packet) :
    (affinePacketCovectorPullback A hdet G u : V → C³) =ᵐ[vol] fun x => G.symm (u (A x)) := by
  let hA := affine_measurePreserving_of_det_one A hdet
  let v := Lp.compMeasurePreserving A hA u
  filter_upwards [G.symm.toContinuousLinearMap.coeFn_compLpL (p := 2) (μ := vol) v,
    Lp.coeFn_compMeasurePreserving u hA] with x hx hv
  exact hx.trans (congrArg G.symm hv)

theorem affinePacketCovectorPullback_inverse_apply (A : V ≃L[ℝ] V)
    (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) (G : C³ ≃L[ℂ] C³) (u : Packet) :
    affinePacketCovectorPullback A.symm (affine_frame_det_symm_eq_one A hdet) G.symm
      (affinePacketCovectorPullback A hdet G u) = u := by
  let hdet' := affine_frame_det_symm_eq_one A hdet
  let v := affinePacketCovectorPullback A hdet G u
  have hv := (coeFn_affinePacketCovectorPullback A hdet G u).comp_tendsto
    (affine_measurePreserving_of_det_one A.symm hdet').quasiMeasurePreserving.tendsto_ae
  apply Lp.ext
  filter_upwards [coeFn_affinePacketCovectorPullback A.symm hdet' G.symm v, hv] with x hx hvx
  change v (A.symm x) = G.symm (u (A (A.symm x))) at hvx
  rw [hx, ContinuousLinearEquiv.symm_symm, hvx, A.apply_symm_apply, G.apply_symm_apply]

/-- Fourier coordinates transform by the inverse adjoint of the spatial frame. -/
theorem coeFn_fourier_affinePacketCovectorPullback (A : V ≃L[ℝ] V)
    (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) (G : C³ ≃L[ℂ] C³) (u : Packet) :
    (𝓕 (affinePacketCovectorPullback A hdet G u) : Packet) =ᵐ[vol]
      fun ξ => G.symm ((𝓕 u : Packet) (A.symm.toContinuousLinearMap.adjoint ξ)) := by
  let hA := affine_measurePreserving_of_det_one A hdet
  let hB := affine_inverse_adjoint_measurePreserving_of_det_one A hdet
  let v := Lp.compMeasurePreserving A.symm.toContinuousLinearMap.adjoint hB (𝓕 u)
  rw [affinePacketCovectorPullback, fourier_compLpL, fourierLp_affine_pullback A hA hB]
  filter_upwards [G.symm.toContinuousLinearMap.coeFn_compLpL (p := 2) (μ := vol) v,
    Lp.coeFn_compMeasurePreserving (𝓕 u) hB] with ξ hξ hv
  exact hξ.trans (congrArg G.symm hv)

/-- The physical Leray projection intertwines with the full covector pullback. -/
theorem affinePhysicalLeray_affinePacketCovectorPullback (A : V ≃L[ℝ] V)
    (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) (G : C³ ≃L[ℂ] C³)
    (hG : ∀ ξ, G (affineFrequencyCovector ξ) =
      affineFrequencyCovector (A.symm.toContinuousLinearMap.adjoint ξ))
    (u : Packet) :
    affinePhysicalLeray G (affinePacketCovectorPullback A hdet G u) =
      affinePacketCovectorPullback A hdet G (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) u) := by
  let E := ContinuousLinearEquiv.refl ℂ C³
  let B := A.symm.toContinuousLinearMap.adjoint
  let hB := affine_inverse_adjoint_measurePreserving_of_det_one A hdet
  let v := affinePacketCovectorPullback A hdet G u
  have hP := (coeFn_affineBesselLerayCoordinate E (𝓕 u)).comp_tendsto
    hB.quasiMeasurePreserving.tendsto_ae
  apply (Lp.fourierTransformₗᵢ V C³).injective
  change 𝓕 (affinePhysicalLeray G v) = 𝓕 (affinePacketCovectorPullback A hdet G (affinePhysicalLeray E u))
  rw [fourier_affinePhysicalLeray]
  apply Lp.ext
  filter_upwards [coeFn_affineBesselLerayCoordinate G (𝓕 v),
    coeFn_fourier_affinePacketCovectorPullback A hdet G u,
    coeFn_fourier_affinePacketCovectorPullback A hdet G (affinePhysicalLeray E u), hP] with ξ hGξ hvξ hPE hEξ
  change affineBesselLerayCoordinate G (𝓕 v) ξ =
    (𝓕 (affinePacketCovectorPullback A hdet G (affinePhysicalLeray E u)) : Packet) ξ
  change (𝓕 v : Packet) ξ = G.symm ((𝓕 u : Packet) (B ξ)) at hvξ
  change (affineBesselLerayCoordinate E (𝓕 u)) (B ξ) =
    affineBesselLeraySymbol E (B ξ) ((𝓕 u : Packet) (B ξ)) at hEξ
  rw [hGξ, hvξ, hPE, fourier_affinePhysicalLeray, hEξ]
  simp only [affineBesselLeraySymbol, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, hG, E, B, ContinuousLinearEquiv.refl_apply,
    ContinuousLinearEquiv.refl_symm]

private theorem abs_expandingMask_le (m : ℕ) (p : V × V) :
    |expandingAntiWickMask m p| ≤ 1 := by
  have h := expandingAntiWickMask_mem_Icc m p
  exact (abs_of_nonneg h.1).trans_le h.2

set_option maxHeartbeats 550000 in
private theorem vectorExpandingShortTimeAntiWick_pullback (A : V ≃L[ℝ] V)
    (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) (m : ℕ)
    (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1) (u : Packet) :
    let hA := affine_measurePreserving_of_det_one A hdet
    vectorShortTimeAntiWick (affineAntiWickWindow A ψ)
      (affineAntiWickWindow_normalized A hdet ψ hψ) (affineExpandingAntiWickMask A m)
      (measurable_affineExpandingAntiWickMask A m) (abs_affineExpandingAntiWickMask_le A m)
      (Lp.compMeasurePreserving A hA u) =
    Lp.compMeasurePreserving A hA
      (vectorShortTimeAntiWick ψ hψ (expandingAntiWickMask m)
        (measurable_expandingAntiWickMask m) (abs_expandingMask_le m) u) := by
  intro hA
  have h := vectorNegativeBesselAntiWick_transported_apply ψ hψ 0 le_rfl A hdet
    (measurable_expandingAntiWickMask m) (abs_expandingMask_le m) (negativeBesselSnapshot 0 le_rfl u)
  dsimp only at h
  simp only [negativeBesselAffinePullback_snapshot, vectorNegativeBesselAntiWick_apply_snapshot] at h
  exact (negativeBesselSnapshot_injective (F := C³) 0 le_rfl) h

private theorem vectorExpandingShortTimeAntiWick_covectorPullback (A : V ≃L[ℝ] V)
    (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) (G : C³ ≃L[ℂ] C³)
    (m : ℕ) (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1) (u : Packet) :
    vectorShortTimeAntiWick (affineAntiWickWindow A ψ)
      (affineAntiWickWindow_normalized A hdet ψ hψ) (affineExpandingAntiWickMask A m)
      (measurable_affineExpandingAntiWickMask A m) (abs_affineExpandingAntiWickMask_le A m)
      (affinePacketCovectorPullback A hdet G u) =
    affinePacketCovectorPullback A hdet G
      (vectorShortTimeAntiWick ψ hψ (expandingAntiWickMask m)
        (measurable_expandingAntiWickMask m) (abs_expandingMask_le m) u) := by
  rw [affinePacketCovectorPullback, vectorShortTimeAntiWick_compLpL,
    vectorExpandingShortTimeAntiWick_pullback A hdet m ψ hψ]
  rfl

/-- The projected anti-Wick channel in the reference Euclidean frame. -/
noncomputable def referenceProjectedShortTimeAntiWick (m : ℕ) (ψ : 𝓢(V, ℂ))
    (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1) : Packet →L[ℝ] Packet :=
  affineProjectedShortTimeAntiWick (ContinuousLinearEquiv.refl ℂ C³) ψ hψ (expandingAntiWickMask m)
    (measurable_expandingAntiWickMask m) (abs_expandingMask_le m)

/-- The moving projected channel is conjugate to the reference channel
    under the matching spatial and covector changes of coordinates. -/
theorem transportedAffineProjectedShortTimeAntiWick_covectorPullback
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) (G : C³ ≃L[ℂ] C³)
    (hG : ∀ ξ, G (affineFrequencyCovector ξ) =
      affineFrequencyCovector (A.symm.toContinuousLinearMap.adjoint ξ))
    (m : ℕ) (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1) (u : Packet) :
    transportedAffineProjectedShortTimeAntiWick A hdet G m ψ hψ (affinePacketCovectorPullback A hdet G u) =
      affinePacketCovectorPullback A hdet G (referenceProjectedShortTimeAntiWick m ψ hψ u) := by
  simp only [transportedAffineProjectedShortTimeAntiWick, referenceProjectedShortTimeAntiWick,
    affineProjectedShortTimeAntiWick, ContinuousLinearMap.comp_apply]
  rw [affinePhysicalLeray_affinePacketCovectorPullback A hdet G hG,
    vectorExpandingShortTimeAntiWick_covectorPullback A hdet G m ψ hψ,
    affinePhysicalLeray_affinePacketCovectorPullback A hdet G hG]

/-- Covector pullback on the Fourier coordinate of a negative Sobolev field. -/
noncomputable def negativeBesselCovectorPullback (s : ℝ) (hs : 0 ≤ s)
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    (G : C³ ≃L[ℂ] C³) : Packet →L[ℝ] Packet := by
  letI : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
  exact ((G.symm.toContinuousLinearMap.compLpL 2 vol).restrictScalars ℝ).comp
    (negativeBesselAffinePullback s hs A hdet)

theorem negativeBesselCovectorPullback_snapshot (s : ℝ) (hs : 0 ≤ s)
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    (G : C³ ≃L[ℂ] C³) (u : Packet) :
    negativeBesselCovectorPullback s hs A hdet G (negativeBesselSnapshot s hs u) =
      negativeBesselSnapshot s hs (affinePacketCovectorPullback A hdet G u) := by
  let v := Lp.compMeasurePreserving A (affine_measurePreserving_of_det_one A hdet) u
  change G.symm.toContinuousLinearMap.compLpL 2 vol
      (negativeBesselAffinePullback s hs A hdet (negativeBesselSnapshot s hs u)) =
    negativeBesselSnapshot s hs (G.symm.toContinuousLinearMap.compLpL 2 vol v)
  rw [negativeBesselAffinePullback_snapshot]
  exact (@RepresentsFourierSobolev.affineCoefficient C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³)
    _ _ _ (represents_negativeBesselSnapshot s hs v) G.symm.toContinuousLinearMap).unique
    (represents_negativeBesselSnapshot s hs (G.symm.toContinuousLinearMap.compLpL 2 vol v))

theorem negativeBesselCovectorPullback_inverse_apply (s : ℝ) (hs : 0 ≤ s)
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    (G : C³ ≃L[ℂ] C³) (z : Packet) :
    negativeBesselCovectorPullback s hs A.symm (affine_frame_det_symm_eq_one A hdet) G.symm
      (negativeBesselCovectorPullback s hs A hdet G z) = z := by
  let U := negativeBesselCovectorPullback s hs A hdet G
  let Ui := negativeBesselCovectorPullback s hs A.symm (affine_frame_det_symm_eq_one A hdet) G.symm
  refine (denseRange_negativeBesselSnapshot (F := C³) s hs).induction_on z
    (isClosed_eq (Ui.continuous.comp U.continuous) continuous_id) fun u => ?_
  change Ui (U (negativeBesselSnapshot s hs u)) = _
  rw [show U (negativeBesselSnapshot s hs u) = _ from negativeBesselCovectorPullback_snapshot s hs A hdet G u]
  unfold Ui
  rw [negativeBesselCovectorPullback_snapshot, affinePacketCovectorPullback_inverse_apply]

set_option maxHeartbeats 650000 in
set_option maxRecDepth 2400 in
/-- The full covariance extends to negative Sobolev coordinates, including
    those of the momentum residuals. -/
theorem transportedAffineProjectedNegativeBesselAntiWick_covectorPullback (s : ℝ) (hs : 0 ≤ s)
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    (G : C³ ≃L[ℂ] C³) (hG : ∀ ξ, G (affineFrequencyCovector ξ) =
      affineFrequencyCovector (A.symm.toContinuousLinearMap.adjoint ξ))
    (m : ℕ) (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1) :
    let Q := affineProjectedNegativeBesselAntiWick G (affineAntiWickWindow A ψ)
      (affineAntiWickWindow_normalized A hdet ψ hψ) s hs (affineExpandingAntiWickMask A m)
      (measurable_affineExpandingAntiWickMask A m) (abs_affineExpandingAntiWickMask_le A m)
    let Q₀ := affineProjectedNegativeBesselAntiWick (ContinuousLinearEquiv.refl ℂ C³) ψ hψ s hs
      (expandingAntiWickMask m) (measurable_expandingAntiWickMask m) (abs_expandingMask_le m)
    ∀ z : Packet, Q (negativeBesselCovectorPullback s hs A hdet G z) =
      negativeBesselCovectorPullback s hs A hdet G (Q₀ z) := by
  intro Q Q₀ z
  let U := negativeBesselCovectorPullback s hs A hdet G
  have hQ (u : Packet) : Q (negativeBesselSnapshot s hs u) =
      negativeBesselSnapshot s hs (transportedAffineProjectedShortTimeAntiWick A hdet G m ψ hψ u) :=
    affineProjectedNegativeBesselAntiWick_snapshot G _ _ s hs _ _ _ u
  have hQ₀ (u : Packet) : Q₀ (negativeBesselSnapshot s hs u) =
      negativeBesselSnapshot s hs (referenceProjectedShortTimeAntiWick m ψ hψ u) :=
    affineProjectedNegativeBesselAntiWick_snapshot (ContinuousLinearEquiv.refl ℂ C³) _ _ s hs _ _ _ u
  refine (denseRange_negativeBesselSnapshot (F := C³) s hs).induction_on z
    (isClosed_eq (Q.continuous.comp U.continuous) (U.continuous.comp Q₀.continuous)) fun u => ?_
  change Q (negativeBesselCovectorPullback s hs A hdet G (negativeBesselSnapshot s hs u)) =
    negativeBesselCovectorPullback s hs A hdet G (Q₀ (negativeBesselSnapshot s hs u))
  rw [negativeBesselCovectorPullback_snapshot, hQ, hQ₀, negativeBesselCovectorPullback_snapshot,
    transportedAffineProjectedShortTimeAntiWick_covectorPullback A hdet G hG m ψ hψ]

section Time

variable {A : ℝ → V ≃L[ℝ] V} {G : ℝ → C³ ≃L[ℂ] C³}
  (hdet : ∀ t, LinearMap.det (A t).toLinearEquiv.toLinearMap = 1)
  (hG : ∀ t ξ, G t (affineFrequencyCovector ξ) =
    affineFrequencyCovector ((A t).symm.toContinuousLinearMap.adjoint ξ))

include hG

/-- In the reference frame the Leray projection commutes with the
    derivative of a pulled-back trajectory. -/
theorem hasDerivWithinAt_affinePhysicalLeray_in_reference_frame {J : Set ℝ} {τ : ℝ}
    {u : ℝ → Packet} {u' : Packet} (hu : HasDerivWithinAt u u' J τ) :
    HasDerivWithinAt (fun t =>
      affinePacketCovectorPullback (A t).symm (affine_frame_det_symm_eq_one (A t) (hdet t)) (G t).symm
        (affinePhysicalLeray (G t) (affinePacketCovectorPullback (A t) (hdet t) (G t) (u t))))
      (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) u') J τ := by
  simp_rw [affinePhysicalLeray_affinePacketCovectorPullback _ _ _ (hG _),
    affinePacketCovectorPullback_inverse_apply]
  exact (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)).hasFDerivAt.comp_hasDerivWithinAt τ hu

/-- The material derivative of the projected channel equals projection
    of the material derivative, expressed in the reference frame. -/
theorem hasDerivWithinAt_transportedAffineProjectedShortTimeAntiWick_in_reference_frame
    (m : ℕ) (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    {J : Set ℝ} {τ : ℝ} {u : ℝ → Packet} {u' : Packet} (hu : HasDerivWithinAt u u' J τ) :
    HasDerivWithinAt (fun t =>
      affinePacketCovectorPullback (A t).symm (affine_frame_det_symm_eq_one (A t) (hdet t)) (G t).symm
        (transportedAffineProjectedShortTimeAntiWick (A t) (hdet t) (G t) m ψ hψ
          (affinePacketCovectorPullback (A t) (hdet t) (G t) (u t))))
      (referenceProjectedShortTimeAntiWick m ψ hψ u') J τ := by
  simp_rw [transportedAffineProjectedShortTimeAntiWick_covectorPullback _ _ _ (hG _),
    affinePacketCovectorPullback_inverse_apply]
  exact (referenceProjectedShortTimeAntiWick m ψ hψ).hasFDerivAt.comp_hasDerivWithinAt τ hu

end Time

end NavierStokes
