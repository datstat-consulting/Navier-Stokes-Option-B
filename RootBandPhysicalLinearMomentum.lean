import RootBandRealMetricDiffusion
import RootRealMaskTimeMomentum
import RootMatchedMaskMomentum
import AffineFrameAdjointDecay

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

noncomputable local instance : NormedSpace ℝ C³ := NormedSpace.complexToReal
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet

private theorem rootBandRealEvaluation_eq_spatialValue {K : Set V} (hK : IsCompact K)
    {u : Packet} (hu : u ∈ packetFourierBand K) :
    (fun x => rootBandRealEvaluation K hK x u) =
      fun x => complexPacketRealVelocity (bandSpatialValue K hK u (chart.symm x)) := by
  let f (x : V) := rootBandRealEvaluation K hK (chart x) u
  let g (x : V) := complexPacketRealVelocity (bandSpatialValue K hK u x)
  have hf : Continuous f := (contDiff_rootBandRealEvaluation K hK u).continuous.comp chart.continuous
  have hg : Continuous g := complexPacketRealVelocity.continuous.comp (contDiff_bandSpatialValue hK hu).continuous
  have hFRep : f =ᵐ[vol] fun x => complexPacketRealVelocity (u x) := by
    have h := ae_rootBandRealEvaluation hK hu
    change (fun x => complexPacketRealVelocity (u x)) =ᵐ[vol] f at h
    exact Filter.EventuallyEq.symm h
  have hGRep : g =ᵐ[vol] fun x => complexPacketRealVelocity (u x) :=
    (ae_bandReconstruction_fourier_eq hK u hu).mono fun _ hx => congrArg complexPacketRealVelocity hx
  have heq : f = g := (hf.ae_eq_iff_eq vol hg).mp (hFRep.trans hGRep.symm)
  funext x
  simpa only [f, g, chart.apply_symm_apply] using congrFun heq (chart.symm x)

set_option maxHeartbeats 1750000 in
private theorem affineDiffusion_of_real_chart_slice
    (F : Space ≃L[ℝ] Space) (w : Velocity) (t : ℝ) (f : V → C³) (hF : ContDiff ℝ ∞ f)
    (hSlice : (fun x => w (x, t)) = fun x => complexPacketRealVelocity (f (chart.symm x))) (x : Space) :
    affineDiffusion F w (x, t) = complexPacketRealVelocity
      (∑ i : Fin 3, fderiv ℝ (fderiv ℝ f) (chart.symm x)
        ((affineEuclideanFrame F).symm (EuclideanSpace.basisFun (Fin 3) ℝ i))
        ((affineEuclideanFrame F).symm (EuclideanSpace.basisFun (Fin 3) ℝ i))) := by
  let A := affineEuclideanFrame F
  let C := chart.symm.toContinuousLinearMap
  let R := complexPacketRealVelocity
  let v (i : Fin 3) := F.symm (basis i)
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hDir (i : Fin 3) : C (v i) = A.symm (e i) := by
    have h := show chart (e i) = basis i by rw [EuclideanSpace.basisFun_apply]; rfl
    change chart.symm (F.symm (basis i)) = chart.symm (F.symm (chart (e i)))
    rw [h]
  have hGrad (x : Space) :
      spatialFDeriv w (x, t) = R.comp ((fderiv ℝ f (C x)).comp C) := by
    unfold spatialFDeriv
    rw [hSlice]
    exact (R.hasFDerivAt.comp x
      (((hF.differentiable (by simp) (C x)).hasFDerivAt).comp x C.hasFDerivAt)).fderiv
  have hSecond (i : Fin 3) (x : Space) :
      spatialFDeriv (fun y => spatialFDeriv w y (v i)) (x, t) (v i) =
        R (fderiv ℝ (fderiv ℝ f) (C x) (C (v i)) (C (v i))) := by
    let E := R.comp (ContinuousLinearMap.apply ℝ C³ (C (v i)))
    have hSlice' : (fun y => spatialFDeriv w (y, t) (v i)) = fun y => E (fderiv ℝ f (C y)) := by
      funext y
      rw [hGrad]
      rfl
    have hdF : ContDiff ℝ ∞ (fderiv ℝ f) := hF.fderiv_right (by simp)
    have hd : HasFDerivAt (fun y => E (fderiv ℝ f (C y)))
        (E.comp ((fderiv ℝ (fderiv ℝ f) (C x)).comp C)) x :=
      E.hasFDerivAt.comp x
        (((hdF.differentiable (by simp) (C x)).hasFDerivAt).comp x C.hasFDerivAt)
    change fderiv ℝ (fun y => spatialFDeriv w (y, t) (v i)) x (v i) = _
    rw [hSlice', hd.fderiv]
    rfl
  unfold affineDiffusion
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (hSecond i x).trans (by rw [hDir]; rfl)

set_option maxHeartbeats 1600000 in
/-- The real projection of the metric diffusion packet represents the
    classical affine diffusion of the same reconstructed band slice. -/
theorem ae_rootBandRealVelocity_affineMetricDiffusion
    {K : Set V} (hK : IsCompact K) (F : Space ≃L[ℝ] Space)
    (u : ℝ → Packet) (t : ℝ) (hu : u t ∈ packetFourierBand K)
    (z : Packet) (hz : RepresentsFourierSobolev 2 (u t) z) :
    let w := rootBandRealVelocity K hK u
    let d := affinePhysicalMetricDiffusion (affineEuclideanFrame F) z
    ∀ᵐ x ∂vol, rootPacketRealProjection d x = complexAffineVelocity (affineDiffusion F w (chart x, t)) := by
  intro w d
  let f := bandSpatialValue K hK (u t)
  have hF : ContDiff ℝ ∞ f := contDiff_bandSpatialValue hK hu
  have hSlice : (fun y => w (y, t)) = fun y => complexPacketRealVelocity (f (chart.symm y)) := by
    simpa only [w, rootBandRealVelocity] using rootBandRealEvaluation_eq_spatialValue hK hu
  obtain ⟨hBand, hTrace⟩ := bandSpatialValue_affineMetricDiffusion_eq_trace hK (affineEuclideanFrame F) hu hz
  have hBand' : d ∈ packetFourierBand K := hBand
  filter_upwards [ae_rootPacketRealProjection_eq_rootBandRealEvaluation hK hBand'] with x hx
  have hVal : rootBandRealEvaluation K hK (chart x) d = complexPacketRealVelocity (bandSpatialValue K hK d x) := by
    simpa only [chart.symm_apply_apply] using congrFun (rootBandRealEvaluation_eq_spatialValue hK hBand') (chart x)
  have hDiff := affineDiffusion_of_real_chart_slice F w t f hF hSlice (chart x)
  rw [chart.symm_apply_apply] at hDiff
  rw [hx, hVal, hDiff]
  exact congrArg (fun y : C³ => complexAffineVelocity (complexPacketRealVelocity y)) (hTrace x)

/-- The one-form stretching packet acts by the real chart coefficient
    on the same reconstructed physical velocity. -/
theorem ae_rootBandRealVelocity_affineFrameStretch
    {K : Set V} (hK : IsCompact K) (F : Space ≃L[ℝ] Space) (F' : Space →L[ℝ] Space)
    (u : ℝ → Packet) (t : ℝ) (hu : u t ∈ packetFourierBand K) :
    let w := rootBandRealVelocity K hK u
    let stretch := affineFramePacketStretch F F' (u t)
    ∀ᵐ x ∂vol, rootPacketRealProjection stretch x = complexAffineVelocity
      (spatialTranspose F' (spatialTranspose F.symm.toContinuousLinearMap (w (chart x, t)))) := by
  intro w stretch
  let M := (spatialTranspose F').comp (spatialTranspose F.symm.toContinuousLinearMap)
  let B := complexAffineOperator M
  have hStretch : stretch = B.compLpL 2 vol (u t) := affineMatrixLpLift_apply B (u t)
  rw [hStretch]
  filter_upwards [coeFn_rootPacketRealProjection (B.compLpL 2 vol (u t)),
    B.coeFn_compLpL (p := 2) (μ := vol) (u t), ae_rootBandRealEvaluation hK hu] with x hR hB hU
  rw [hR, hB, complexPacketRealVelocity_complexAffineOperator, hU]
  rfl

set_option maxHeartbeats 1000000 in
/-- The actual stretching and viscous packets represent the positive
    linear terms on the right side of the one-form momentum equation. -/
theorem ae_rootBandRealVelocity_affineStretch_add_diffusion
    {K : Set V} (hK : IsCompact K) (F : Space ≃L[ℝ] Space) (F' : Space →L[ℝ] Space)
    (ν : ℝ) (u : ℝ → Packet) (t : ℝ) (hu : u t ∈ packetFourierBand K)
    (z : Packet) (hz : RepresentsFourierSobolev 2 (u t) z) :
    let w := rootBandRealVelocity K hK u
    let linear := affineFramePacketStretch F F' (u t) +
      ν • affinePhysicalMetricDiffusion (affineEuclideanFrame F) z
    ∀ᵐ x ∂vol, rootPacketRealProjection linear x = complexAffineVelocity
      (spatialTranspose F' (spatialTranspose F.symm.toContinuousLinearMap (w (chart x, t))) +
        ν • affineDiffusion F w (chart x, t)) := by
  intro w linear
  let s := affineFramePacketStretch F F' (u t)
  let d := affinePhysicalMetricDiffusion (affineEuclideanFrame F) z
  change ∀ᵐ x ∂vol, rootPacketRealProjection (s + ν • d) x = _
  rw [map_add, map_smul]
  filter_upwards [Lp.coeFn_add (rootPacketRealProjection s) (ν • rootPacketRealProjection d),
    Lp.coeFn_smul ν (rootPacketRealProjection d),
    ae_rootBandRealVelocity_affineFrameStretch hK F F' u t hu,
    ae_rootBandRealVelocity_affineMetricDiffusion hK F u t hu z hz] with x hAdd hSmul hStretch hDiff
  change (rootPacketRealProjection s + ν • rootPacketRealProjection d) x = _
  change rootPacketRealProjection s x = complexAffineVelocity
    (spatialTranspose F' (spatialTranspose F.symm.toContinuousLinearMap (w (chart x, t)))) at hStretch
  change rootPacketRealProjection d x = complexAffineVelocity (affineDiffusion F w (chart x, t)) at hDiff
  rw [hAdd, Pi.add_apply, hSmul, Pi.smul_apply, hStretch, hDiff]
  simp only [show complexAffineVelocity = (complexAffineVelocityCLM : Space → C³) from rfl, map_add, map_smul]
  rfl

private theorem complexAffineVelocity_sub_smul (v w : Space) (a : ℝ) :
    complexAffineVelocity (v - a • w) = complexAffineVelocity v - a • complexAffineVelocity w := by
  rw [show complexAffineVelocity = (complexAffineVelocityCLM : Space → C³) from rfl, map_sub, map_smul]

set_option maxHeartbeats 1500000 in
/-- The exact time derivative and affine diffusion combine in the physical
    residual of the same banded velocity on the active strip. -/
theorem ae_rootBandRealVelocity_time_sub_affineDiffusion
    {K : Set V} (hK : IsCompact K) {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b)
    (F : Space ≃L[ℝ] Space) (ν : ℝ) {u : ℝ → Packet} {u' z : Packet}
    (hBand : ∀ r ∈ Icc a b, u r ∈ packetFourierBand K)
    (hDeriv : HasDerivWithinAt u u' (Icc a b) t) (hz : RepresentsFourierSobolev 2 (u t) z) :
    let w := rootBandRealVelocity K hK u
    let d := affinePhysicalMetricDiffusion (affineEuclideanFrame F) z
    ∀ᵐ x ∂vol, rootPacketRealProjection (u' - ν • d) x = complexAffineVelocity
      (derivWithin (fun r => w (chart x, r)) (Icc a b) t - ν • affineDiffusion F w (chart x, t)) := by
  intro w d
  rw [map_sub, map_smul]
  filter_upwards [Lp.coeFn_sub (rootPacketRealProjection u') (ν • rootPacketRealProjection d),
    Lp.coeFn_smul ν (rootPacketRealProjection d),
    ae_rootPacketRealProjection_eq_rootBandRealVelocity_derivWithin hK hab ht hBand hDeriv,
    ae_rootBandRealVelocity_affineMetricDiffusion hK F u t (hBand t ht) z hz] with x hSub hSmul hDt hDiff
  change (rootPacketRealProjection u' - ν • rootPacketRealProjection d) x = _
  change rootPacketRealProjection u' x = complexAffineVelocity
    (derivWithin (fun r => w (chart x, r)) (Icc a b) t) at hDt
  change rootPacketRealProjection d x = complexAffineVelocity (affineDiffusion F w (chart x, t)) at hDiff
  rw [hSub, Pi.sub_apply, hSmul, Pi.smul_apply, hDt, hDiff, complexAffineVelocity_sub_smul]
  rfl

set_option maxHeartbeats 1400000 in
/-- A modewise linear equation identifies the physical force with the real
    projection of its source, using the same strip and band. -/
theorem ae_rootBandRealVelocity_linearSource_of_modes
    {K : Set V} (hK : IsCompact K) {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b)
    (F : Space ≃L[ℝ] Space) (ν : ℝ) {u : ℝ → Packet} {u' z source : Packet}
    (hBand : ∀ r ∈ Icc a b, u r ∈ packetFourierBand K)
    (hDeriv : HasDerivWithinAt u u' (Icc a b) t) (hz : RepresentsFourierSobolev 2 (u t) z)
    (hMode : ∀ᵐ ξ ∂vol, (𝓕 u' : Packet) ξ =
      (ν * affineMetricDiffusionSymbol (affineEuclideanFrame F) ξ) • (𝓕 (u t) : Packet) ξ +
        (𝓕 source : Packet) ξ) :
    let w := rootBandRealVelocity K hK u
    ∀ᵐ x ∂vol, rootPacketRealProjection source x = complexAffineVelocity
      (derivWithin (fun r => w (chart x, r)) (Icc a b) t - ν • affineDiffusion F w (chart x, t)) := by
  intro w
  let A := affineEuclideanFrame F
  let d := affinePhysicalMetricDiffusion A z
  let Fourier := (Lp.fourierTransformₗᵢ V C³).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  have hEq : u' = ν • d + source := by
    apply (Lp.fourierTransformₗᵢ V C³).injective
    change Fourier u' = Fourier (ν • d + source)
    rw [map_add, map_smul]
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (ν • Fourier d) (Fourier source), Lp.coeFn_smul ν (Fourier d),
      ae_fourier_physicalMetricDiffusion A (u t) z hz, hMode] with ξ hAdd hSmul hDiff hSrc
    change (Fourier d) ξ = affineMetricDiffusionSymbol A ξ • (Fourier (u t)) ξ at hDiff
    change (Fourier u') ξ = (ν * affineMetricDiffusionSymbol A ξ) • (Fourier (u t)) ξ +
      (Fourier source) ξ at hSrc
    rw [hAdd, Pi.add_apply, hSmul, Pi.smul_apply, hDiff, hSrc]
    apply congrArg (fun v : C³ => v + (Fourier source) ξ)
    apply PiLp.ext
    intro i
    change (ν * affineMetricDiffusionSymbol A ξ) • (Fourier (u t) ξ i) =
      ν • (affineMetricDiffusionSymbol A ξ • (Fourier (u t) ξ i))
    exact (smul_smul _ _ _).symm
  have hSource : u' - ν • d = source := by rw [hEq]; abel
  rw [← hSource]
  exact ae_rootBandRealVelocity_time_sub_affineDiffusion hK hab ht F ν hBand hDeriv hz

set_option maxHeartbeats 1200000 in
/-- On a fixed active strip the same finite mask and signed activation
    enter both the modewise balance and its real physical source. -/
theorem ae_finiteRootVelocity_real_linearSource_of_modes
    {ι : Type*} (I : Finset ι) (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    {K : Set V} (hK : IsCompact K) (hoff : ∀ j ∈ I, ∀ ξ ∉ K, p j ξ = 0)
    {a b t c : ℝ} (hab : a < b) (ht : t ∈ Icc a b) (hc : 0 < c)
    (mask : ℝ → ι → V × V → ℝ) (hm : ∀ r j, Measurable (mask r j))
    (hm₁ : ∀ r j x, |mask r j x| ≤ 1)
    (mask' : ι → V × V → ℝ) (hm' : ∀ j, Measurable (mask' j)) (hmc : ∀ j x, |mask' j x| ≤ c)
    (hTaylor : ∀ j ∈ I, ∀ ε > (0 : ℝ), ∀ᶠ r in 𝓝 t,
      ∀ x, |mask r j x - mask t j x - (r - t) * mask' j x| ≤ ε * |r - t|)
    (F : Space ≃L[ℝ] Space) (ν : ℝ) {u : ℝ → Packet} {u' : Packet}
    (hu : HasDerivAt u u' t) (z source : Packet) :
    let Q (r : ℝ) (v : Packet) := finiteRootVelocity I p hp hb ψ hψ (mask r) (hm r) (hm₁ r) v
    let W (r : ℝ) := Q r (u r)
    let D := Q t u' + finiteRootVelocityActivation I p hp hb ψ hψ mask' hm' hc hmc (u t)
    let w := rootBandRealVelocity K hK W
    RepresentsFourierSobolev 2 (W t) z →
    (∀ᵐ ξ ∂vol, (𝓕 D : Packet) ξ =
      (ν * affineMetricDiffusionSymbol (affineEuclideanFrame F) ξ) • (𝓕 (W t) : Packet) ξ +
        (𝓕 source : Packet) ξ) →
    ∀ᵐ x ∂vol, rootPacketRealProjection source x = complexAffineVelocity
      (derivWithin (fun r => w (chart x, r)) (Icc a b) t - ν • affineDiffusion F w (chart x, t)) := by
  intro Q W D w hz hMode
  have hBand (r : ℝ) : W r ∈ packetFourierBand K :=
    finiteRootVelocity_mem_packetFourierBand I p hp hb ψ hψ (mask r) (hm r) (hm₁ r) hoff (u r)
  have hD : HasDerivAt W D t :=
    hasDerivAt_finiteRootVelocity_of_activation I p hp hb ψ hψ hc mask hm hm₁ mask' hm' hmc hTaylor hu
  exact ae_rootBandRealVelocity_linearSource_of_modes hK hab ht F ν (fun r _ => hBand r)
    hD.hasDerivWithinAt hz hMode

end NavierStokes
