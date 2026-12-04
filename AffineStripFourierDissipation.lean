import AffineFourierDissipation
import AffineStripCutoffGradient
import RootBandRealSpatialJets
import RootPacketRealProjection

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxHeartbeats 950000 in
/-- Smooth spatial slices and a measurable strip gradient identify the
    physical dissipation with the radial Fourier budget. -/
theorem memLp_and_integral_spatialGradientTensor_eq_radialFourierGradient_of_spatial_slices
    {W : Velocity} {a b : ℝ} {u : ℝ → AffinePacketVectorL2}
    (hW : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioc a b)),
      ContDiff ℝ ∞ (fun x : Space => W (x, t)))
    (hGrad : AEStronglyMeasurable (fun z : Spacetime => spatialGradientTensor (spatialFDeriv W z))
      (affineGradientStripMeasure a b))
    (hrep : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioc a b)), ∀ᵐ x ∂vol,
      u t x = complexAffineVelocity (W (chart x, t)))
    (hweight : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioc a b)),
      MemLp (radialFourierGradient (u t)) 2 vol)
    (henergy : Integrable (fun t => ∫ ξ, ‖radialFourierGradient (u t) ξ‖ ^ 2)
      ((volume : Measure ℝ).restrict (Ioc a b))) :
    let grad (z : Spacetime) := spatialGradientTensor (spatialFDeriv W z)
    MemLp grad 2 (affineGradientStripMeasure a b) ∧
      (∫ z, ‖grad z‖ ^ 2 ∂affineGradientStripMeasure a b) =
        ∫ t in Ioc a b, ∫ ξ, ‖radialFourierGradient (u t) ξ‖ ^ 2 := by
  intro grad
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  let e (z : Spacetime) := ‖grad z‖ ^ 2
  have hSlice : ∀ᵐ t ∂μ, Integrable (fun x : Space => e (x, t)) volume ∧
      (∫ x : Space, e (x, t)) = ∫ ξ, ‖radialFourierGradient (u t) ξ‖ ^ 2 := by
    filter_upwards [hW, hrep, hweight] with t ht hRt hWt
    let w (z : Spacetime) := W (z.1, t)
    have hw : ContDiff ℝ ∞ w := ht.comp contDiff_fst
    exact integrable_and_integral_spatialGradientTensor_eq_radialFourierGradient hw t hRt hWt
  have hEs : Integrable (fun t => ∫ x : Space, ‖e (x, t)‖) μ := henergy.congr (hSlice.mono fun t ht => by
    change (∫ ξ, ‖radialFourierGradient (u t) ξ‖ ^ 2) = ∫ x : Space, ‖e (x, t)‖
    rw [← ht.2]
    exact integral_congr_ae (Eventually.of_forall fun x => (Real.norm_of_nonneg (sq_nonneg _)).symm))
  have he : AEStronglyMeasurable e (affineGradientStripMeasure a b) :=
    (continuous_norm.pow 2).comp_aestronglyMeasurable hGrad
  have hSwap : MeasurePreserving Prod.swap (μ.prod (volume : Measure Space)) (affineGradientStripMeasure a b) :=
    Measure.measurePreserving_swap
  have hI : Integrable (e ∘ Prod.swap) (μ.prod (volume : Measure Space)) :=
    (integrable_prod_iff (he.comp_quasiMeasurePreserving hSwap.quasiMeasurePreserving)).mpr
      ⟨hSlice.mono fun _ ht => ht.1, hEs⟩
  have hIs : Integrable e (affineGradientStripMeasure a b) := hI.swap
  refine ⟨(memLp_two_iff_integrable_sq_norm hGrad).mpr hIs, ?_⟩
  change (∫ z, e z ∂(volume : Measure Space).prod μ) = _
  rw [integral_prod_symm _ hIs]
  exact integral_congr_ae (hSlice.mono fun _ ht => ht.2)

set_option maxHeartbeats 1050000 in
/-- A continuous piecewise band packet has the physical gradient
    required by the strip extraction whenever its Fourier budget is finite. -/
theorem memLp_and_integral_rootBandRealVelocity_gradient_eq_radialFourierGradient
    {K : Set V} (hK : IsCompact K) {a b : ℝ} (u : ℝ → AffinePacketVectorL2)
    (hu : ContinuousOn u (Icc a b)) (hBand : ∀ t ∈ Icc a b, u t ∈ packetFourierBand K)
    (hReal : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioc a b)), rootPacketRealProjection (u t) = u t)
    (hweight : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioc a b)),
      MemLp (radialFourierGradient (u t)) 2 vol)
    (henergy : Integrable (fun t => ∫ ξ, ‖radialFourierGradient (u t) ξ‖ ^ 2)
      ((volume : Measure ℝ).restrict (Ioc a b))) :
    let W := rootBandRealVelocity K hK u
    let grad (z : Spacetime) := spatialGradientTensor (spatialFDeriv W z)
    MemLp grad 2 (affineGradientStripMeasure a b) ∧
      (∫ z, ‖grad z‖ ^ 2 ∂affineGradientStripMeasure a b) =
        ∫ t in Ioc a b, ∫ ξ, ‖radialFourierGradient (u t) ξ‖ ^ 2 := by
  intro W grad
  have hJets := rootBandRealVelocity_spatialJets_on_strip hK u hu hBand
    (fun _ => ContinuousLinearEquiv.refl ℝ Space) (by exact continuousOn_const)
  have hC : ContinuousOn grad (univ ×ˢ Icc a b) :=
    spatialGradientTensor.continuous.comp_continuousOn hJets.2.1
  have hM : AEStronglyMeasurable grad (affineGradientStripMeasure a b) := by
    rw [affineGradientStripMeasure_eq_restrict]
    exact (hC.mono (Set.prod_mono Subset.rfl Ioc_subset_Icc_self)).aestronglyMeasurable
      (MeasurableSet.univ.prod measurableSet_Ioc)
  have hrep : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioc a b)), ∀ᵐ x ∂vol,
      u t x = complexAffineVelocity (W (chart x, t)) := by
    filter_upwards [hReal, ae_restrict_mem measurableSet_Ioc] with t ht hTime
    have hProj := coeFn_rootPacketRealProjection (u t)
    rw [ht] at hProj
    filter_upwards [hProj, ae_rootBandRealEvaluation hK (hBand t (Ioc_subset_Icc_self hTime))] with x hx hy
    exact hx.trans (congrArg complexAffineVelocity hy)
  exact memLp_and_integral_spatialGradientTensor_eq_radialFourierGradient_of_spatial_slices
    (Eventually.of_forall fun t => contDiff_rootBandRealEvaluation K hK (u t)) hM hrep hweight henergy

end NavierStokes
