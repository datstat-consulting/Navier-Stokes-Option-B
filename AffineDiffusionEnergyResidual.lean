import AffineDiffusionTimeResidual
import AffineAncientEnergy
import L2ProductSlices
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# The diffusion residual from metric energy

Bounded frames convert the metric dissipation into square-integrable
spatial derivative rows. Slicing the product fields then gives the
order-one Fourier coordinate required in the diffusion residual estimate.
-/

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
local notation "vol" => (volume : Measure V)

private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

private theorem measurePreserving_timeFirstChart (μ : Measure ℝ) [SFinite μ] :
    MeasurePreserving (fun p : ℝ × V => (chart p.2, p.1)) (μ.prod vol)
      ((volume : Measure Space).prod μ) := by
  have hchart : MeasurePreserving (chart : V → Space) vol volume :=
    PiLp.volume_preserving_ofLp (Fin 3)
  exact (Measure.measurePreserving_swap (μ := μ) (ν := (volume : Measure Space))).comp
    ((MeasurePreserving.id μ).prod hchart)

/-- The rows identified by the distributional gradient limit are
    square-integrable as a time-indexed family of spatial `L²` fields. -/
theorem memLp_affineGradientRows_of_metric_dissipation {μ : Measure ℝ} [SFinite μ]
    {F : ℝ → Space ≃L[ℝ] Space} {g : Spacetime → SpatialGradientTensor} {M : ℝ}
    (hframe : ∀ᵐ t ∂μ, ‖(F t).toContinuousLinearMap‖ ≤ M) (hg : Measurable g)
    (hd : Integrable
      (fun z : Spacetime => ‖affineGradientTensorOperator (F z.2).symm.toContinuousLinearMap (g z)‖ ^ 2)
      ((volume : Measure Space).prod μ))
    {Q : ℝ → Fin 3 → Packet}
    (hQ : ∀ᵐ t ∂μ, ∀ i, ∀ᵐ x ∂vol, Q t i x = affineGradientRow i (g (chart x, t))) :
    MemLp Q 2 μ := by
  obtain ⟨α, hα, hcoercive⟩ := exists_affineGradientTensor_coercivity M
  let κ (z : ℝ × V) : Spacetime := (chart z.2, z.1)
  let P := measurePreserving_timeFirstChart μ
  let d (z : Spacetime) := ‖affineGradientTensorOperator (F z.2).symm.toContinuousLinearMap (g z)‖ ^ 2
  have hdp : Integrable (fun z => d (κ z) / α) (μ.prod vol) :=
    (P.integrable_comp_of_integrable hd).div_const α
  have hfp : ∀ᵐ z ∂μ.prod vol, ‖(F z.1).toContinuousLinearMap‖ ≤ M :=
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := vol)).ae hframe
  apply memLp_pi_iff.mpr
  intro i
  let r (z : ℝ × V) : C³ := affineGradientRow i (g (κ z))
  have hr : AEStronglyMeasurable r (μ.prod vol) :=
    ((affineGradientRowCLM i).continuous.measurable.comp (hg.comp P.measurable)).aestronglyMeasurable
  have hLp : MemLp r 2 (μ.prod vol) := by
    apply (memLp_two_iff_integrable_sq_norm hr).mpr
    refine hdp.mono' (hr.norm.pow 2) ?_
    filter_upwards [hfp] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    apply (le_div_iff₀ hα).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (norm_sq_affineGradientRow_le i _) hα.le).trans
      (hcoercive (F z.1) (g (κ z)) hz)
  let W := hLp.toLp r
  let S := productL2Slices W
  have hEq : (fun t => S t) =ᵐ[μ] fun t => Q t i := by
    filter_upwards [represents_productL2Slices W, Measure.ae_ae_of_ae_prod hLp.coeFn_toLp, hQ] with
      t ht hrₜ hq
    apply Lp.ext
    filter_upwards [ht, hrₜ, hq i] with x hx hx' hq'
    exact (hx.trans hx').trans hq'.symm
  exact (memLp_congr_ae hEq).mp (Lp.memLp S)

private theorem velocityScalarTower : IsScalarTower ℝ ℂ C³ :=
  IsScalarTower.restrictScalars ℝ ℂ C³

/-- The metric energy and weak derivative rows supply the diffusion
    input of order one. The projected diffusion residual therefore
    vanishes in the time norm of the weak momentum equation. -/
theorem exists_orderOne_input_and_vanishing_diffusion_of_metric_energy
    {μ : Measure ℝ} [IsFiniteMeasure μ] {σ : ℝ} (hσ : 1 ≤ σ)
    {A : ℝ → V ≃L[ℝ] V}
    (hdet : ∀ t, LinearMap.det (A t).toLinearEquiv.toLinearMap = 1)
    (hA : Continuous (fun t => (A t).toContinuousLinearMap))
    (hI : Continuous (fun t => (A t).symm.toContinuousLinearMap))
    {G : ℝ → C³ ≃L[ℂ] C³}
    (hG : Continuous (fun t => (G t).toContinuousLinearMap))
    (hGi : Continuous (fun t => (G t).symm.toContinuousLinearMap))
    {M N : ℝ} (hM : 0 ≤ M)
    (hAinv : ∀ᵐ t ∂μ, ‖(A t).symm.toContinuousLinearMap‖ ≤ M)
    (hGbound : ∀ᵐ t ∂μ, ‖(G t).symm.toContinuousLinearMap‖ * ‖(G t).toContinuousLinearMap‖ ≤ N)
    (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    {F : ℝ → Space ≃L[ℝ] Space} {g : Spacetime → SpatialGradientTensor} {M₀ : ℝ}
    (hframe : ∀ᵐ t ∂μ, ‖(F t).toContinuousLinearMap‖ ≤ M₀) (hg : Measurable g)
    (hd : Integrable
      (fun z : Spacetime => ‖affineGradientTensorOperator (F z.2).symm.toContinuousLinearMap (g z)‖ ^ 2)
      ((volume : Measure Space).prod μ))
    (U : Lp C³ 2 (μ.prod vol)) {Q : ℝ → Fin 3 → Packet}
    (hQ : ∀ᵐ t ∂μ, ∀ i,
      LineDeriv.lineDerivOp (EuclideanSpace.basisFun (Fin 3) ℝ i)
          (Lp.toTemperedDistribution (productL2Slices U t)) = Lp.toTemperedDistribution (Q t i) ∧
        ∀ᵐ x ∂vol, Q t i x = affineGradientRow i (g (chart x, t))) :
    ∃ z : ℝ → Packet, MemLp z 2 μ ∧
      (∀ᵐ t ∂μ, RepresentsFourierSobolev 1 (productL2Slices U t) (z t) ∧
        ‖z t‖ ^ 2 = ‖productL2Slices U t‖ ^ 2 +
          ((2 * Real.pi) ^ 2)⁻¹ * ∑ i : Fin 3, ‖Q t i‖ ^ 2) ∧
      (∀ m : ℕ, MemLp (fun t => transportedAffineProjectedBesselDiffusion σ hσ (A t) (hdet t)
        (G t) m ψ hψ (z t)) (4 / 3) μ) ∧
      Tendsto (fun m : ℕ => (eLpNorm
        (fun t => transportedAffineProjectedBesselDiffusion σ hσ (A t) (hdet t) (G t) m ψ hψ (z t))
        (4 / 3) μ).toReal) atTop (𝓝 0) := by
  let u := productL2Slices U
  let z (t : ℝ) := @orderOneBesselCoordinate C³ _ _ _ velocityScalarTower (u t) (Q t)
  have hq : MemLp Q 2 μ :=
    memLp_affineGradientRows_of_metric_dissipation hframe hg hd (hQ.mono fun _ ht i => (ht i).2)
  have hz : MemLp z 2 μ :=
    @memLp_orderOneBesselCoordinate C³ _ _ _ velocityScalarTower ℝ _ μ _ _ (Lp.memLp u) hq
  have hrep : ∀ᵐ t ∂μ, RepresentsFourierSobolev 1 (u t) (z t) ∧
      ‖z t‖ ^ 2 = ‖u t‖ ^ 2 + ((2 * Real.pi) ^ 2)⁻¹ * ∑ i : Fin 3, ‖Q t i‖ ^ 2 := by
    filter_upwards [hQ] with t ht
    exact ⟨@represents_orderOneBesselCoordinate C³ _ _ _ velocityScalarTower (u t) (Q t)
      (fun i => (ht i).1), @norm_sq_orderOneBesselCoordinate C³ _ _ _ velocityScalarTower (u t) (Q t)
      (fun i => (ht i).1)⟩
  exact ⟨z, hz, hrep, tendsto_eLpNorm_transportedAffineProjectedBesselDiffusion_of_memLp_two
    hσ hdet hA hI hG hGi ψ hψ hM hAinv hGbound hz⟩

end NavierStokes
