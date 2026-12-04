import AffineDiffusionTimeResidual
import AffineProjectedAnnularEnergyTest

/-!
# Physical diffusion work in the localized metric energy test

The order-one diffusion residual represents the physical commutator
on a field with an order-two coordinate. The expanding-mask estimate
then controls the physical pairing with the localized projected velocity.
-/

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
local notation "vol" => (volume : Measure V)

private theorem velocityScalarTower : IsScalarTower ℝ ℂ C³ :=
  IsScalarTower.restrictScalars ℝ ℂ C³

/-- The physical commutator of affine diffusion with the projected
    anti-Wick operator, evaluated on an order-two Fourier coordinate. -/
noncomputable def transportedAffineProjectedPhysicalDiffusion (A : V ≃L[ℝ] V)
    (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    (G : C³ ≃L[ℂ] C³) (m : ℕ) (ψ : 𝓢(V, ℂ))
    (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1) : Packet →L[ℝ] Packet :=
  let D := affinePhysicalMetricDiffusion A
  D.comp (transportedAffineProjectedPositiveBesselAntiWick A hdet G m ψ hψ 2 (by norm_num)) -
    (transportedAffineProjectedShortTimeAntiWick A hdet G m ψ hψ).comp D

set_option maxHeartbeats 700000 in
set_option maxRecDepth 2500 in
theorem represents_transportedAffineProjectedPhysicalDiffusion {σ : ℝ} (hσ : 1 ≤ σ)
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    (G : C³ ≃L[ℂ] C³) (m : ℕ) (ψ : 𝓢(V, ℂ))
    (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    {u z₁ z₂ : Packet} (h₁ : RepresentsFourierSobolev 1 u z₁) (h₂ : RepresentsFourierSobolev 2 u z₂) :
    RepresentsFourierSobolev (-σ) (transportedAffineProjectedPhysicalDiffusion A hdet G m ψ hψ z₂)
      (transportedAffineProjectedBesselDiffusion σ hσ A hdet G m ψ hψ z₁) := by
  let hs := zero_le_one.trans hσ
  let Q₀ := transportedAffineProjectedShortTimeAntiWick A hdet G m ψ hψ
  let Q₁ := transportedAffineProjectedPositiveBesselAntiWick A hdet G m ψ hψ 1 zero_le_one
  let Q₂ := transportedAffineProjectedPositiveBesselAntiWick A hdet G m ψ hψ 2 (by norm_num)
  let Qneg := affineProjectedNegativeBesselAntiWick G (affineAntiWickWindow A ψ)
    (affineAntiWickWindow_normalized A hdet ψ hψ) σ hs (affineExpandingAntiWickMask A m)
    (measurable_affineExpandingAntiWickMask A m) (abs_affineExpandingAntiWickMask_le A m)
  let D := affinePhysicalMetricDiffusion A
  let T := affineBesselMetricDiffusion σ hσ A
  let J := @negativeBesselSnapshotCLM C³ _ _ _ velocityScalarTower σ hs
  have hD : T z₁ = J (D z₂) :=
    (represents_affineBesselMetricDiffusion_of_orderTwo hσ A h₁ h₂).unique
      (represents_negativeBesselSnapshot σ hs (D z₂))
  have h₁Q : RepresentsFourierSobolev 1 (Q₀ u) (Q₁ z₁) :=
    h₁.transportedAffineProjected zero_le_one A hdet G m ψ hψ
  have h₂Q : RepresentsFourierSobolev 2 (Q₀ u) (Q₂ z₂) :=
    h₂.transportedAffineProjected (by norm_num) A hdet G m ψ hψ
  have hDQ : T (Q₁ z₁) = J (D (Q₂ z₂)) :=
    (represents_affineBesselMetricDiffusion_of_orderTwo hσ A h₁Q h₂Q).unique
      (represents_negativeBesselSnapshot σ hs (D (Q₂ z₂)))
  have hQJ : Qneg (J (D z₂)) = J (Q₀ (D z₂)) :=
    affineProjectedNegativeBesselAntiWick_snapshot G _ _ σ hs _ _ _ (D z₂)
  unfold transportedAffineProjectedBesselDiffusion
  rw [affineProjectedBesselDiffusion_eq_commutator]
  simp only [transportedAffineProjectedPhysicalDiffusion, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply]
  change RepresentsFourierSobolev (-σ) (D (Q₂ z₂) - Q₀ (D z₂)) (T (Q₁ z₁) - Qneg (T z₁))
  rw [hDQ, hD, hQJ, ← map_sub]
  exact represents_negativeBesselSnapshot σ hs (D (Q₂ z₂) - Q₀ (D z₂))

set_option maxHeartbeats 850000 in
set_option maxRecDepth 2600 in
/-- The annular energy bound supplies both diffusion coordinates. Along
    expanding masks the projected diffusion commutator does vanishing
    physical work against the squared cutoff and inverse metric. -/
theorem tendsto_transportedAffineProjectedDiffusion_localizedEnergyWork_zero
    {B : Set V} (hB : IsCompact B) (χ : 𝓢(V, ℂ)) {R : ℕ → ℝ} (hR : ∀ n, 1 ≤ R n)
    (χE : 𝓢(V, ℂ)) {Rₑ : ℝ} (hRₑ : 1 ≤ Rₑ) {σ : ℝ} (hσ : 1 ≤ σ)
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {μ : Measure X} [IsFiniteMeasure μ]
    {A : ℕ → X → V ≃L[ℝ] V} {G : ℕ → X → C³ ≃L[ℂ] C³}
    (hdet : ∀ n t, LinearMap.det (A n t).toLinearEquiv.toLinearMap = 1)
    (hA : ∀ n, Continuous (fun t => (A n t).toContinuousLinearMap))
    (hAi : ∀ n, Continuous (fun t => (A n t).symm.toContinuousLinearMap))
    (hG : ∀ n, Continuous (fun t => (G n t).toContinuousLinearMap))
    (hGi : ∀ n, Continuous (fun t => (G n t).symm.toContinuousLinearMap))
    {L I K : ℝ} (hI₀ : 0 ≤ I) (hL : ∀ n t, ‖(A n t).toContinuousLinearMap‖ ≤ L)
    (hI : ∀ n t, ‖(A n t).symm.toContinuousLinearMap‖ ≤ I)
    (hK : ∀ n t, ‖(G n t).symm.toContinuousLinearMap‖ * ‖(G n t).toContinuousLinearMap‖ ≤ K)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    {w : ℕ → X → Packet} {M D : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hw : ∀ n, AEStronglyMeasurable (w n) μ) (hwBound : ∀ n, ∀ᵐ t ∂μ, ‖w n t‖ ≤ M)
    (hband : ∀ n, ∀ᵐ t ∂μ, ∀ᵐ ξ ∂vol, ξ ∉ B → (𝓕 (w n t)) ξ = 0)
    {gInv : ℕ → X → C³ →L[ℂ] C³}
    (hgInv : ∀ n, AEStronglyMeasurable (gInv n) μ) (hgInvBound : ∀ n, ∀ᵐ t ∂μ, ‖gInv n t‖ ≤ D) :
    let v (n : ℕ) (t : X) := schwartzCutoffL2
      (dilatedSpatialCutoff χ (R n) (zero_lt_one.trans_le (hR n)).ne') (w n t)
    let W (n : ℕ) (t : X) := transportedAffineProjectedShortTimeAntiWick
      (A n t) (hdet n t) (G n t) (m n) ψ hψ (v n t)
    ∃ z₁ z₂ : ℕ → X → Packet,
      (∀ n, ∀ᵐ t ∂μ, RepresentsFourierSobolev 1 (v n t) (z₁ n t) ∧
        RepresentsFourierSobolev 2 (v n t) (z₂ n t)) ∧
      let d (n : ℕ) (t : X) := transportedAffineProjectedBesselDiffusion σ hσ
        (A n t) (hdet n t) (G n t) (m n) ψ hψ (z₁ n t)
      (∀ n, MemLp (d n) (4 / 3) μ) ∧ Tendsto (fun n => (eLpNorm (d n) (4 / 3) μ).toReal) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ t, (⟪transportedAffineProjectedPhysicalDiffusion
        (A n t) (hdet n t) (G n t) (m n) ψ hψ (z₂ n t),
        affineLocalizedEnergyVelocity χE Rₑ (zero_lt_one.trans_le hRₑ).ne' (gInv n t) (W n t)⟫_ℂ).re ∂μ)
        atTop (𝓝 0) := by
  intro v W
  let p : ℝ≥0∞ := 4 / 3
  let b : X → ℝ := fun _ => M
  have hb : MemLp b p μ := memLp_const M
  have hwp (n : ℕ) : ∀ᵐ t ∂μ, ‖w n t‖ ≤ ‖b t‖ := (hwBound n).mono fun t ht => by
    simpa only [b, Real.norm_of_nonneg hM] using ht
  have hwLp (n : ℕ) : MemLp (w n) p μ := hb.of_le (hw n) (hwp n)
  obtain ⟨C, hC, z₁, hz₁, hrep₁⟩ := @exists_memLp_spatiallyLocalizedBand_fourierSobolevCoordinate
    C³ _ _ _ velocityScalarTower B hB χ 1 zero_le_one X _ μ p R hR w hwLp hband
  obtain ⟨_, _, z₂, _, hrep₂⟩ := @exists_memLp_spatiallyLocalizedBand_fourierSobolevCoordinate
    C³ _ _ _ velocityScalarTower B hB χ 2 (by norm_num) X _ μ p R hR w hwLp hband
  have hzBound : ∀ᶠ n in atTop, (eLpNorm (z₁ n) p μ).toReal ≤ C * (eLpNorm b p μ).toReal := by
    refine Eventually.of_forall fun n => ?_
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb.eLpNorm_lt_top.ne)
      ((hz₁ n).2.trans (mul_le_mul_right (eLpNorm_mono_ae (p := p) (hwp n)) _))
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at h
  obtain ⟨hd, hlim⟩ := tendsto_eLpNorm_transportedAffineProjectedBesselDiffusion_sequence
    hσ hdet hA hAi hG hGi hI₀ (fun n => Eventually.of_forall (hI n))
    (fun n => Eventually.of_forall (hK n)) hm ψ hψ (fun n => (hz₁ n).1) hzBound
  obtain ⟨test, htest, hwork⟩ := exists_localizedEnergyTest_of_projectedAnnularBand_residual_zero
    hB χ hR χE hRₑ (zero_le_one.trans hσ) hdet hA hAi hG hGi hL hI hK m ψ hψ
    hM hD hw hwBound hband hgInv hgInvBound hd hlim
  refine ⟨z₁, z₂, fun n => (hrep₁ n).and (hrep₂ n), hd, hlim, ?_⟩
  refine hwork.congr fun n => integral_congr_ae ?_
  filter_upwards [hrep₁ n, hrep₂ n, htest n] with t ht₁ ht₂ ht
  have hr := represents_transportedAffineProjectedPhysicalDiffusion hσ
    (A n t) (hdet n t) (G n t) (m n) ψ hψ ht₁ ht₂
  exact congrArg Complex.re
    (@inner_eq_of_opposite_fourierSobolevCoordinates C³ _ _ _ velocityScalarTower _ _ _ _ _ ht hr)

end NavierStokes
