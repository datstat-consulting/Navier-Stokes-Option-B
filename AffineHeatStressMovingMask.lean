import AffineHeatStressLocalized
import AffineMovingBesselAntiWick

/-!
# Heat stress in the moving closure channel

The moving mask acts on the order-minus-three source. The outer Fourier
band then recovers the desired negative Sobolev order. The mask bound is
uniform under the frame and metric bounds of the normalized channel.
-/

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol

private theorem affineBesselPullbackBound_three_le (F : V ≃L[ℝ] V) {R : ℝ}
    (hF : ‖F.symm.toContinuousLinearMap‖ ≤ R) :
    affineBesselPullbackBound 3 F ≤ (max 1 R ^ (2 : ℕ)) ^ (3 / 2 : ℝ) := by
  unfold affineBesselPullbackBound
  exact Real.rpow_le_rpow (sq_nonneg _)
    (pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) (max_le_max le_rfl hF) 2) (by norm_num)

private theorem affineLocalizedHeatStressBound_le_of_frame_bound
    (G : C³ ≃L[ℂ] C³) (gInv : C³ →L[ℂ] C³) {K J : ℝ} (hK : 0 ≤ K)
    (hG : ‖G.symm.toContinuousLinearMap‖ * ‖G.toContinuousLinearMap‖ ≤ K) (hJ : ‖gInv‖ ≤ J) :
    affineLocalizedHeatStressBound G gInv ≤
      K * (3 * ((2 * Real.pi) * (inverseBesselWeightTwoNorm + inverseBesselWeightSevenQuartersNorm))) * J := by
  let c := 3 * ((2 * Real.pi) * (inverseBesselWeightTwoNorm + inverseBesselWeightSevenQuartersNorm))
  have hc : 0 ≤ c := by dsimp only [c, inverseBesselWeightTwoNorm, inverseBesselWeightSevenQuartersNorm]; positivity
  calc
    _ = (‖G.symm.toContinuousLinearMap‖ * ‖G.toContinuousLinearMap‖) * c * ‖gInv‖ := by
      unfold affineLocalizedHeatStressBound affineBesselConvectionL1Bound
      dsimp only [c]
      ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hG hc) hJ (norm_nonneg _) (mul_nonneg hK hc)

set_option maxHeartbeats 850000 in
/-- Heat-stress convergence through the moving projected anti-Wick mask and
    a fixed outer Fourier band. The inner mask uses the full source coordinate. -/
theorem exists_movingMask_annularHeatStress_tendsto_zero
    {K : Set V} (hK : IsCompact K) (σ : ℝ) (p : 𝓢(V, ℂ)) (hp : ∀ ξ ∉ K, p ξ = 0)
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1)
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {μ : Measure X} [IsFiniteMeasure μ]
    {F : ℕ → X → V ≃L[ℝ] V}
    (hdet : ∀ n t, LinearMap.det (F n t).toLinearEquiv.toLinearMap = 1)
    (hF : ∀ n, Continuous (fun t => (F n t).toContinuousLinearMap))
    (hFi : ∀ n, Continuous (fun t => (F n t).symm.toContinuousLinearMap))
    {G : ℕ → X → C³ ≃L[ℂ] C³} (hG : ∀ n, Continuous (fun t => (G n t).toContinuousLinearMap))
    (hGi : ∀ n, Continuous (fun t => (G n t).symm.toContinuousLinearMap))
    {gInv : ℕ → X → C³ →L[ℂ] C³} (hgInv : ∀ n, Continuous (gInv n))
    {L I M J E D : ℝ} (hM : 0 ≤ M) (hJ : 0 ≤ J) (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hL : ∀ n t, ‖(F n t).toContinuousLinearMap‖ ≤ L)
    (hI : ∀ n t, ‖(F n t).symm.toContinuousLinearMap‖ ≤ I)
    (hGbound : ∀ n, ∀ᵐ t ∂μ, ‖(G n t).symm.toContinuousLinearMap‖ * ‖(G n t).toContinuousLinearMap‖ ≤ M)
    (hgBound : ∀ n, ∀ᵐ t ∂μ, ‖gInv n t‖ ≤ J)
    {u z : ℕ → X → Packet} (hu : ∀ n, AEStronglyMeasurable (u n) μ)
    (hU : ∀ n, ∀ᵐ t ∂μ, ‖u n t‖ ≤ E) (hz : ∀ n, MemLp (z n) 2 μ)
    (hzbound : ∀ n, (eLpNorm (z n) 2 μ).toReal ≤ D)
    (hrep : ∀ n, ∀ᵐ t ∂μ, RepresentsFourierSobolev 1 (u n t) (z n t))
    {h : ℕ → ℝ} (hh : ∀ n, 0 ≤ h n) (hlim : Tendsto h atTop (𝓝 0)) :
    ∃ P : Packet →L[ℝ] Packet,
      (∀ b : Packet, (P b : V → C³) =ᵐ[vol]
        fun ξ => ((annularSobolevWeight (3 - σ) ξ : ℂ) * p ξ) • b ξ) ∧
      ∃ C ≥ (0 : ℝ),
        let Q (n : ℕ) (t : X) := movingProjectedNegativeBesselAntiWick ψ hψ 3 (by norm_num)
          (F n t) (hdet n t) (G n t) n
        let e (n : ℕ) (t : X) := affineAnnularHeatStress (P.comp (Q n t))
          (G n t) (gInv n t) (h n) (u n t)
        (∀ n, MemLp (e n) (4 / 3) μ) ∧
        (∀ n, (eLpNorm (e n) (4 / 3) μ).toReal ≤ C * ((2 * Real.pi * h n) ^ (1 / 4 : ℝ) + h n)) ∧
        Tendsto (fun n => (eLpNorm (e n) (4 / 3) μ).toReal) atTop (𝓝 0) := by
  have h₃ : (0 : ℝ) ≤ 3 := by norm_num
  obtain ⟨Pbound, _, hP⟩ :=
    @exists_annularSobolevReweightOperator C³ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³) K hK (3 - σ)
  obtain ⟨P, _, hPrep⟩ := hP p hp
  obtain ⟨C₀, hCb⟩ := exists_norm_expandingVectorNegativeBesselAntiWick_le ψ hψ 3 h₃
  have hC₀ : (0 : ℝ) ≤ C₀ := C₀.coe_nonneg
  let Q (n : ℕ) (t : X) := movingProjectedNegativeBesselAntiWick ψ hψ 3 h₃ (F n t) (hdet n t) (G n t) n
  let A (n : ℕ) (t : X) := P.comp (Q n t)
  let aL := (max 1 L ^ (2 : ℕ)) ^ (3 / 2 : ℝ)
  let aI := (max 1 I ^ (2 : ℕ)) ^ (3 / 2 : ℝ)
  let C₁ := M ^ 2 * (aI * (C₀ * aL))
  let C₂ := M * (3 * ((2 * Real.pi) * (inverseBesselWeightTwoNorm + inverseBesselWeightSevenQuartersNorm))) * J
  have haL : 0 ≤ aL := Real.rpow_nonneg (sq_nonneg _) _
  have haI : 0 ≤ aI := Real.rpow_nonneg (sq_nonneg _) _
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by
    dsimp only [C₂, inverseBesselWeightTwoNorm, inverseBesselWeightSevenQuartersNorm]
    positivity
  have hQ (n : ℕ) : Continuous (fun a : X × Packet => Q n a.1 a.2) := by
    exact continuous_movingProjectedNegativeBesselAntiWick_apply ψ hψ h₃
      (fun a : X × Packet => hdet n a.1) ((hF n).comp continuous_fst) ((hFi n).comp continuous_fst)
      (fun a => hL n a.1) (fun a => hI n a.1) ((hG n).comp continuous_fst)
      ((hGi n).comp continuous_fst) n continuous_snd
  have hA (n : ℕ) : Continuous (fun a : X × Packet => A n a.1 a.2) := P.continuous.comp (hQ n)
  have hQb (n : ℕ) : ∀ᵐ t ∂μ, ‖Q n t‖ ≤ C₁ := by
    filter_upwards [hGbound n] with t ht
    have hf := affineBesselPullbackBound_three_le (F n t) (hI n t)
    have hfi := affineBesselPullbackBound_three_le (F n t).symm
      (by simpa only [ContinuousLinearEquiv.symm_symm] using hL n t)
    have hQb₀ : ‖movingVectorNegativeBesselAntiWick ψ hψ 3 h₃ (F n t) (hdet n t) n‖ ≤ aI * (C₀ * aL) := by
      refine (norm_movingVectorNegativeBesselAntiWick_le ψ hψ 3 h₃ (F n t) (hdet n t) n).trans ?_
      have hbL : 0 ≤ affineBesselPullbackBound 3 (F n t).symm := by unfold affineBesselPullbackBound; positivity
      exact mul_le_mul hf (mul_le_mul (hCb n) hfi hbL hC₀)
        (mul_nonneg (norm_nonneg _) hbL) haI
    exact (norm_movingProjectedNegativeBesselAntiWick_le ψ hψ 3 h₃ (F n t) (hdet n t) (G n t) n).trans
      (mul_le_mul (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ht 2)
        hQb₀ (norm_nonneg _) (sq_nonneg _))
  have hAb (n : ℕ) : ∀ᵐ t ∂μ, ‖A n t‖ ≤ ‖P‖ * C₁ := by
    filter_upwards [hQb n] with t ht
    exact (ContinuousLinearMap.opNorm_comp_le P (Q n t)).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _))
  have hBb (n : ℕ) : ∀ᵐ t ∂μ, affineLocalizedHeatStressBound (G n t) (gInv n t) ≤ C₂ := by
    filter_upwards [hGbound n, hgBound n] with t ht hi
    exact affineLocalizedHeatStressBound_le_of_frame_bound _ _ hM ht hi
  refine ⟨P, hPrep, ?_⟩
  exact exists_heatStress_tendsto_zero_through_bounded_operators (μ := μ) (A := A)
    hA hG hGi hgInv (mul_nonneg (norm_nonneg P) hC₁) hC₂ hE hD hAb hBb
    hu hU hz hzbound hrep hh hlim

/-- A physical metric-dissipation budget supplies the time bound used in
    the moving-channel estimate. -/
theorem exists_movingMask_annularHeatStress_tendsto_zero_of_metric_dissipation
    {K : Set V} (hK : IsCompact K) (σ : ℝ) (p : 𝓢(V, ℂ)) (hp : ∀ ξ ∉ K, p ξ = 0)
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1)
    {μ : Measure ℝ} [IsFiniteMeasure μ] {F : ℕ → ℝ → V ≃L[ℝ] V}
    (hdet : ∀ n t, LinearMap.det (F n t).toLinearEquiv.toLinearMap = 1)
    (hF : ∀ n, Continuous (fun t => (F n t).toContinuousLinearMap))
    (hFi : ∀ n, Continuous (fun t => (F n t).symm.toContinuousLinearMap))
    {G : ℕ → ℝ → C³ ≃L[ℂ] C³} (hG : ∀ n, Continuous (fun t => (G n t).toContinuousLinearMap))
    (hGi : ∀ n, Continuous (fun t => (G n t).symm.toContinuousLinearMap))
    {gInv : ℕ → ℝ → C³ →L[ℂ] C³} (hgInv : ∀ n, Continuous (gInv n))
    {L I M J E R D₀ : ℝ} (hM : 0 ≤ M) (hJ : 0 ≤ J) (hE : 0 ≤ E) (hD₀ : 0 ≤ D₀)
    (hL : ∀ n t, ‖(F n t).toContinuousLinearMap‖ ≤ L)
    (hI : ∀ n t, ‖(F n t).symm.toContinuousLinearMap‖ ≤ I)
    (hGbound : ∀ n, ∀ᵐ t ∂μ, ‖(G n t).symm.toContinuousLinearMap‖ * ‖(G n t).toContinuousLinearMap‖ ≤ M)
    (hgBound : ∀ n, ∀ᵐ t ∂μ, ‖gInv n t‖ ≤ J)
    {Fphys : ℕ → ℝ → Space ≃L[ℝ] Space} {g : ℕ → Spacetime → SpatialGradientTensor}
    (hFphys : ∀ n, ∀ᵐ t ∂μ, ‖(Fphys n t).toContinuousLinearMap‖ ≤ R)
    (hg : ∀ n, Measurable (g n))
    (hd : ∀ n, Integrable
      (fun a : Spacetime => ‖affineGradientTensorOperator (Fphys n a.2).symm.toContinuousLinearMap (g n a)‖ ^ 2)
      ((volume : Measure Space).prod μ))
    (hd₀ : ∀ n, (∫ a : Spacetime, ‖affineGradientTensorOperator (Fphys n a.2).symm.toContinuousLinearMap
      (g n a)‖ ^ 2 ∂((volume : Measure Space).prod μ)) ≤ D₀)
    (u : ℕ → Lp C³ 2 (μ.prod vol)) {q : ℕ → ℝ → Fin 3 → Packet}
    (hU : ∀ n, ∀ᵐ t ∂μ, ‖productL2Slices (u n) t‖ ≤ E)
    (hq : ∀ n, ∀ᵐ t ∂μ, ∀ i,
      LineDeriv.lineDerivOp (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (Lp.toTemperedDistribution (productL2Slices (u n) t)) = Lp.toTemperedDistribution (q n t i) ∧
      ∀ᵐ x ∂vol, q n t i x = affineGradientRow i (g n ((EuclideanSpace.equiv (Fin 3) ℝ) x, t)))
    {h : ℕ → ℝ} (hh : ∀ n, 0 ≤ h n) (hlim : Tendsto h atTop (𝓝 0)) :
    ∃ P : Packet →L[ℝ] Packet,
      (∀ b : Packet, (P b : V → C³) =ᵐ[vol]
        fun ξ => ((annularSobolevWeight (3 - σ) ξ : ℂ) * p ξ) • b ξ) ∧
      ∃ C ≥ (0 : ℝ),
        let Q (n : ℕ) (t : ℝ) := movingProjectedNegativeBesselAntiWick ψ hψ 3 (by norm_num)
          (F n t) (hdet n t) (G n t) n
        let e (n : ℕ) (t : ℝ) := affineAnnularHeatStress (P.comp (Q n t))
          (G n t) (gInv n t) (h n) (productL2Slices (u n) t)
        (∀ n, MemLp (e n) (4 / 3) μ) ∧
        (∀ n, (eLpNorm (e n) (4 / 3) μ).toReal ≤ C * ((2 * Real.pi * h n) ^ (1 / 4 : ℝ) + h n)) ∧
        Tendsto (fun n => (eLpNorm (e n) (4 / 3) μ).toReal) atTop (𝓝 0) := by
  obtain ⟨D, hD, hcoord⟩ := exists_orderOne_bound_of_metric_dissipation (μ := μ) R E D₀ hD₀
  choose z hz hzrep hzD using fun n => hcoord (hFphys n) (hg n) (hd n) (hd₀ n) (u n) (hU n) (hq n)
  exact exists_movingMask_annularHeatStress_tendsto_zero (μ := μ) hK σ p hp ψ hψ hdet hF hFi hG hGi hgInv
    hM hJ hE hD hL hI hGbound hgBound (fun n => Lp.aestronglyMeasurable (productL2Slices (u n)))
    hU hz hzD hzrep hh hlim

end NavierStokes
