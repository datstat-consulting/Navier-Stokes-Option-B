import AffineDiffusionTimeResidual
import AffineDriftTimeResidual
import RootPressureFreeStressActiveWindow

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2

set_option maxHeartbeats 2150000 in
set_option maxRecDepth 2400 in
/-- The child-frame moving commutator has a uniform four-thirds bound
    on its active window. The drift uses the physical velocity norm,
    and the diffusion uses the order-one coordinate and inverse mask radius. -/
theorem exists_memLp_affineCoreMovingCommutator_of_activeWindow
    {σ : ℝ} (hσ : 1 ≤ σ) (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    (L I K : ℝ) (hI : 0 ≤ I) :
    ∃ C₁ ≥ (0 : ℝ), ∃ C₂ > (0 : ℝ), ∀ {μ : Measure ℝ} [IsFiniteMeasure μ]
      {J : Set ℝ} (_ : MeasurableSet J) (P : Packet →L[ℝ] Packet)
      {A : ℝ → V ≃L[ℝ] V} (hdet : ∀ t, LinearMap.det (A t).toLinearEquiv.toLinearMap = 1)
      (_ : Continuous fun t => (A t).toContinuousLinearMap)
      (_ : Continuous fun t => (A t).symm.toContinuousLinearMap)
      (_ : ∀ t, ‖(A t).toContinuousLinearMap‖ ≤ L) (_ : ∀ t, ‖(A t).symm.toContinuousLinearMap‖ ≤ I)
      {G : ℝ → C³ ≃L[ℂ] C³}
      (_ : Continuous fun t => (G t).toContinuousLinearMap)
      (_ : Continuous fun t => (G t).symm.toContinuousLinearMap)
      (_ : ∀ t, ‖(G t).symm.toContinuousLinearMap‖ * ‖(G t).toContinuousLinearMap‖ ≤ K)
      (m : ℕ) (ρ : ℝ → Fin 3 → 𝓢(V, ℝ)) (_ : Continuous ρ)
      {M B ν E F : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B) (_ : 0 ≤ ν) (_ : 0 ≤ E) (_ : 0 ≤ F)
      (hρ : ∀ t i x, |ρ t i x| ≤ M) (hdiv : ∀ t x, |schwartzDriftDivergence (ρ t) x| ≤ B)
      (u z : ℝ → Packet) (_ : AEStronglyMeasurable u (μ.restrict J)) (_ : AEStronglyMeasurable z (μ.restrict J))
      (_ : ∀ᵐ t ∂μ.restrict J, ‖u t‖ ≤ E) (_ : ∀ᵐ t ∂μ.restrict J, ‖z t‖ ≤ F),
      let R := J.indicator fun t => P
        (transportedAffineBesselDriftCommutator σ hσ (A t) (hdet t) (G t) m ψ hψ
          (ρ t) hM hB (hρ t) (hdiv t) (u t) -
          ν • transportedAffineProjectedBesselDiffusion σ hσ (A t) (hdet t) (G t) m ψ hψ (z t))
      MemLp R (4 / 3) μ ∧ (eLpNorm R (4 / 3) μ).toReal ≤
        ‖P‖ * (C₁ * ((3 * (2 * Real.pi)) * M + B) * E +
          ν * (C₂ / antiWickMaskRadius m * I * K ^ 2) * F) * (μ J).toReal ^ (3 / 4 : ℝ) := by
  obtain ⟨C₁, hC₁, hDrift⟩ := exists_uniform_norm_transportedAffineBesselDriftCommutator_le hσ ψ hψ L I K
  obtain ⟨C₂, hC₂, hDiff⟩ := exists_uniform_norm_transportedAffineProjectedBesselDiffusion_le (N := K) hI
  refine ⟨C₁, hC₁, C₂, hC₂, ?_⟩
  intro μ _ J hJ P A hdet hA hAi hL hInv G hG hGi hK m ρ hρc M B ν E F hM hB hν hE hF hρ hdiv u z hu hz hU hZ R
  let S (t : ℝ) := transportedAffineBesselDriftCommutator σ hσ (A t) (hdet t) (G t) m ψ hψ
    (ρ t) hM hB (hρ t) (hdiv t)
  let D (t : ℝ) := transportedAffineProjectedBesselDiffusion σ hσ (A t) (hdet t) (G t) m ψ hψ
  let T (t : ℝ) := P (S t (u t) - ν • D t (z t))
  let C := ‖P‖ * (C₁ * ((3 * (2 * Real.pi)) * M + B) * E + ν * (C₂ / antiWickMaskRadius m * I * K ^ 2) * F)
  have hRad : 0 < antiWickMaskRadius m := by unfold antiWickMaskRadius; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hS : AEStronglyMeasurable (fun t => S t (u t)) (μ.restrict J) :=
    aestronglyMeasurable_transportedAffineBesselDriftCommutator_of_pointwise_bounds hσ
      hdet hA hAi hG hGi hL hInv m ψ hψ hρc (fun _ => hM) (fun _ => hB) hρ hdiv hu
  have hD : AEStronglyMeasurable (fun t => D t (z t)) (μ.restrict J) :=
    aestronglyMeasurable_transportedAffineProjectedBesselDiffusion hσ hdet hA hAi hG hGi ψ hψ m hz
  have hT : AEStronglyMeasurable T (μ.restrict J) :=
    P.continuous.comp_aestronglyMeasurable (hS.sub ((continuous_const_smul ν).comp_aestronglyMeasurable hD))
  have hR : AEStronglyMeasurable R μ := (aestronglyMeasurable_indicator_iff hJ).2 hT
  have hTb : ∀ᵐ t ∂μ.restrict J, ‖T t‖ ≤ C := by
    filter_upwards [hU, hZ] with t hUt hZt
    have ha : 0 ≤ C₁ * ((3 * (2 * Real.pi)) * M + B) := by positivity
    have hb : 0 ≤ C₂ / antiWickMaskRadius m * I * K ^ 2 := by positivity
    have hs := (S t).le_of_opNorm_le (hDrift (A t) (hdet t) (G t) m (ρ t) M B hM hB
      (hρ t) (hdiv t) (hL t) (hInv t) (hK t)) (u t)
    have hd := (D t).le_of_opNorm_le (hDiff σ hσ (A t) (hdet t) (G t) m ψ hψ (hInv t) (hK t)) (z t)
    have hDs := mul_le_mul_of_nonneg_left (hd.trans (mul_le_mul_of_nonneg_left hZt hb)) hν
    calc
      _ ≤ ‖P‖ * (‖S t (u t)‖ + ‖ν • D t (z t)‖) := (P.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg P))
      _ ≤ C := by
        rw [norm_smul, Real.norm_of_nonneg hν]
        simpa only [C, mul_assoc] using mul_le_mul_of_nonneg_left
          (add_le_add (hs.trans (mul_le_mul_of_nonneg_left hUt ha)) hDs) (norm_nonneg P)
  have hRb : ∀ᵐ t ∂μ, ‖R t‖ ≤ J.indicator (fun _ => C) t := by
    filter_upwards [(ae_restrict_iff' hJ).mp hTb] with t ht
    change ‖J.indicator T t‖ ≤ J.indicator (fun _ => C) t
    by_cases htJ : t ∈ J
    · simpa only [indicator_of_mem htJ] using ht htJ
    · rw [indicator_of_notMem htJ, indicator_of_notMem htJ, norm_zero]
  have hLp : MemLp R (4 / 3) μ := MemLp.of_bound hR C <| hRb.mono fun t ht => by
    by_cases htJ : t ∈ J
    · simpa only [indicator_of_mem htJ] using ht
    · exact (ht.trans_eq (indicator_of_notMem htJ _)).trans hC
  exact ⟨hLp, by simpa only [Lp.norm_toLp, C] using norm_toLp_fourThirds_le_of_supportedCap hJ hLp hC hRb⟩

end NavierStokes
