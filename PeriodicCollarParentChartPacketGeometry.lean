import PeriodicCollarParentRealFourierRead
import PeriodicCollarParentNormalizedFourierGeometry

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5600000 in
/-- The real chart lift of an exact sampled collar belongs to one fixed
    compact annulus and is fixed by the Euclidean Leray projection. -/
theorem exists_terminalCenteredRealSchwartzLift_annular_geometry
    {lo hi E : ℝ} (hlo : 0 < lo) (hhi : 0 < hi) (hE : 0 ≤ E) :
    ∃ δ > (0 : ℝ), ∃ K : Set V, IsCompact K ∧ (∀ ξ ∈ K, δ ≤ ‖ξ‖) ∧
      ∀ (scale : ℝˣ), 0 < (scale : ℝ) → ∀ (F : Space ≃L[ℝ] Space),
      ‖F.toContinuousLinearMap‖ ≤ E → ‖F.symm.toContinuousLinearMap‖ ≤ E →
      ∀ (H : Finset GridPhase),
      (∀ z ∈ H, lo * (scale : ℝ) ≤ periodicDyadicScale z.1 ∧ periodicDyadicScale z.1 ≤ hi * (scale : ℝ)) →
      ∀ (center : Space) (a : OwnershipInputPacketIndex → ℂ) (ψ : Fin 3 → 𝓢(V, ℂ)),
        (∀ (i : Fin 3) (ξ : V), (𝓕 (terminalChartSchwartzComponent scale F center (ψ i)) : 𝓢(V, ℂ)) ξ =
          periodicCollarParentNormalizedContinuumFourierProfile (scale : ℝ) F center H a i ξ) →
        let Q := terminalCenteredRealSchwartzLift scale F center ψ
        let U := (terminalChartSchwartzVelocity Q).toLp 2 (volume : Measure V)
        U ∈ packetFourierBand K ∧ affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) U = U := by
  obtain ⟨δ, hδ, hZero⟩ := exists_periodicCollarParentNormalizedContinuumFourierProfile_eq_zero_near_origin hlo hE
  let K := terminalNormalizedFrequencyBox hi E ∩ {ξ : V | δ ≤ ‖ξ‖}
  have hK : IsCompact K := (isCompact_terminalNormalizedFrequencyBox hi E).inter_right (isClosed_le continuous_const continuous_norm)
  have hSym (ξ : V) (hξ : ξ ∈ K) : -ξ ∈ K := by
    refine ⟨?_, by simpa only [Set.mem_setOf_eq, norm_neg] using hξ.2⟩
    have hUpper : ‖chart ξ‖ ≤ (hi * (‖spatialTranspose‖ * E)) * (6 / (2 * Real.pi)) := by
      simpa only [terminalNormalizedFrequencyBox, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] using hξ.1
    simpa only [terminalNormalizedFrequencyBox, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, map_neg, norm_neg]
      using hUpper
  refine ⟨δ, hδ, K, hK, fun _ h => h.2, ?_⟩
  intro scale hscale F hF hFs H hH center a ψ hProfile Q U
  let θ (i : Fin 3) := terminalChartSchwartzComponent scale F center (ψ i)
  let W := terminalComplexChartSchwartzVelocity θ
  let M := complexAffineOperator F.symm.toContinuousLinearMap
  let P := SchwartzMap.postcompCLM M W
  let p : Packet := P.toLp 2 volume
  let G (i : Fin 3) := periodicCollarParentNormalizedContinuumFourierProfile (scale : ℝ) F center H a i
  have hSpectrum (ξ : V) : (𝓕 P : 𝓢(V, C³)) ξ = M (WithLp.toLp 2 (fun i => G i ξ)) := by
    rw [show (𝓕 P : 𝓢(V, C³)) ξ = M (WithLp.toLp 2 (fun i : Fin 3 => (𝓕 (θ i) : 𝓢(V, ℂ)) ξ)) from
      fourier_terminalComplexChartSchwartzVelocity_postcomp F.symm.toContinuousLinearMap θ ξ]
    simp only [θ, hProfile, G]
  have hAe : (𝓕 p : Packet) =ᵐ[(volume : Measure V)] (𝓕 P : 𝓢(V, C³)) := by
    change (𝓕 (P.toLp 2 volume) : Packet) =ᵐ[(volume : Measure V)] (𝓕 P : 𝓢(V, C³))
    rw [SchwartzMap.toLp_fourier_eq]
    exact ((𝓕 P : 𝓢(V, C³)).memLp 2 (volume : Measure V)).coeFn_toLp
  have hBand : p ∈ packetFourierBand K := by
    change ∀ᵐ ξ ∂(volume : Measure V), ξ ∉ K → (𝓕 p : Packet) ξ = 0
    filter_upwards [hAe] with ξ hA hOut
    have hG (i : Fin 3) : G i ξ = 0 := by
      by_cases hξ : ξ ∈ terminalNormalizedFrequencyBox hi E
      · apply hZero hscale F hFs H (fun z hz => (hH z hz).1) center a i ξ
        exact le_of_lt (lt_of_not_ge (fun hh => hOut ⟨hξ, hh⟩))
      · exact image_eq_zero_of_notMem_tsupport (fun h => hξ
          (terminalNormalizedContinuumFourierProfile_support_subset hscale hhi F hF H
            (fun z hz => (hH z hz).2) center a i h))
    rw [hA, hSpectrum, show WithLp.toLp 2 (fun i => G i ξ) = (0 : C³) from PiLp.ext hG, map_zero]
  have hTrans : ∀ᵐ ξ ∂(volume : Measure V), (∑ i : Fin 3, (ξ i : ℂ) * (𝓕 p : Packet) ξ i) = 0 := by
    filter_upwards [hAe] with ξ hA
    rw [hA, hSpectrum]
    change (∑ i : Fin 3, (chart ξ i : ℂ) * complexAffineOperator F.symm.toContinuousLinearMap (WithLp.toLp 2 (fun k => G k ξ)) i) = 0
    rw [sum_mul_complexAffineOperator_eq_spatialTranspose]
    exact sum_mul_periodicCollarParentNormalizedContinuumFourierProfile_eq_zero (scale : ℝ) F center H a ξ hscale
  have hReal : rootPacketRealProjection p = U := by
    apply Lp.ext
    filter_upwards [coeFn_rootPacketRealProjection p, (P.memLp 2 (volume : Measure V)).coeFn_toLp,
      ((terminalChartSchwartzVelocity Q).memLp 2 (volume : Measure V)).coeFn_toLp] with y hRead hP hQ
    change p y = P y at hP
    change U y = terminalChartSchwartzVelocity Q y at hQ
    rw [hRead, hP, hQ, terminalChartSchwartzVelocity_apply]
    apply congrArg complexAffineVelocity
    rw [show P y = M (W y) from rfl, complexPacketRealVelocity_complexAffineOperator]
    have hLift : Q (chart y) = F.symm (fun i => (θ i y).re) := by
      simp only [Q, terminalCenteredRealSchwartzLift_apply, θ, terminalChartSchwartzComponent_apply,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [← F.symm.map_smul]
      rfl
    rw [hLift]
    apply congrArg F.symm
    funext i
    change (W y i).re = (θ i y).re
    rw [terminalComplexChartSchwartzVelocity_apply]
  rw [← hReal]
  exact ⟨rootPacketRealProjection_mem_packetFourierBand hK hSym hBand,
    affinePhysicalLeray_refl_eq_self_of_ae_fourier_transverse _ (ae_fourier_rootPacketRealProjection_transverse hK hBand hTrans)⟩

#print axioms exists_terminalCenteredRealSchwartzLift_annular_geometry

end NavierStokes
