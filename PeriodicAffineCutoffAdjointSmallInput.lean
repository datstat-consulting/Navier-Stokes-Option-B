import PeriodicAffineSmallInputBundle
import PeriodicAffineLargeInputCutoff
import AffineCutoffAdjointGradient

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

noncomputable def physicalSmallInputSet (M : ℝ) : Set PeriodicSourceIndex :=
  {z | min (frequencyMagnitude z.1.1) (frequencyMagnitude z.2.1) ≤ M}

theorem measurableSet_physicalSmallInputSet (M : ℝ) : MeasurableSet (physicalSmallInputSet M) :=
  (Set.to_countable _).measurableSet

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7500000 in
/-- The exact small-input projection of a compact-band adjoint source
    has a squared norm bound proportional to the cutoff divided by the
    chart scale. -/
theorem exists_cutoffAdjoint_smallInput_bound
    {K : Set V} (hK : IsCompact K) {r E : ℝ} (hr : 0 ≤ r)
    (hball : K ⊆ Metric.closedBall (0 : V) r) (hE : 0 ≤ E)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ C ≥ (0 : ℝ), ∀ {scale M : ℝ}, 1 ≤ scale → 1 ≤ M →
      ∀ (e : Space ≃L[ℝ] Space), ‖e.toContinuousLinearMap‖ ≤ E →
      ‖e.symm.toContinuousLinearMap‖ ≤ E →
      LinearMap.det e.toLinearEquiv.toLinearMap = 1 → ∀ center corner : Space,
      tsupport (fun x : Space => χ (chart.symm x)) ⊆ affinePosition scale center e ⁻¹'
        {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)} →
      ∀ (u : Packet), u ∈ packetFourierBand K →
      ∀ (F : V → C³), Continuous F → F =ᵐ[volume] (u : V → C³) →
      ∀ (S : Set WaveVector),
      let θ (x : Space) := χ (chart.symm x) • complexPacketRealVelocity (F (chart.symm x))
      let H (q : Fin 3 × Fin 3) := affineHighDerivativeKernel scale e center θ S q.1 q.2
      ∀ hk : ∀ q, Summable (periodicSourceKernelWeight (H q)),
      let G : PhysicalPeriodicSource := ∑ q : Fin 3 × Fin 3, periodicSourceTest zero_lt_one (H q) (hk q)
      scale ^ 2 * ‖cutoffL2 (measurableSet_physicalSmallInputSet M) G‖ ^ 2 ≤
        (M / scale * C) * ‖u‖ ^ 2 := by
  classical
  obtain ⟨D, hD, hgrad⟩ := exists_cutoffRealAdjoint_gradient_bound hK hr hball χ hχ hc
  let χS (x : Space) := χ (chart.symm x)
  let J := tsupport χS
  let I : Finset (Fin 3 × Fin 3) := Finset.univ
  let Q := 720 * (2 * (volume J).toReal + 1) * (3 * ‖spatialTranspose‖ * E ^ 2) ^ 2 * (volume J).toReal * D ^ 2
  let C := (I.card : ℝ) ^ 2 * Q
  have hC : 0 ≤ C := by dsimp only [C, Q]; positivity
  refine ⟨C, hC, ?_⟩
  intro scale M hscale hM e he hei hdet center corner hcore u hu F hF hrep S θ H hk G
  have hχS : ContDiff ℝ ∞ χS := hχ.comp chart.symm.contDiff
  have hχSc : HasCompactSupport χS := hc.comp_homeomorph chart.symm.toHomeomorph
  have hJ : IsCompact J := hχSc
  have hJm : MeasurableSet J := (isClosed_tsupport χS).measurableSet
  have hFs := continuous_representative_of_compact_packetBand_smooth hK hu hF hrep
  have hθ : ContDiff ℝ 1 θ := by
    change ContDiff ℝ 1 (fun x : Space => χS x • complexPacketRealVelocity (F (chart.symm x)))
    exact (hχS.of_le (by simp)).smul
      ((complexPacketRealVelocity.contDiff.comp (hFs.comp chart.symm.contDiff)).of_le (by simp))
  have hθc : HasCompactSupport θ := hχSc.smul_right
  have hθJ : tsupport θ ⊆ J := by
    apply closure_minimal _ (isClosed_tsupport χS)
    intro x hx
    by_contra h
    have hz : χS x = 0 := image_eq_zero_of_notMem_tsupport h
    apply hx
    change χS x • complexPacketRealVelocity (F (chart.symm x)) = 0
    rw [hz, zero_smul]
  have hθcore : tsupport θ ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)} := hθJ.trans hcore
  have hθgrad : ∀ x, ‖fderiv ℝ θ x‖ ≤ D * ‖u‖ := hgrad u hu F hF hrep
  obtain ⟨hTail, hbound⟩ := exists_affineSelectedSmallInput_scaledGradient_bound hscale hM hE
    hD (norm_nonneg u) e he hei hdet center corner hθ hθc hθcore J hJ hJm hθJ hθgrad S I
  have hkernel (q : Fin 3 × Fin 3) : smallInputSourceKernel M (H q) = (physicalSmallInputSet M).indicator (H q) :=
    smallInput_affineHighDerivativeKernel_eq_cutoff M scale e center hθ hθc S q.1 q.2
  let hS := measurableSet_physicalSmallInputSet M
  have hSummable (q : Fin 3 × Fin 3) : Summable (periodicSourceKernelWeight ((physicalSmallInputSet M).indicator (H q))) :=
    hkernel q ▸ hTail q.1 q.2
  have hcut := cutoffL2_periodicSourceTest_one_finset_indicator I hS H hk hSummable
  have hTestEq {G₀ G₁ : PeriodicSourceIndex → ℂ} (hG : G₀ = G₁)
      (h₀ : Summable (periodicSourceKernelWeight G₀)) (h₁ : Summable (periodicSourceKernelWeight G₁)) :
      periodicSourceTest zero_lt_one G₁ h₁ = periodicSourceTest zero_lt_one G₀ h₀ := by
    subst G₁
    rfl
  have hEq :
      (∑ q ∈ I, periodicSourceTest zero_lt_one ((physicalSmallInputSet M).indicator (H q)) (hSummable q)) =
        ∑ q ∈ I, periodicSourceTest zero_lt_one (smallInputSourceKernel M (H q)) (hTail q.1 q.2) := by
    apply Finset.sum_congr rfl
    intro q _
    exact hTestEq (hkernel q) (hTail q.1 q.2) (hSummable q)
  change scale ^ 2 * ‖cutoffL2 hS (∑ q ∈ I, periodicSourceTest zero_lt_one (H q) (hk q))‖ ^ 2 ≤
    (M / scale * C) * ‖u‖ ^ 2
  rw [hcut, hEq]
  have heq : (I.card : ℝ) ^ 2 * (M / scale * Q) = M / scale * C := by dsimp only [C]; ring
  rw [← heq]
  exact hbound

#print axioms exists_cutoffAdjoint_smallInput_bound

end NavierStokes
