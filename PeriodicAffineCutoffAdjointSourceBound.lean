import AffineCutoffAdjointGradient
import PeriodicAffineHighBundleGradientBound

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
/-- The real cutoff of any compact-band packet gives a high-input source
    bundle bounded by packet energy with one scale-independent constant. -/
theorem exists_cutoffRealAdjoint_highBundle_uniform_bound
    {K : Set V} (hK : IsCompact K) {r E : ℝ} (hr : 0 ≤ r)
    (hball : K ⊆ Metric.closedBall (0 : V) r) (hE : 0 ≤ E)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ C ≥ (0 : ℝ), ∀ {scale lower : ℝ}, 1 ≤ scale →
      ∀ (e : Space ≃L[ℝ] Space), ‖e.toContinuousLinearMap‖ ≤ E →
      ‖e.symm.toContinuousLinearMap‖ ≤ E →
      LinearMap.det e.toLinearEquiv.toLinearMap = 1 → ∀ center corner : Space,
      tsupport (fun x : Space => χ (chart.symm x)) ⊆ affinePosition scale center e ⁻¹'
        {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)} →
      ∀ (u : Packet), u ∈ packetFourierBand K →
      ∀ (F : V → C³), Continuous F → F =ᵐ[vol] (u : V → C³) →
      ∀ (S : Set WaveVector), (∀ n ∈ S, lower ≤ frequencyMagnitude n) →
      let θ (x : Space) := χ (chart.symm x) • complexPacketRealVelocity (F (chart.symm x))
      ∃ hk : ∀ j i, Summable (periodicSourceKernelWeight (affineHighDerivativeKernel scale e center θ S j i)),
        let G : PhysicalPeriodicSource := ∑ q : Fin 3 × Fin 3, periodicSourceTest zero_lt_one
          (affineHighDerivativeKernel scale e center θ S q.1 q.2) (hk q.1 q.2)
        scale ^ 2 * ‖G‖ ^ 2 ≤ C * ‖u‖ ^ 2 ∧
        ∀ m : PeriodicSourceIndex, frequencyMagnitude m.1.1 < lower → physicalPeriodicSourceBasis.repr G m = 0 := by
  classical
  obtain ⟨D, hD, hgrad⟩ := exists_cutoffRealAdjoint_gradient_bound hK hr hball χ hχ hc
  let χS (x : Space) := χ (chart.symm x)
  let J : Set Space := tsupport χS
  have hχS : ContDiff ℝ ∞ χS := hχ.comp chart.symm.contDiff
  have hχSc : HasCompactSupport χS := hc.comp_homeomorph chart.symm.toHomeomorph
  have hJ : IsCompact J := hχSc
  have hJm : MeasurableSet J := isClosed_tsupport χS |>.measurableSet
  let VJ := (volume J).toReal
  let C₀ := 360 * (2 * VJ + 1) * (3 * ‖spatialTranspose‖ * E ^ 2) ^ 2 * VJ * D ^ 2
  let C := ((Finset.univ : Finset (Fin 3 × Fin 3)).card : ℝ) ^ 2 * C₀
  have hC : 0 ≤ C := by
    have hV : 0 ≤ VJ := ENNReal.toReal_nonneg
    dsimp only [C, C₀]
    positivity
  refine ⟨C, hC, ?_⟩
  intro scale lower hscale e he hei hdet center corner hcore u hu F hF hrep S hS θ
  have hFsmooth := continuous_representative_of_compact_packetBand_smooth hK hu hF hrep
  have hθ : ContDiff ℝ 1 θ := by
    change ContDiff ℝ 1 (fun x : Space => χS x • complexPacketRealVelocity (F (chart.symm x)))
    exact (hχS.of_le (by simp)).smul
      ((complexPacketRealVelocity.contDiff.comp (hFsmooth.comp chart.symm.contDiff)).of_le (by simp))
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
  obtain ⟨hk, hpoint, hsupp⟩ := exists_affineSelectedHighBundle_scaledGradient_bound
    hscale hE hD (norm_nonneg u) e he hei hdet center corner hθ hθc hθcore J hJ hJm hθJ hθgrad
    S hS (Finset.univ : Finset (Fin 3 × Fin 3))
  refine ⟨hk, ?_, ?_⟩
  · simpa only [C, C₀, VJ] using hpoint
  · exact hsupp

end NavierStokes
