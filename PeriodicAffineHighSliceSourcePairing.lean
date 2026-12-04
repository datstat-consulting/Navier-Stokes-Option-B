import PeriodicAffineHighWorkPhysicalPairing
import PeriodicAffinePhysicalHighTranspose

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
/-- On a regular slice the actual affine high-convection work is the
    real pairing with a finite bundle of unrestricted physical source tests. -/
theorem SolvesOn.periodicAffine_highConvection_eq_sourceBundle_slice
    {K : Set V} (hK : IsCompact K) {T ν M origin t : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (scale : ℝˣ) (hscale : 1 ≤ (scale : ℝ))
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space) (corner : Space)
    (hdet : LinearMap.det (F t).toLinearEquiv.toLinearMap = 1)
    (ht : physicalTime scale origin t ∈ Ico 0 T)
    (hmean : velocityFourierCoeff (fun x => u (x, physicalTime scale origin t)) 0 = 0)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hcore : tsupport (fun x : Space => χ (chart.symm x)) ⊆ affinePosition (scale : ℝ) (center t) (F t) ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    (test : Packet) (htest : test ∈ packetFourierBand K) (Φ : V → C³)
    (hΦ : Φ =ᵐ[vol] (test : V → C³)) :
    let χS (x : Space) := χ (chart.symm x)
    let S : Set WaveVector := {n | M < frequencyMagnitude n}
    ∃ ψ : Space → Space, ContDiff ℝ 1 ψ ∧
      (∀ᵐ y ∂vol, ψ (chart y) = complexPacketRealVelocity (Φ y)) ∧
      ∃ hk : ∀ j i, Summable (periodicSourceKernelWeight
        (affineHighDerivativeKernel (scale : ℝ) (F t) (center t) (fun x => χS x • ψ x) S j i)),
      (∫ y : V, dotVelocity (complexPacketRealVelocity (Φ y))
        (periodicAffineLowCutoffHighConvection M scale origin F center χS u (chart y, t))) =
        (⟪∑ q : Fin 3 × Fin 3, periodicSourceTest zero_lt_one
          (affineHighDerivativeKernel (scale : ℝ) (F t) (center t) (fun x => χS x • ψ x) S q.1 q.2)
          (hk q.1 q.2), normalizedFourierSourceAt hu zero_lt_one 0 (physicalTime scale origin t)⟫_ℂ).re := by
  classical
  intro χS S
  obtain ⟨ψ, hψ, hψrep, htranspose⟩ :=
    hu.periodicAffine_highConvection_transpose_slice hK scale F center ht χ hχ hc test htest Φ hΦ
  let θ (x : Space) := χS x • ψ x
  have hχS : ContDiff ℝ 1 χS := ((hχ.comp chart.symm.contDiff).of_le (by simp))
  have hχSc : HasCompactSupport χS := hc.comp_homeomorph chart.symm.toHomeomorph
  have hθ : ContDiff ℝ 1 θ := hχS.smul hψ
  have hθc : HasCompactSupport θ := hχSc.smul_right
  have hθsupp : tsupport θ ⊆ tsupport χS := by
    apply closure_minimal _ (isClosed_tsupport χS)
    intro x hx
    by_contra h
    exact hx (by simp [θ, image_eq_zero_of_notMem_tsupport h])
  have hθcore : tsupport θ ⊆ affinePosition (scale : ℝ) (center t) (F t) ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)} := hθsupp.trans hcore
  have hks (j i : Fin 3) := exists_affineHighDerivativeKernel_source_bound hscale zero_lt_one (F t) hdet
    (center t) corner hθ hθc hθcore S j i
  choose hk hbound using hks
  refine ⟨ψ, hψ, hψrep, hk, ?_⟩
  have hpair := hu.integral_affineHighWork_eq_sourceBundle ht hmean (scale : ℝ) (F t) (center t) hθ hθc hk
  calc
    _ = ∫ x : Space, dotVelocity (fderiv ℝ θ x ((scale : ℝ)⁻¹ • (F t).symm
      (u ((scale : ℝ)⁻¹ • F t x + center t, physicalTime scale origin t) -
        periodicLowFrequencyVelocity M (fun y => u (y, physicalTime scale origin t))
          ((scale : ℝ)⁻¹ • F t x + center t))))
      (spatialTranspose ((scale : ℝ)⁻¹ • (F t).toContinuousLinearMap)
        (u ((scale : ℝ)⁻¹ • F t x + center t, physicalTime scale origin t))) := by
      simpa only [θ, affineOneForm, affineSpacetime, parabolicFrame_apply, parabolicFrame_toCLM] using htranspose
    _ = _ := hpair

end NavierStokes
