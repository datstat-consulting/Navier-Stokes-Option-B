import PeriodicAffineHighSliceSourcePairing
import PeriodicAffineHighBundleCongruence

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
/-- The slice source pairing can use the canonical continuous adjoint
    representative, so its test is determined by the trajectory. -/
theorem SolvesOn.periodicAffine_highConvection_eq_canonical_sourceBundle_slice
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
    (test : Packet) (htest : test ∈ packetFourierBand K) (Φ : V → C³) (hΦc : Continuous Φ)
    (hΦ : Φ =ᵐ[vol] (test : V → C³)) :
    let χS (x : Space) := χ (chart.symm x)
    let θ (x : Space) := χS x • complexPacketRealVelocity (Φ (chart.symm x))
    let S : Set WaveVector := {n | M < frequencyMagnitude n}
    ∃ hk : ∀ j i, Summable (periodicSourceKernelWeight
      (affineHighDerivativeKernel (scale : ℝ) (F t) (center t) θ S j i)),
      (∫ y : V, dotVelocity (complexPacketRealVelocity (Φ y))
        (periodicAffineLowCutoffHighConvection M scale origin F center χS u (chart y, t))) =
        (⟪∑ q : Fin 3 × Fin 3, periodicSourceTest zero_lt_one
          (affineHighDerivativeKernel (scale : ℝ) (F t) (center t) θ S q.1 q.2) (hk q.1 q.2),
          normalizedFourierSourceAt hu zero_lt_one 0 (physicalTime scale origin t)⟫_ℂ).re := by
  intro χS θ S
  obtain ⟨ψ, hψ, hrep, hk, hwork⟩ := hu.periodicAffine_highConvection_eq_sourceBundle_slice
    hK scale hscale F center corner hdet ht hmean χ hχ hc hcore test htest Φ hΦ
  have hleft : Continuous (fun y : V => ψ (chart y)) := hψ.continuous.comp chart.continuous
  have hright : Continuous (fun y : V => complexPacketRealVelocity (Φ y)) :=
    complexPacketRealVelocity.continuous.comp hΦc
  have heq : (fun y : V => ψ (chart y)) = fun y => complexPacketRealVelocity (Φ y) :=
    (hleft.ae_eq_iff_eq vol hright).mp hrep
  have hθ : (fun x : Space => χS x • ψ x) = θ := by
    funext x
    change χS x • ψ x = χS x • complexPacketRealVelocity (Φ (chart.symm x))
    rw [← congrFun heq (chart.symm x), chart.apply_symm_apply]
  obtain ⟨hk', hbundle⟩ := affineHighKernelBundle_congr_test
    (scale : ℝ) (F t) (center t) S hθ hk
  refine ⟨hk', ?_⟩
  change (∫ y : V, dotVelocity (complexPacketRealVelocity (Φ y))
        (periodicAffineLowCutoffHighConvection M scale origin F center χS u (chart y, t))) =
      (⟪∑ q : Fin 3 × Fin 3, periodicSourceTest zero_lt_one
        (affineHighDerivativeKernel (scale : ℝ) (F t) (center t) (fun x => χS x • ψ x) S q.1 q.2)
        (hk q.1 q.2), normalizedFourierSourceAt hu zero_lt_one 0 (physicalTime scale origin t)⟫_ℂ).re at hwork
  rw [hbundle] at hwork
  exact hwork

end NavierStokes
