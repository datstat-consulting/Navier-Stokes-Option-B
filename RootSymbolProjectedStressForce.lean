import RootForceFourierMultiplier
import RootProjectedStressBoundaryDecay
import RootProjectedStressForce

/-!
# Symbol-projected stress forces

Apply the residual symbol to the weak negative Bessel coordinate before
recovering the underlying force on its compact Fourier support.
-/

open Filter MeasureTheory Set

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2

/-- A single bounded inverse realizes all coordinates produced by the
    specified compactly supported symbol. -/
theorem exists_root_bandedForce_realization_of_symbol
    {K : Set V} (hK : IsCompact K) (s : ℝ) (hs : 0 ≤ s)
    {p : V → ℝ} (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1)
    (hSupport : ∀ ξ ∉ K, p ξ = 0) :
    ∃ J : Packet →L[ℝ] Packet, ∀ z : Packet,
      let zProjected := rootVectorFrequencyMultiplier p hp hb z
      J zProjected ∈ packetFourierBand K ∧
        negativeBesselSnapshot s hs (J zProjected) = zProjected := by
  obtain ⟨J, hJ⟩ := exists_root_bandedForce_realization hK s hs
  refine ⟨J, fun z => hJ (rootVectorFrequencyMultiplier p hp hb z) ?_⟩
  filter_upwards [coeFn_rootVectorFrequencyMultiplier hp hb z] with ξ hξ hOutside
  rw [hξ, hSupport ξ hOutside, Complex.ofReal_zero, zero_smul]

/-- The specified symbol projects the weak stress coordinate. Its raw
    force realizes that coordinate exactly and obeys the root boundary
    estimate with the norm of the projected coordinate in the high term. -/
theorem exists_banded_symbol_force_of_projected_stress_and_decay
    {s q : ℝ} (hs : 1 ≤ s) (hq : 1 ≤ q)
    {K : Set V} (hK : IsCompact K) {p : V → ℝ}
    (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1) (hSupport : ∀ ξ ∉ K, p ξ = 0)
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) (b : V)
    {M : ℝ} (hM : ‖A.symm.toContinuousLinearMap‖ ≤ M) (D : C³ →L[ℂ] C³)
    (G : C³ ≃L[ℂ] C³) (S : Lp ComplexPressureStress 1 vol) (T : Lp ComplexPressureStress 2 vol)
    (hST : (S : V → ComplexPressureStress) =ᵐ[vol] (T : V → ComplexPressureStress)) :
    let z := rootVectorFrequencyMultiplier p hp hb (affineBesselStressDivergence G s hs T)
    let C := (‖G.symm.toContinuousLinearMap‖ * ‖G.toContinuousLinearMap‖) *
      (3 * ((2 * Real.pi) * Real.sqrt (4 * Real.pi / 3)))
    ∃ u ∈ packetFourierBand K,
      negativeBesselSnapshot s (zero_le_one.trans hs) u = z ∧
      ‖negativeBesselSnapshot s (zero_le_one.trans hs)
          (rootParabolicForcePacket q (zero_lt_one.trans_le hq) A hdet b D u)‖ ≤
        (‖D‖ * (max 1 M ^ (2 : ℕ)) ^ (s / 2)) * q ^ (3 / 2 : ℝ) *
          (q ^ (-(5 / 4) : ℝ) * (C * ‖S‖) + 2 ^ (s / 2 : ℝ) * q ^ (-(s / 2)) * ‖z‖) := by
  intro z C
  let hs' := zero_le_one.trans hs
  let w := affineBesselStressDivergence G s hs T
  obtain ⟨J, hJ⟩ := exists_root_bandedForce_realization_of_symbol hK s hs' hp hb hSupport
  let u := J z
  obtain ⟨hband, hcoord⟩ := hJ w
  refine ⟨u, hband, hcoord, ?_⟩
  have hu : ∀ᵐ ξ ∂vol, ‖negativeBesselSnapshot s hs' u ξ‖ ≤ ‖w ξ‖ := by
    rw [show negativeBesselSnapshot s hs' u = z from hcoord]
    exact ae_norm_rootVectorFrequencyMultiplier_le hp hb w
  have hdecay := norm_rootParabolicForcePacket_decay_of_dominated_projected_stress
    hs hq A hdet b hM D G S T hST u hu
  simpa only [show negativeBesselSnapshot s hs' u = z from hcoord] using hdecay

end NavierStokes
