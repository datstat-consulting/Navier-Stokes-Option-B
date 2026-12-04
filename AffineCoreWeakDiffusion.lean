import AffineCoreInternalConvection
import AffineDiffusionTimeResidual
import AffineProjectedAnnularEnergyTest

open Filter MeasureTheory
open scoped ENNReal FourierTransform SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
local notation "vol" => (volume : Measure V)

set_option maxHeartbeats 950000 in
/-- Order-minus-three diffusion can be evaluated from the physical input's
    Fourier transform. When an order-one coordinate is present, both
    evaluations give the same weighted Fourier multiplier. -/
theorem affineBesselMetricDiffusion_three_eq_two_fourier
    (A : V ≃L[ℝ] V) {u z : Packet} (hz : RepresentsFourierSobolev 1 u z) :
    affineBesselMetricDiffusion 3 (by norm_num) A z =
      affineBesselMetricDiffusion 2 (by norm_num) A (𝓕 u) := by
  apply Lp.ext
  filter_upwards [coeFn_affineBesselMetricDiffusion (by norm_num : (1 : ℝ) ≤ 3) A z,
    coeFn_affineBesselMetricDiffusion (by norm_num : (1 : ℝ) ≤ 2) A (𝓕 u), hz] with ξ h₃ h₂ hξ
  rw [h₃, h₂, hξ]
  have hWeight : weightedAffineMetricDiffusionSymbol 3 A ξ * annularSobolevWeight 1 ξ =
      weightedAffineMetricDiffusionSymbol 2 A ξ := by
    unfold weightedAffineMetricDiffusionSymbol
    rw [mul_right_comm, ← annularSobolevWeight_add]
    norm_num
  calc
    _ = (weightedAffineMetricDiffusionSymbol 3 A ξ * annularSobolevWeight 1 ξ) • (𝓕 u : Packet) ξ :=
      smul_smul _ _ _
    _ = _ := congrArg (fun a : ℝ => a • (𝓕 u : Packet) ξ) hWeight

set_option maxHeartbeats 1250000 in
set_option maxRecDepth 2400 in
/-- The order-minus-three diffusion commutator of the same physical
    moving channel uses the child's physical L² norm directly. -/
theorem norm_affineCoreWeakDiffusionCommutator_le
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    (G : C³ ≃L[ℂ] C³) (m : ℕ) (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    (u : Packet) :
    let Q := transportedAffineProjectedShortTimeAntiWick A hdet G m ψ hψ
    let Qn := movingProjectedNegativeBesselAntiWick ψ hψ 3 (by norm_num) A hdet G m
    let L (v : Packet) := affineBesselMetricDiffusion 2 (by norm_num) A (𝓕 v)
    let W := L (Q u) - Qn (L u)
    ‖W‖ ≤ (‖Q‖ + ‖Qn‖) * ((2 * Real.pi) ^ 2 * (3 * ‖A.symm.toContinuousLinearMap‖ ^ 2)) * ‖u‖ ∧
      ∀ z, RepresentsFourierSobolev 1 u z →
        W = transportedAffineProjectedBesselDiffusion 3 (by norm_num) A hdet G m ψ hψ z := by
  intro Q Qn L W
  let C := (2 * Real.pi) ^ 2 * (3 * ‖A.symm.toContinuousLinearMap‖ ^ 2)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hL (v : Packet) : ‖L v‖ ≤ C * ‖v‖ := by
    simpa only [L, Lp.norm_fourier_eq] using (affineBesselMetricDiffusion 2 (by norm_num) A).le_of_opNorm_le
      (norm_affineBesselMetricDiffusion_le (by norm_num : (1 : ℝ) ≤ 2) A) (𝓕 v : Packet)
  constructor
  · calc
      _ ≤ ‖L (Q u)‖ + ‖Qn (L u)‖ := norm_sub_le _ _
      _ ≤ C * (‖Q‖ * ‖u‖) + ‖Qn‖ * (C * ‖u‖) :=
        add_le_add ((hL _).trans (mul_le_mul_of_nonneg_left (Q.le_opNorm u) hC))
          ((Qn.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hL u) (norm_nonneg Qn)))
      _ = _ := by dsimp only [C]; ring
  · intro z hz
    let Q₁ := transportedAffineProjectedPositiveBesselAntiWick A hdet G m ψ hψ 1 zero_le_one
    let D := affineBesselMetricDiffusion 3 (by norm_num) A
    have hu : D z = L u := affineBesselMetricDiffusion_three_eq_two_fourier A hz
    have hw : D (Q₁ z) = L (Q u) := affineBesselMetricDiffusion_three_eq_two_fourier A
      (hz.transportedAffineProjected zero_le_one A hdet G m ψ hψ)
    have hQn := movingProjectedNegativeBesselAntiWick_eq_transported ψ hψ 3 (by norm_num) A hdet G m
    change Qn = _ at hQn
    have hDiff : transportedAffineProjectedBesselDiffusion 3 (by norm_num) A hdet G m ψ hψ z =
        D (Q₁ z) - Qn (D z) := by
      unfold transportedAffineProjectedBesselDiffusion
      rw [affineProjectedBesselDiffusion_eq_commutator, hQn]
      rfl
    rw [hDiff, hw, hu]

end NavierStokes
