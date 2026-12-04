import RootStressForceLowModes
import AffineBandlimitedRegularity

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol

noncomputable local instance : NormedSpace ℝ C³ := NormedSpace.complexToReal
local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet

private theorem rootBandWeightCancel {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (s : ℝ) (ξ : V) (w : F) :
    annularSobolevWeight (-s) ξ • (annularSobolevWeight s ξ • w) = w := by
  rw [smul_smul, ← annularSobolevWeight_add, neg_add_cancel, annularSobolevWeight_zero, one_smul]

/-- A compactly supported residual coordinate has an actual banded
    `L²` force, obtained by one bounded inverse weighting operator. -/
theorem exists_root_bandedForce_realization {K : Set V} (hK : IsCompact K) (s : ℝ) (hs : 0 ≤ s) :
    ∃ J : Packet →L[ℝ] Packet, ∀ z : Packet,
      (∀ᵐ ξ ∂vol, ξ ∉ K → z ξ = 0) →
        J z ∈ packetFourierBand K ∧ negativeBesselSnapshot s hs (J z) = z := by
  obtain ⟨C, hC, B, hB, hcoord⟩ := exists_packetFourierBand_sobolevOperator hK s
  let F := Lp.fourierTransformₗᵢ V C³
  let I : Packet →L[ℝ] Packet := F.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  let J := I.comp (B.comp I)
  refine ⟨J, fun z hz => ?_⟩
  have hF (v : Packet) : (𝓕 (I v) : Packet) = v := F.apply_symm_apply v
  have hIz : I z ∈ packetFourierBand K := by
    change ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 (I z) : Packet) ξ = 0
    rw [hF]
    exact hz
  have hweight := hcoord (I z) hIz
  change (B (I z) : V → C³) =ᵐ[vol] fun ξ => annularSobolevWeight s ξ • (𝓕 (I z) : Packet) ξ at hweight
  rw [hF] at hweight
  have hJz : (𝓕 (J z) : Packet) = B (I z) := hF _
  constructor
  · change ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 (J z) : Packet) ξ = 0
    rw [hJz]
    filter_upwards [hweight, hz] with ξ hξ hzero hξK
    rw [hξ, hzero hξK]
    apply PiLp.ext
    intro i
    change annularSobolevWeight s ξ • (0 : ℂ) = 0
    exact smul_zero _
  · apply Lp.ext
    filter_upwards [represents_negativeBesselSnapshot s hs (J z), hweight] with ξ hξ hw
    rw [hξ, hJz, hw]
    exact rootBandWeightCancel s ξ (z ξ)

/-- The compact spectral part of a projected stress divergence is a
    physical force with an `L²` representative and the same low-ball
    estimate, even when the full divergence is only a weak force. -/
theorem exists_banded_force_of_projected_stress
    {s r : ℝ} (hs : 1 ≤ s) (hr : 0 ≤ r) {K : Set V} (hK : IsCompact K)
    (G : C³ ≃L[ℂ] C³) (S : Lp ComplexPressureStress 1 vol) (T : Lp ComplexPressureStress 2 vol)
    (hST : (S : V → ComplexPressureStress) =ᵐ[vol] (T : V → ComplexPressureStress)) :
    let hB : MeasurableSet (Metric.ball (0 : V) r) := Metric.isOpen_ball.measurableSet
    ∃ u ∈ packetFourierBand K,
      negativeBesselSnapshot s (zero_le_one.trans hs) u =
        cutoffL2 hK.isClosed.measurableSet (affineBesselStressDivergence G s hs T) ∧
      ‖negativeBesselSnapshot s (zero_le_one.trans hs) (𝓕⁻ (cutoffL2 hB (𝓕 u : Packet)) : Packet)‖ ≤
        (‖G.symm.toContinuousLinearMap‖ * ‖G.toContinuousLinearMap‖) *
          (3 * ((2 * Real.pi) * Real.sqrt (4 * Real.pi / 3))) * r ^ (5 / 2 : ℝ) * ‖S‖ := by
  intro hB
  let B := Metric.ball (0 : V) r
  let z := affineBesselStressDivergence G s hs T
  let hKm := hK.isClosed.measurableSet
  obtain ⟨J, hJ⟩ := exists_root_bandedForce_realization hK s (zero_le_one.trans hs)
  have hband : ∀ᵐ ξ ∂vol, ξ ∉ K → cutoffL2 hKm z ξ = 0 := by
    filter_upwards [ae_cutoffL2_eq hKm z] with ξ hξ hξK
    rw [hξ, indicator_of_notMem hξK]
  obtain ⟨hu, hcoord⟩ := hJ (cutoffL2 hKm z) hband
  refine ⟨J (cutoffL2 hKm z), hu, hcoord, ?_⟩
  rw [negativeBesselSnapshot_fourier_restriction, hcoord]
  change ‖cutoffL2 hB (cutoffL2 hKm z)‖ ≤ _
  refine le_trans ?_ (norm_cutoffL2_affineBesselStressDivergence_low hs hr G S T hST)
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [ae_cutoffL2_eq hB (cutoffL2 hKm z), ae_cutoffL2_eq hKm z, ae_cutoffL2_eq hB z]
    with ξ h₁ h₂ h₃
  change cutoffL2 hB (cutoffL2 hKm z) ξ = B.indicator (cutoffL2 hKm z : V → C³) ξ at h₁
  change cutoffL2 hB z ξ = B.indicator z ξ at h₃
  rw [h₁, h₃]
  by_cases hξ : ξ ∈ B
  · rw [indicator_of_mem hξ, indicator_of_mem hξ, h₂]
    by_cases hξK : ξ ∈ K
    · rw [indicator_of_mem hξK]
    · rw [indicator_of_notMem hξK, norm_zero]
      exact norm_nonneg _
  · rw [indicator_of_notMem hξ, indicator_of_notMem hξ]

end NavierStokes
