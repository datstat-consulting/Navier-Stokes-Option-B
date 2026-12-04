import AffineBandlimitedFirstDerivative
import AffineBandlimitedRegularity

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)

/-- Every continuous representative of a packet with bounded Fourier
    support has a spatial derivative controlled by packet L² energy. -/
theorem norm_fderiv_continuous_packetRepresentative_le
    {K : Set V} {r : ℝ} (hr : 0 ≤ r)
    (hK : K ⊆ Metric.closedBall (0 : V) r) {u : Packet}
    (hu : u ∈ packetFourierBand K) {F : V → C³} (hF : Continuous F)
    (hrep : F =ᵐ[vol] (u : V → C³)) (x : V) :
    ‖fderiv ℝ F x‖ ≤ (2 * Real.pi) * r *
      Real.sqrt (vol (Metric.closedBall 0 r)).toReal * ‖u‖ := by
  have hball : ∀ᵐ ξ ∂vol, ξ ∉ Metric.closedBall (0 : V) r → (𝓕 u : Packet) ξ = 0 := by
    filter_upwards [hu] with ξ hξ hout
    exact hξ (fun hmem => hout (hK hmem))
  have hsupp : ∀ᵐ ξ ∂vol, r < ‖ξ‖ → (𝓕 u : Packet) ξ = 0 := by
    filter_upwards [hball] with ξ hξ hlarge
    apply hξ
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hlarge
  have hint : Integrable ((𝓕 u : Packet) : V → C³) :=
    integrable_of_compact_spectrum (isCompact_closedBall (0 : V) r) (𝓕 u) hball
  obtain ⟨hsmooth, hbound⟩ := smooth_and_norm_fderiv_inverseFourier_le_of_spectral_ball_l2
    (Lp.memLp (𝓕 u : Packet)) hr hsupp
  have heq := ae_inverseFourierLp_eq_integral_of_integrable (𝓕 u : Packet) hint
  have hinv : (𝓕⁻ (𝓕 u) : Packet) = u := (Lp.fourierTransformₗᵢ V C³).symm_apply_apply u
  rw [hinv] at heq
  have hpoint : F = 𝓕⁻ (((𝓕 u : Packet) : V → C³)) :=
    (hF.ae_eq_iff_eq vol hsmooth.continuous).mp (hrep.trans heq)
  rw [hpoint]
  simpa only [← Lp.norm_def, Lp.norm_fourier_eq] using hbound x

end NavierStokes
