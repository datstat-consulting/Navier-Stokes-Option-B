import AffineBandContinuumTest

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)

/-- The compact-band L² bound holds at every point of a continuous
    representative, not only almost everywhere. -/
theorem norm_continuous_packetRepresentative_le
    {K : Set V} (hK : IsCompact K) {u : Packet} (hu : u ∈ packetFourierBand K)
    {F : V → C³} (hF : Continuous F) (hrep : F =ᵐ[vol] (u : V → C³)) (x : V) :
    ‖F x‖ ≤ Real.sqrt (vol K).toReal * ‖u‖ := by
  have hc : Continuous (fun y => bandReconstruction K hK y (𝓕 u)) :=
    continuous_bandReconstruction hK _
  have hr := ae_bandReconstruction_fourier_eq hK u hu
  have heq : F = fun y => bandReconstruction K hK y (𝓕 u) :=
    (hF.ae_eq_iff_eq vol hc).mp (hrep.trans hr.symm)
  rw [heq]
  calc
    _ ≤ ‖bandReconstruction K hK x‖ * ‖(𝓕 u : Packet)‖ :=
      (bandReconstruction K hK x).le_opNorm _
    _ ≤ Real.sqrt (vol K).toReal * ‖u‖ := by
      simpa only [Lp.norm_fourier_eq] using
        mul_le_mul_of_nonneg_right (norm_bandReconstruction_le hK x) (norm_nonneg (𝓕 u : Packet))

end NavierStokes
