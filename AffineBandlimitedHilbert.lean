import AffineBandlimitedRegularity
import HilbertAdjointCrossing
import Mathlib.Analysis.InnerProductSpace.Subspace

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

/-- The space of packets supported in a measurable Fourier band is closed
    in the physical-space L² norm. -/
theorem isClosed_packetFourierBand {K : Set V} (hK : MeasurableSet K) :
    IsClosed (packetFourierBand K : Set Packet) := by
  have hF : Continuous (fun u : Packet => (𝓕 u : Packet)) :=
    (Lp.fourierTransformₗᵢ V C³).continuous
  have heq : (packetFourierBand K : Set Packet) =
      {u : Packet | cutoffL2 hK (𝓕 u : Packet) = (𝓕 u : Packet)} := by
    ext u
    constructor
    · intro hu
      exact cutoffL2_eq_self_of_support hK (𝓕 u) hu
    · intro hu
      change ∀ᵐ ξ ∂(volume : Measure V), ξ ∉ K → (𝓕 u : Packet) ξ = 0
      filter_upwards [ae_cutoffL2_eq hK (𝓕 u : Packet)] with ξ hξ hout
      rw [hu, indicator_of_notMem hout] at hξ
      exact hξ
  rw [heq]
  exact isClosed_eq ((continuous_cutoffL2 hK).comp hF) hF

/-- A measurable Fourier-band subspace is complete in the inherited metric. -/
noncomputable def packetFourierBand_completeSpace {K : Set V} (hK : MeasurableSet K) :
    CompleteSpace (packetFourierBand K) :=
  (isClosed_packetFourierBand hK).completeSpace_coe

end NavierStokes