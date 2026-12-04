import HilbertBandSectionExistence
import AffineBandlimitedHilbert

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxHeartbeats 3000000 in
/-- A measurable Fourier band has finite-dimensional sections, with
    self-adjoint ambient projections that converge strongly to the
    identity and keep band packets inside those sections. -/
theorem exists_annularGalerkinSections {K : Set V} (hK : MeasurableSet K) :
    ∃ (Q : ℕ → Packet →L[ℝ] Packet) (Vn : ℕ → Submodule ℝ Packet),
      (∀ n, FiniteDimensional ℝ (Vn n)) ∧
      (∀ n, Vn n ≤ packetFourierBand K) ∧ (∀ n, ‖Q n‖ ≤ 3) ∧
      (∀ x, Tendsto (fun n => Q n x) atTop (𝓝 x)) ∧
      (∀ n, (Q n).adjoint = Q n) ∧ (∀ n x, Q n (Q n x) = Q n x) ∧
      (∀ n x, x ∈ packetFourierBand K → Q n x ∈ Vn n) := by
  letI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  letI : SecondCountableTopology Packet := Lp.SecondCountableTopology
  exact exists_hilbertBandSectionProjections (packetFourierBand K) (isClosed_packetFourierBand hK)

end NavierStokes
