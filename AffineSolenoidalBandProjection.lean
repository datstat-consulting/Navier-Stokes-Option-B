import AffineSolenoidalGalerkinSections
import HilbertBandSectionSuperspace

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxHeartbeats 3000000 in
/-- Smooth solenoidal annular sections have ambient projections that
    also preserve the full annular band. -/
theorem exists_solenoidalAnnularGalerkinSections_preserveBand {K : Set V} (hK : IsCompact K) :
    ∃ (Q : ℕ → Packet →L[ℝ] Packet) (Vn : ℕ → Submodule ℝ Packet),
      (∀ n, FiniteDimensional ℝ (Vn n)) ∧
      (∀ n, Vn n ≤ annularEuclideanSolenoidalBand K) ∧
      (∀ n x, x ∈ Vn n →
        affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) x = x ∧
        ∃ f : V → C³, ContDiff ℝ ∞ f ∧ f =ᵐ[volume] (x : V → C³)) ∧
      (∀ n, ‖Q n‖ ≤ 3) ∧ (∀ x, Tendsto (fun n => Q n x) atTop (𝓝 x)) ∧
      (∀ n, (Q n).adjoint = Q n) ∧ (∀ n x, Q n (Q n x) = Q n x) ∧
      (∀ n x, x ∈ annularEuclideanSolenoidalBand K → Q n x ∈ Vn n) ∧
      (∀ n x, x ∈ packetFourierBand K → Q n x ∈ packetFourierBand K) := by
  letI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  letI : SecondCountableTopology Packet := Lp.SecondCountableTopology
  obtain ⟨Q, Vn, hfinite, hV, hnorm, hlim, hadj, hidem, hmem, hdisp⟩ :=
    exists_hilbertBandSections_preserving_superspaces (annularEuclideanSolenoidalBand K)
      (isClosed_annularEuclideanSolenoidalBand hK.isClosed.measurableSet)
  have hWle : annularEuclideanSolenoidalBand K ≤ packetFourierBand K :=
    fun _ hx => (mem_annularEuclideanSolenoidalBand.mp hx).1
  refine ⟨Q, Vn, hfinite, hV, ?_, hnorm, hlim, hadj, hidem, hmem, ?_⟩
  · intro n x hx
    have h := mem_annularEuclideanSolenoidalBand.mp (hV n hx)
    exact ⟨h.2, packetFourierBand_compact_exists_smoothRepresentative hK h.1⟩
  · intro n x hx
    exact maps_submodule_of_sub_mem hWle (Q n) (hdisp n) hx

end NavierStokes
