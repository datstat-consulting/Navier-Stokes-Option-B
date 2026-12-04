import HilbertBandSectionExistence
import AffineBandlimitedHilbert
import AffineAnnularSolenoidalDensity

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

/-- Annular packets fixed by the ordinary Euclidean Leray projection. -/
noncomputable def annularEuclideanSolenoidalBand (K : Set V) : Submodule ℝ Packet :=
  packetFourierBand K ⊓
    (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) - ContinuousLinearMap.id ℝ Packet).ker

theorem mem_annularEuclideanSolenoidalBand {K : Set V} {u : Packet} :
    u ∈ annularEuclideanSolenoidalBand K ↔
      u ∈ packetFourierBand K ∧
        affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) u = u := by
  change u ∈ packetFourierBand K ∧
    (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) - ContinuousLinearMap.id ℝ Packet) u = 0 ↔ _
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero]

theorem isClosed_annularEuclideanSolenoidalBand {K : Set V} (hK : MeasurableSet K) :
    IsClosed (annularEuclideanSolenoidalBand K : Set Packet) := by
  change IsClosed ((packetFourierBand K : Set Packet) ∩
    ((affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) - ContinuousLinearMap.id ℝ Packet).ker : Set Packet))
  exact (isClosed_packetFourierBand hK).inter
    (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) - ContinuousLinearMap.id ℝ Packet).isClosed_ker

set_option maxHeartbeats 3000000 in
/-- A compact annulus has finite-dimensional sections whose packets have
    smooth representatives and satisfy the Euclidean Leray constraint. -/
theorem exists_solenoidalAnnularGalerkinSections {K : Set V} (hK : IsCompact K) :
    ∃ (Q : ℕ → Packet →L[ℝ] Packet) (Vn : ℕ → Submodule ℝ Packet),
      (∀ n, FiniteDimensional ℝ (Vn n)) ∧
      (∀ n, Vn n ≤ annularEuclideanSolenoidalBand K) ∧
      (∀ n x, x ∈ Vn n →
        affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) x = x ∧
        ∃ f : V → C³, ContDiff ℝ ∞ f ∧ f =ᵐ[volume] (x : V → C³)) ∧
      (∀ n, ‖Q n‖ ≤ 3) ∧ (∀ x, Tendsto (fun n => Q n x) atTop (𝓝 x)) ∧
      (∀ n, (Q n).adjoint = Q n) ∧ (∀ n x, Q n (Q n x) = Q n x) ∧
      (∀ n x, x ∈ annularEuclideanSolenoidalBand K → Q n x ∈ Vn n) := by
  letI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  letI : SecondCountableTopology Packet := Lp.SecondCountableTopology
  obtain ⟨Q, Vn, hfinite, hV, hnorm, hlim, hadj, hconf, hmem⟩ :=
    exists_hilbertBandSectionProjections (annularEuclideanSolenoidalBand K)
      (isClosed_annularEuclideanSolenoidalBand hK.isClosed.measurableSet)
  refine ⟨Q, Vn, hfinite, hV, ?_, hnorm, hlim, hadj, hconf, hmem⟩
  intro n x hx
  have h := mem_annularEuclideanSolenoidalBand.mp (hV n hx)
  exact ⟨h.2, packetFourierBand_compact_exists_smoothRepresentative hK h.1⟩

end NavierStokes
