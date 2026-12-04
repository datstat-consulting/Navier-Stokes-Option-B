import AffineSolenoidalGalerkinSections
import HilbertProjectedAdjoint

open MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxHeartbeats 4000000 in
/-- A bounded annular compression has a solenoidal backward adjoint. The
    uncompressed operator need not preserve either the band or the constraint. -/
theorem exists_solenoidalAnnular_projected_adjoint
    {K : Set V} (hK : IsCompact K) {a b κ : ℝ} (hab : a ≤ b) (hκ : 0 ≤ κ)
    (B : ℝ → Packet →L[ℝ] Packet) (hB : ContinuousOn B (Icc a b))
    (hcoercive : ∀ t ∈ Icc a b, ∀ x ∈ annularEuclideanSolenoidalBand K,
      κ * ‖x‖ ^ 2 ≤ ⟪x, B t x⟫_ℝ)
    (φ : Packet) (hφ : φ ∈ annularEuclideanSolenoidalBand K) :
    ∃ (P : Packet →L[ℝ] Packet) (z : ℝ → Packet),
      (∀ x, P x = x ↔ x ∈ annularEuclideanSolenoidalBand K) ∧ z b = φ ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt z
        ((hilbertPaddedGalerkinOperator P (B t) κ).adjoint (z t)) (Icc a b) t) ∧
      (∀ t ∈ Icc a b,
        affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) (z t) = z t ∧
        ∃ f : V → C³, ContDiff ℝ ∞ f ∧ f =ᵐ[volume] (z t : V → C³)) ∧
      ∀ t ∈ Icc a b, ‖z t‖ ≤ Real.exp (-κ * (b - t)) * ‖φ‖ := by
  obtain ⟨P, z, hP, hzterm, hz, hzband, hzdecay⟩ :=
    exists_backward_subspace_hilbert_adjoint hab hκ (annularEuclideanSolenoidalBand K)
      (isClosed_annularEuclideanSolenoidalBand hK.isClosed.measurableSet) B hB hcoercive φ hφ
  refine ⟨P, z, hP, hzterm, hz, ?_, hzdecay⟩
  intro t ht
  have h := mem_annularEuclideanSolenoidalBand.mp (hzband t ht)
  exact ⟨h.2, packetFourierBand_compact_exists_smoothRepresentative hK h.1⟩

end NavierStokes
