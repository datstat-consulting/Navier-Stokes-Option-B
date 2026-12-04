import AffineSolenoidalComplementDefect
import OrthogonalComplementNorming
import AffineSolenoidalComplementWork
import ContinuousDetectorWorkPoint

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
/-- Charged complementary work produces a unit band-complement or
    non-solenoidal norming packet on the same time window. -/
theorem solenoidalComplement_charged_work_forces_packet
    {K : Set V} (hK : IsCompact K) {a b δ Z : ℝ} (hab : a < b) (hδ : 0 < δ) (hZ : 0 < Z)
    (U g : ℝ → Packet) (hU : ContinuousOn U (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hgnorm : ∀ t ∈ Icc a b, ‖g t‖ ≤ Z) :
    letI : CompleteSpace (packetFourierBand K) :=
      (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    letI : CompleteSpace (annularEuclideanSolenoidalBand K) :=
      (isClosed_annularEuclideanSolenoidalBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    let Q := (annularEuclideanSolenoidalBand K).starProjection
    let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
    δ ≤ |∫ t in a..b, ⟪U t, g t - Q (g t)⟫_ℝ| →
      (∃ t ∈ Icc a b, ∃ φ : Packet, ‖φ‖ = 1 ∧ P φ = 0 ∧
        (δ / 2) / (Z * (b - a)) ≤ ⟪U t, φ⟫_ℝ) ∨
      ∃ t ∈ Icc a b, ∃ φ : Packet, ‖φ‖ = 1 ∧ L φ = 0 ∧
        (δ / 2) / (Z * (b - a)) ≤ ⟪U t, φ⟫_ℝ := by
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  letI : CompleteSpace (annularEuclideanSolenoidalBand K) :=
    (isClosed_annularEuclideanSolenoidalBand hK.isClosed.measurableSet).completeSpace_coe
  intro P Q L hcharge
  have htime : 0 < b - a := sub_pos.mpr hab
  have hthreshold : 0 < (δ / 2) / (Z * (b - a)) := by positivity
  rcases solenoidalComplement_charged_work_forces_defect hK hab hZ U g hU hg hgnorm hcharge with
      ⟨t, ht, hoff⟩ | ⟨t, ht, hnonSolenoidal⟩
  · left
    have hP : P.adjoint = P := (packetFourierBand K).starProjection_isSymmetric.clm_adjoint_eq
    have hPidemp (x : Packet) : P (P x) = P x :=
      (Submodule.starProjection_eq_self_iff).2 ((packetFourierBand K).starProjection_apply_mem x)
    obtain ⟨φ, hφ, hφP, hpair⟩ :=
      exists_orthogonalComplement_norming_packet P hP hPidemp (U t) hthreshold hoff
    exact ⟨t, ht, φ, hφ, hφP, hpair⟩
  · right
    have hL : L.adjoint = L := affineEuclideanLeray_selfAdjoint
    have hLidemp (x : Packet) : L (L x) = L x :=
      affinePhysicalLeray_idempotent (ContinuousLinearEquiv.refl ℂ C³) x
    obtain ⟨φ, hφ, hφL, hpair⟩ :=
      exists_orthogonalComplement_norming_packet L hL hLidemp (U t) hthreshold hnonSolenoidal
    exact ⟨t, ht, φ, hφ, hφL, hpair⟩

end NavierStokes

