import HilbertForcedAdjointSubspace
import HilbertInvariantResidualEndpointOrSource
import AffineSolenoidalGalerkinSections

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxHeartbeats 5000000 in
/-- Forced continuum adjoints remain in the compact solenoidal Fourier
    band under the invariant-generator hypothesis used by the affine chart. -/
theorem exists_forced_annularSolenoidal_adjoint
    {K : Set V} (hK : IsCompact K) {a b : ℝ} (hab : a ≤ b)
    (A : ℝ → Packet →L[ℝ] Packet) (g : ℝ → Packet)
    (hA : ContinuousOn A (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hAinv : ∀ t ∈ Icc a b, ∀ x ∈ annularEuclideanSolenoidalBand K,
      (A t).adjoint x ∈ annularEuclideanSolenoidalBand K)
    (hgband : ∀ t ∈ Icc a b, g t ∈ annularEuclideanSolenoidalBand K) :
    ∃ z : ℝ → Packet, z b = 0 ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t) - g t) (Icc a b) t) ∧
      (∀ t ∈ Icc a b, z t ∈ annularEuclideanSolenoidalBand K) ∧
      ∀ t ∈ Icc a b, z t ∈ packetFourierBand K ∧
        affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) (z t) = z t := by
  let W := annularEuclideanSolenoidalBand K
  letI : CompleteSpace W := (isClosed_annularEuclideanSolenoidalBand hK.isClosed.measurableSet).completeSpace_coe
  letI : W.HasOrthogonalProjection := inferInstance
  obtain ⟨z, hterm, hz, hzW⟩ := exists_backward_forced_invariant_hilbert_adjoint hab W A g hA hg hAinv hgband
  exact ⟨z, hterm, hz, hzW, fun t ht => mem_annularEuclideanSolenoidalBand.mp (hzW t ht)⟩

set_option maxHeartbeats 6000000 in
/-- For a charged detector in the invariant annular solenoidal channel,
    forced transposition yields a charged unit packet in the same channel
    at the reset, or a charged forward-source test. -/
theorem exists_annularSolenoidal_residual_endpoint_packet_or_source
    {K : Set V} (hK : IsCompact K) {a b δ M η : ℝ} (hab : a ≤ b)
    (hδ : 0 < δ) (hM : 0 ≤ M) (hη : 0 ≤ η)
    (A : ℝ → Packet →L[ℝ] Packet) (g y f : ℝ → Packet)
    (hA : ContinuousOn A (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hf : ContinuousOn f (Icc a b))
    (hAinv : ∀ t ∈ Icc a b, ∀ x ∈ annularEuclideanSolenoidalBand K,
      (A t).adjoint x ∈ annularEuclideanSolenoidalBand K)
    (hgband : ∀ t ∈ Icc a b, g t ∈ annularEuclideanSolenoidalBand K)
    (hAnorm : ∀ t ∈ Icc a b, ‖A t‖ ≤ M) (hgnorm : ∀ t ∈ Icc a b, ‖g t‖ ≤ η)
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y (-(A t) (y t) + f t) (Icc a b) t)
    (hcharge : δ ≤ |∫ t in a..b, ⟪y t, g t⟫_ℝ|) :
    let C := 1 + Real.exp ((M + 1) * (b - a)) * (η * Real.sqrt (b - a))
    0 < C ∧ ∃ z : ℝ → Packet,
      z b = 0 ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t) - g t) (Icc a b) t) ∧
      (∀ t ∈ Icc a b, ‖z t‖ ≤ C) ∧
      (∀ t ∈ Icc a b, z t ∈ annularEuclideanSolenoidalBand K) ∧
      ((∃ φ : Packet, ‖φ‖ = 1 ∧ φ ∈ annularEuclideanSolenoidalBand K ∧
          δ / (2 * C) ≤ |⟪y a, φ⟫_ℝ|) ∨
        δ / 2 ≤ |∫ t in a..b, ⟪f t, z t⟫_ℝ|) := by
  let W := annularEuclideanSolenoidalBand K
  letI : CompleteSpace W := (isClosed_annularEuclideanSolenoidalBand hK.isClosed.measurableSet).completeSpace_coe
  letI : W.HasOrthogonalProjection := inferInstance
  exact exists_hilbert_invariantResidual_endpoint_packet_or_source hab hδ hM hη W A g y f
    hA hg hf hAinv hgband hAnorm hgnorm hy hcharge

end NavierStokes
