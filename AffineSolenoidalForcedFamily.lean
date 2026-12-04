import HilbertForcedInvariantFamily
import AffineSolenoidalForcedAdjoint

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

set_option maxHeartbeats 6000000 in
/-- Uniformly bounded detector forcings give a family of forced adjoints
    in one solenoidal band, at all selected terminal times, with one cap. -/
theorem exists_forced_annularSolenoidal_adjoint_family
    {ι : Type*} {K : Set V} (hK : IsCompact K) {a b M η : ℝ}
    (hab : a ≤ b) (hM : 0 ≤ M) (hη : 0 ≤ η)
    (A : ℝ → Packet →L[ℝ] Packet) (hA : ContinuousOn A (Icc a b))
    (hAinv : ∀ t ∈ Icc a b, ∀ x ∈ annularEuclideanSolenoidalBand K,
      (A t).adjoint x ∈ annularEuclideanSolenoidalBand K)
    (hAnorm : ∀ t ∈ Icc a b, ‖A t‖ ≤ M)
    (τ : ι → ℝ) (hτ : ∀ i, τ i ∈ Icc a b)
    (g : ι → ℝ → Packet) (hg : ∀ i, ContinuousOn (g i) (Icc a b))
    (hgW : ∀ i t, t ∈ Icc a b → g i t ∈ annularEuclideanSolenoidalBand K)
    (hgnorm : ∀ i t, t ∈ Icc a b → ‖g i t‖ ≤ η) :
    let C := 1 + Real.exp ((M + 1) * (b - a)) * (η * Real.sqrt (b - a))
    0 < C ∧ ∃ z : ι → ℝ → Packet,
      (∀ i, z i (τ i) = 0) ∧
      (∀ i t, t ∈ Icc a (τ i) → HasDerivWithinAt (z i)
        ((A t).adjoint (z i t) - g i t) (Icc a (τ i)) t) ∧
      (∀ i t, t ∈ Icc a (τ i) → z i t ∈ annularEuclideanSolenoidalBand K) ∧
      ∀ i t, t ∈ Icc a (τ i) → ‖z i t‖ ≤ C := by
  let W := annularEuclideanSolenoidalBand K
  letI : CompleteSpace W := (isClosed_annularEuclideanSolenoidalBand hK.isClosed.measurableSet).completeSpace_coe
  letI : W.HasOrthogonalProjection := inferInstance
  exact exists_forced_invariant_adjoint_family hab hM hη W A hA hAinv hAnorm τ hτ g hg hgW hgnorm

end NavierStokes
