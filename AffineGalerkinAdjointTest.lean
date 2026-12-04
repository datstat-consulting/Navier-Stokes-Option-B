import AffineGalerkinTestRepresentatives
import HilbertPaddedGalerkin

open MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

/-- A section-valued differentiable trajectory has its derivative in the
    same section, including at the endpoints of a nondegenerate interval. -/
theorem finiteGalerkin_derivative_mem {a b : ℝ} (hab : a < b)
    (W : Submodule ℝ Packet) [FiniteDimensional ℝ W]
    (u u' : ℝ → Packet)
    (hderiv : ∀ t ∈ Icc a b, HasDerivWithinAt u (u' t) (Icc a b) t)
    (hmem : ∀ t ∈ Icc a b, u t ∈ W) :
    ∀ t ∈ Icc a b, u' t ∈ W := by
  let P := W.starProjection
  have hfixed (t : ℝ) (ht : t ∈ Icc a b) : P (u t) = u t :=
    (Submodule.starProjection_eq_self_iff).2 (hmem t ht)
  intro t ht
  have hp := P.hasFDerivAt.comp_hasDerivWithinAt t (hderiv t ht)
  have hu : HasDerivWithinAt (fun s => P (u s)) (u' t) (Icc a b) t :=
    (hderiv t ht).congr (fun s hs => hfixed s hs) (hfixed t ht)
  have heq := (uniqueDiffOn_Icc hab).eq ht hp hu
  have heval := congrArg (fun L : ℝ →L[ℝ] Packet => L 1) heq
  have hderivEq : P (u' t) = u' t := by
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using heval
  rw [← hderivEq]
  exact W.starProjection_apply_mem _

private theorem continuousOn_realAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {J : Set ℝ}
    (Z : ℝ → H →L[ℝ] H) (hZ : ContinuousOn Z J) :
    ContinuousOn (fun t => (Z t).adjoint) J :=
  ContinuousLinearMap.adjoint.continuous.comp_continuousOn hZ

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 3000000 in
/-- The actual padded Galerkin adjoint trajectory and its derivative
    have jointly continuous, spatially smooth-profile representatives. -/
theorem exists_finiteGalerkin_paddedAdjoint_representatives
    {K : Set V} (hK : IsCompact K) {a b : ℝ} (hab : a < b)
    (W : Submodule ℝ Packet) [FiniteDimensional ℝ W] (hW : W ≤ packetFourierBand K)
    (Q : Packet →L[ℝ] Packet) (A : ℝ → Packet →L[ℝ] Packet)
    (hA : ContinuousOn A (Icc a b)) (padding : ℝ) (w : ℝ → Packet)
    (hw : ∀ t ∈ Icc a b, HasDerivWithinAt w
      ((hilbertPaddedGalerkinOperator Q (A t) padding).adjoint (w t)) (Icc a b) t)
    (hmem : ∀ t ∈ Icc a b, w t ∈ W) :
    ∃ Φ Φ' : V × ℝ → C³,
      ContinuousOn Φ (univ ×ˢ Icc a b) ∧ ContinuousOn Φ' (univ ×ˢ Icc a b) ∧
      (∀ y t, t ∈ Icc a b → HasDerivWithinAt (fun s => Φ (y, s)) (Φ' (y, t)) (Icc a b) t) ∧
      (∀ t ∈ Icc a b, (fun y => Φ (y, t)) =ᵐ[vol] (w t : V → C³)) ∧
      (∀ t ∈ Icc a b, (fun y => Φ' (y, t)) =ᵐ[vol]
        ((hilbertPaddedGalerkinOperator Q (A t) padding).adjoint (w t) : V → C³)) := by
  let B (t : ℝ) := hilbertPaddedGalerkinOperator Q (A t) padding
  let w' (t : ℝ) := (B t).adjoint (w t)
  have hcompressed : ContinuousOn (fun t => Q.comp ((A t).comp Q)) (Icc a b) :=
    continuousOn_const.clm_comp (hA.clm_comp continuousOn_const)
  have hconstant : ContinuousOn (fun _ : ℝ => padding • (ContinuousLinearMap.id ℝ Packet - Q))
      (Icc a b) := continuousOn_const
  have hB : ContinuousOn B (Icc a b) := hcompressed.add hconstant
  have hwc : ContinuousOn w (Icc a b) := fun t ht => (hw t ht).continuousWithinAt
  have hw'c : ContinuousOn w' (Icc a b) := (continuousOn_realAdjoint B hB).clm_apply hwc
  have hderiv : ∀ t ∈ Icc a b, HasDerivWithinAt w (w' t) (Icc a b) t := hw
  have hmem' := finiteGalerkin_derivative_mem hab W w w' hderiv hmem
  obtain ⟨Φ, Φ', hΦ, hΦ', htime, hrep, hrep'⟩ :=
    exists_finiteGalerkin_trajectory_representatives hK W hW (Icc a b) w w' hwc hw'c hderiv hmem
  exact ⟨Φ, Φ', hΦ, hΦ', htime, hrep, fun t ht => hrep' t ht (hmem' t ht)⟩

end NavierStokes
