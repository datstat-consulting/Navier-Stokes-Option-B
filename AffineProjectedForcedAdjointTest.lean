import AffineLerayAdjointRange
import AffineBandContinuumTest

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

private theorem continuousOn_realAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {J : Set ℝ}
    (Z : ℝ → H →L[ℝ] H) (hZ : ContinuousOn Z J) :
    ContinuousOn (fun t => (Z t).adjoint) J :=
  ContinuousLinearMap.adjoint.continuous.comp_continuousOn hZ

private theorem norm_realAdjoint_apply_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : H →L[ℝ] H) (x : H) :
    ‖A.adjoint x‖ ≤ ‖A‖ * ‖x‖ := by
  have h := A.adjoint.le_opNorm x
  rw [ContinuousLinearMap.adjoint.norm_map] at h
  exact h

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 3000000 in
/-- Projecting the continuum adjoint onto the fixed Euclidean solenoidal
    band gives a test in every affine Leray-adjoint range. Its evolution
    retains both the forcing and the coupling to the discarded component. -/
theorem exists_projected_compactBand_forcedAdjoint_test {K : Set V} (hK : IsCompact K)
    {a b : ℝ} (hab : a < b) (A : ℝ → Packet →L[ℝ] Packet)
    (hA : ContinuousOn A (Icc a b)) (g : ℝ → Packet) (hg : ContinuousOn g (Icc a b)) (z : ℝ → Packet)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t) - g t) (Icc a b) t)
    (hband : ∀ t ∈ Icc a b, z t ∈ packetFourierBand K) :
    let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
    let w (t : ℝ) := L (z t)
    let w' (t : ℝ) := L ((A t).adjoint (z t) - g t)
    let residual (t : ℝ) := L ((A t).adjoint (z t - w t))
    ∃ Φ Φ' : V × ℝ → C³,
      ContinuousOn Φ (univ ×ˢ Icc a b) ∧ ContinuousOn Φ' (univ ×ˢ Icc a b) ∧
      (∀ y t, t ∈ Icc a b → HasDerivWithinAt (fun s => Φ (y, s)) (Φ' (y, t)) (Icc a b) t) ∧
      (∀ t ∈ Icc a b, (fun y => Φ (y, t)) =ᵐ[vol] (w t : V → C³)) ∧
      (∀ t ∈ Icc a b, (fun y => Φ' (y, t)) =ᵐ[vol] (w' t : V → C³)) ∧
      (∀ t ∈ Icc a b, ∀ D : C³ ≃L[ℂ] C³, (affinePhysicalLeray D).adjoint (w t) = w t) ∧
      (∀ t ∈ Icc a b, w t ∈ packetFourierBand K) ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt w
        (L ((A t).adjoint (w t)) + residual t - L (g t)) (Icc a b) t) ∧
      ∀ t, ‖residual t‖ ≤ ‖L‖ * (‖A t‖ * ‖z t - w t‖) := by
  intro L w w' residual
  have hzc : ContinuousOn z (Icc a b) := fun t ht => (hz t ht).continuousWithinAt
  have hza : ContinuousOn (fun t => (A t).adjoint (z t) - g t) (Icc a b) :=
    ((continuousOn_realAdjoint A hA).clm_apply hzc).sub hg
  have hwc : ContinuousOn w (Icc a b) := L.continuous.comp_continuousOn hzc
  have hw'c : ContinuousOn w' (Icc a b) := L.continuous.comp_continuousOn hza
  have hderiv : ∀ t ∈ Icc a b, HasDerivWithinAt w (w' t) (Icc a b) t :=
    fun t ht => L.hasFDerivAt.comp_hasDerivWithinAt t (hz t ht)
  have hwband : ∀ t ∈ Icc a b, w t ∈ packetFourierBand K :=
    fun t ht => affinePhysicalLeray_mem_packetFourierBand _ K (hband t ht)
  obtain ⟨Φ, Φ', hΦ, hΦ', htime, hrep, hrep'⟩ :=
    exists_compactBand_trajectory_representatives hK hab w w' hwc hw'c hderiv hwband
  refine ⟨Φ, Φ', hΦ, hΦ', htime, hrep, hrep', ?_, hwband, ?_, ?_⟩
  · intro t ht D
    apply affinePhysicalLeray_adjoint_eq_self_of_euclidean
    exact affinePhysicalLeray_idempotent (ContinuousLinearEquiv.refl ℂ C³) (z t)
  · intro t ht
    have heq : w' t = L ((A t).adjoint (w t)) + residual t - L (g t) := by
      dsimp only [w', residual]
      simp only [map_sub]
      abel
    exact (hderiv t ht).congr_deriv heq
  · intro t
    calc
      ‖residual t‖ ≤ ‖L‖ * ‖(A t).adjoint (z t - w t)‖ := L.le_opNorm _
      _ ≤ ‖L‖ * (‖A t‖ * ‖z t - w t‖) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact norm_realAdjoint_apply_le (A t) (z t - w t)

end NavierStokes
