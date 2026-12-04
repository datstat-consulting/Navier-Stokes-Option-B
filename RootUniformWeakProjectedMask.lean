import RootWeakFiniteMask
import RootWeakVelocityMaskBound
import RootWeakRealProjection
import RootChannelMaskBand

open MeasureTheory Set
open scoped ENNReal SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2

set_option maxHeartbeats 1600000 in
/-- The negative Sobolev bound of the actual finite shell mask followed
    by affine Leray and real projection. -/
theorem norm_negativeBessel_realAffineLeray_finiteMask_le
    {ι : Type*} (I : Finset ι) (p : ι → V → ℝ)
    (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (hpartition : ∀ ξ, ∑ j ∈ I, p j ξ ^ 2 ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (a : ι → V × V → ℝ) (ha : ∀ j, Measurable (a j)) (hab : ∀ j z, |a j z| ≤ 1)
    (ha₀ : ∀ j z, 0 ≤ a j z) (F : Space ≃L[ℝ] Space)
    {K : Set V} (hK : IsCompact K) (hOff : ∀ j ∈ I, ∀ ξ ∉ K, p j ξ = 0)
    {s ρ R : ℝ} (hs : 0 ≤ s) (hρ : 0 < ρ) (hR : ρ ≤ R)
    (scale : ι → ℝ) (hScale : ∀ j ∈ I, 0 ≤ scale j)
    (hCollar : ∀ j ∈ I, ∀ ξ, p j ξ ≠ 0 → ρ * scale j ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ R * scale j)
    (u : Packet) :
    let D := affineFrameInverseTranspose F
    let W := rootPacketRealProjection
      (affinePhysicalLeray D (finiteRootVelocity I p hp hb ψ hψ a ha hab u))
    ‖negativeBesselSnapshot s hs W‖ ≤
      ((‖D.symm.toContinuousLinearMap‖ * ‖D.toContinuousLinearMap‖) * (R / ρ) ^ s) *
        ‖negativeBesselSnapshot s hs u‖ := by
  intro D W
  let q := finiteRootVelocity I p hp hb ψ hψ a ha hab u
  have hq : q ∈ packetFourierBand K := finiteRootVelocity_mem_packetFourierBand I p hp hb ψ hψ a ha hab hOff u
  have h := norm_negativeBessel_finiteRootVelocity_le_of_fixedCollar I p hp hb hpartition ψ hψ a ha hab ha₀
    hs hρ hR scale hScale hCollar u
  refine (norm_negativeBesselSnapshot_realAffineLeray_le hK hq D s hs).trans ?_
  exact (mul_le_mul_of_nonneg_left h (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (mul_assoc _ _ _).symm

set_option maxHeartbeats 1250000 in
/-- The weak-coordinate shell mask used in momentum has a bound that is
    uniform across shell counts and scales. The real-part readout costs
    no factor. The affine Leray factor is the frame condition bound. -/
theorem exists_bounded_negativeBessel_realAffineLeray_finiteMask
    {ι : Type*} (I : Finset ι) (p : ι → V → ℝ)
    (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (hpartition : ∀ ξ, ∑ j ∈ I, p j ξ ^ 2 ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (a : ι → V × V → ℝ) (ha : ∀ j, Measurable (a j)) (hab : ∀ j z, |a j z| ≤ 1)
    (ha₀ : ∀ j z, 0 ≤ a j z) (F : Space ≃L[ℝ] Space)
    {K : Set V} (hK : IsCompact K) (hOff : ∀ j ∈ I, ∀ ξ ∉ K, p j ξ = 0)
    {s ρ R : ℝ} (hs : 0 ≤ s) (hρ : 0 < ρ) (hR : ρ ≤ R)
    (scale : ι → ℝ) (hScale : ∀ j ∈ I, 0 ≤ scale j)
    (hCollar : ∀ j ∈ I, ∀ ξ, p j ξ ≠ 0 → ρ * scale j ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ R * scale j) :
    let D := affineFrameInverseTranspose F
    let W (u : Packet) := rootPacketRealProjection
      (affinePhysicalLeray D (finiteRootVelocity I p hp hb ψ hψ a ha hab u))
    let C := (‖D.symm.toContinuousLinearMap‖ * ‖D.toContinuousLinearMap‖) * (R / ρ) ^ s
    ∃ P : Packet →+ Packet, Continuous P ∧
      (∀ u, P (negativeBesselSnapshot s hs u) = negativeBesselSnapshot s hs (W u)) ∧
      ∀ z, ‖P z‖ ≤ C * ‖z‖ := by
  intro D W C
  let T := rootPacketRealProjection.toAddMonoidHom.comp (affinePhysicalLeray D).toAddMonoidHom
  obtain ⟨P, hP, hBound⟩ := exists_negativeBessel_finiteRootVelocity_mask_with_bound I p hp hb ψ hψ a ha hab
    hK hOff s hs T
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (Real.rpow_nonneg (div_nonneg (hρ.le.trans hR) hρ.le) _)
  have hPhysical (u : Packet) : ‖negativeBesselSnapshot s hs (W u)‖ ≤ C * ‖negativeBesselSnapshot s hs u‖ :=
    norm_negativeBessel_realAffineLeray_finiteMask_le I p hp hb hpartition ψ hψ a ha hab ha₀ F hK hOff
      hs hρ hR scale hScale hCollar u
  have hNorm := hBound C hC hPhysical
  have hCont : Continuous P := by
    apply (LipschitzWith.of_dist_le_mul (K := ⟨C, hC⟩) ?_).continuous
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact hNorm (x - y)
  exact ⟨P, hCont, hP, hNorm⟩

#print axioms norm_negativeBessel_realAffineLeray_finiteMask_le

end NavierStokes
