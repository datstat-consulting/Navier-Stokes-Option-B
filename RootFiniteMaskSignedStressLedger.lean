import RootWeakFiniteMask
import RootMaskedMomentumLedger
import RootPacketRealProjection
import AffineCoreBilinearMap

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
local notation "Stress" => Lp ComplexPressureStress 2 vol

private noncomputable def rootConvectionAddHom
    (D : C³ ≃L[ℂ] C³) (M : C³ →L[ℂ] C³) : Packet →+ (Packet →+ Packet) where
  toFun := fun u => (affineBesselConvectionBilinear D M u).toAddMonoidHom
  map_zero' := by ext v; simp
  map_add' := by intro u w; ext v; simp

set_option maxHeartbeats 1800000 in
/-- The actual real affine-Leray shell mask gives the signed fixed-collar
    equation in order minus three. The nonlinear term on the left is the
    full projected divergence of the same stress used for pressure. -/
theorem exists_finiteRootMask_signedStressLedger
    {ι : Type*} (I : Finset ι) (p : ι → V → ℝ)
    (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (a : ι → V × V → ℝ) (ha : ∀ j, Measurable (a j)) (hab : ∀ j z, |a j z| ≤ 1)
    {K : Set V} (hK : IsCompact K) (hOff : ∀ j ∈ I, ∀ ξ ∉ K, p j ξ = 0)
    (F : Space ≃L[ℝ] Space) :
    let D := affineFrameInverseTranspose F
    let M := D.toContinuousLinearMap.adjoint.comp D.toContinuousLinearMap
    let B := affineBesselConvectionL1 D M
    let Q (u : Packet) := rootPacketRealProjection
      (affinePhysicalLeray D (finiteRootVelocity I p hp hb ψ hψ a ha hab u))
    let neg := negativeBesselSnapshot (F := C³) 3 (by norm_num)
    ∃ P : Packet →+ Packet,
      (∀ u, P (neg u) = neg (Q u)) ∧
      ∀ (u du linear dw linearW low high shell pressure : Packet) (S : Stress),
        let w := Q u
        let z := u - w
        let commutator := neg dw - neg linearW - P (neg du - neg linear)
        let self := B w w
        neg du - neg linear + B u u = low + high + shell + pressure →
        ((velocityPressureStressL1 w (M.compLpL 2 vol w) : V → ComplexPressureStress)
          =ᵐ[vol] (S : V → ComplexPressureStress)) →
        neg dw - neg linearW + affineBesselStressDivergence D 3 (by norm_num) S =
          commutator - (P self - self) - P (B w z) - P (B z w) - P (B z z) +
            (P low + P high + P shell + P pressure) := by
  intro D M B Q neg
  let T := rootPacketRealProjection.toAddMonoidHom.comp (affinePhysicalLeray D).toAddMonoidHom
  obtain ⟨P, hP⟩ := exists_negativeBessel_finiteRootVelocity_mask I p hp hb ψ hψ a ha hab hK hOff
    3 (by norm_num) T
  refine ⟨P, hP, ?_⟩
  intro u du linear dw linearW low high shell pressure S w z commutator self hMomentum hStress
  have hwz : u = w + z := by dsimp only [z]; abel
  let conv := rootConvectionAddHom D M
  have hBalance := signedMomentumBalance_of_split P conv u w z (neg du - neg linear)
    (neg dw - neg linearW) (low + high + shell + pressure) hwz hMomentum
  have hSelf : affineBesselStressDivergence D 3 (by norm_num) S = B w w :=
    (affineBesselStressDivergenceL1_eq_of_ae D _ S hStress).symm
  rw [hSelf]
  change neg dw - neg linearW + B w w =
    commutator - (P (B w w) - B w w) - P (B w z) - P (B z w) - P (B z z) +
      (P low + P high + P shell + P pressure)
  change neg dw - neg linearW + B w w =
    commutator - (P (B w w) - B w w) - P (B w z) - P (B z w) - P (B z z) +
      P (low + high + shell + pressure) at hBalance
  simpa only [map_add] using hBalance

end NavierStokes
