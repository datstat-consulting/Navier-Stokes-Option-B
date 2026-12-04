import RootForcePacketAffineBound
import RootForceFourierRestriction

open Filter MeasureTheory Set
open scoped FourierTransform

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2

private theorem rootParabolicForcePacket_add
    (q : ℝ) (hq : 0 < q) (A : V ≃L[ℝ] V)
    (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) (b : V)
    (D : C³ →L[ℂ] C³) (u v : Packet) :
    rootParabolicForcePacket q hq A hdet b D (u + v) =
      rootParabolicForcePacket q hq A hdet b D u + rootParabolicForcePacket q hq A hdet b D v := by
  let T := rootParabolicForcePacket q hq A hdet b D
  have hF := quasiMeasurePreserving_rootParabolicSignalArgument hq A hdet b
  have hsum := (Lp.coeFn_add u v).comp_tendsto hF.tendsto_ae
  apply Lp.ext
  filter_upwards [coeFn_rootParabolicForcePacket q hq A hdet b D (u + v),
    coeFn_rootParabolicForcePacket q hq A hdet b D u,
    coeFn_rootParabolicForcePacket q hq A hdet b D v, Lp.coeFn_add (T u) (T v), hsum]
    with x h₁ h₂ h₃ h₄ h₅
  change (u + v) (A (q • x) + b) = u (A (q • x) + b) + v (A (q • x) + b) at h₅
  rw [h₁, h₄, Pi.add_apply, h₂, h₃, h₅, map_add, smul_add]

private theorem negativeBesselSnapshot_add_force
    (s : ℝ) (hs : 0 ≤ s) (u v : Packet) :
    negativeBesselSnapshot s hs (u + v) = negativeBesselSnapshot s hs u + negativeBesselSnapshot s hs v := by
  change lowerFourierSobolev 0 s hs ((Lp.fourierTransformₗᵢ V C³) (u + v)) = _
  rw [map_add, map_add]
  rfl

private theorem cutoffL2_add_complement {B : Set V} (hB : MeasurableSet B) (u : Packet) :
    cutoffL2 hB u + cutoffL2 hB.compl u = u := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (cutoffL2 hB u) (cutoffL2 hB.compl u),
    ae_cutoffL2_eq hB u, ae_cutoffL2_eq hB.compl u] with ξ hsum hlo hhi
  rw [hsum, Pi.add_apply, hlo, hhi]
  by_cases hξ : ξ ∈ B
  · rw [indicator_of_mem hξ, indicator_of_notMem (not_not_intro hξ), add_zero]
  · rw [indicator_of_notMem hξ, indicator_of_mem (show ξ ∈ Bᶜ from hξ), zero_add]

/-- Split a single child force at the positive radius. Its low coordinate
    enters with the inhomogeneous contraction and its complementary
    coordinate gains the annular factor. -/
theorem norm_negativeBesselSnapshot_rootParabolicForcePacket_split
    {s r q : ℝ} (hs : 0 ≤ s) (hr : 0 < r) (hq : 1 ≤ q)
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) (b : V)
    {M : ℝ} (hM : ‖A.symm.toContinuousLinearMap‖ ≤ M) (D : C³ →L[ℂ] C³) (u : Packet) :
    let hB : MeasurableSet (Metric.ball (0 : V) r) := Metric.isOpen_ball.measurableSet
    let z := negativeBesselSnapshot s hs u
    ‖negativeBesselSnapshot s hs
        (rootParabolicForcePacket q (zero_lt_one.trans_le hq) A hdet b D u)‖ ≤
      (‖D‖ * (max 1 M ^ (2 : ℕ)) ^ (s / 2)) *
        (q ^ (3 / 2 : ℝ) * ‖cutoffL2 hB z‖ +
          q ^ (3 / 2 - s : ℝ) * (1 + (r ^ 2)⁻¹) ^ (s / 2) * ‖cutoffL2 hB.compl z‖) := by
  intro hB z
  let hq' := zero_lt_one.trans_le hq
  let T := rootParabolicForcePacket q hq' A hdet b D
  let F := Lp.fourierTransformₗᵢ V C³
  let lo : Packet := F.symm (cutoffL2 hB (F u))
  let hi : Packet := F.symm (cutoffL2 hB.compl (F u))
  have hsum : lo + hi = u := by
    apply F.injective
    rw [map_add]
    change F (F.symm (cutoffL2 hB (F u))) + F (F.symm (cutoffL2 hB.compl (F u))) = F u
    rw [F.apply_symm_apply, F.apply_symm_apply, cutoffL2_add_complement]
  have hfhi : (𝓕 hi : Packet) = cutoffL2 hB.compl (F u) := F.apply_symm_apply _
  have hfloor : ∀ᵐ ξ ∂vol, ‖ξ‖ < r → (𝓕 hi : Packet) ξ = 0 := by
    rw [hfhi]
    filter_upwards [ae_cutoffL2_eq hB.compl (F u)] with ξ hξ hlt
    have hmem : ξ ∈ Metric.ball (0 : V) r := by simpa only [Metric.mem_ball, dist_zero_right] using hlt
    rw [hξ, indicator_of_notMem (show ξ ∉ (Metric.ball (0 : V) r)ᶜ from not_not_intro hmem)]
  have hlo : negativeBesselSnapshot s hs lo = cutoffL2 hB z :=
    negativeBesselSnapshot_fourier_restriction s hs hB u
  have hhi : negativeBesselSnapshot s hs hi = cutoffL2 hB.compl z :=
    negativeBesselSnapshot_fourier_restriction s hs hB.compl u
  have hLo := norm_negativeBesselSnapshot_rootParabolicForcePacket_contraction hs hq A hdet b hM D lo
  have hHi := norm_negativeBesselSnapshot_rootParabolicForcePacket hs hr hq' A hdet b hM D hi hfloor
  change ‖negativeBesselSnapshot s hs (T lo)‖ ≤ _ at hLo
  change ‖negativeBesselSnapshot s hs (T hi)‖ ≤ _ at hHi
  rw [hlo] at hLo
  rw [hhi] at hHi
  have hT : T u = T lo + T hi := by
    rw [← hsum]
    exact rootParabolicForcePacket_add q hq' A hdet b D lo hi
  change ‖negativeBesselSnapshot s hs (T u)‖ ≤ _
  rw [hT, negativeBesselSnapshot_add_force]
  refine (norm_add_le _ _).trans ((add_le_add hLo hHi).trans_eq ?_)
  ring

end NavierStokes
