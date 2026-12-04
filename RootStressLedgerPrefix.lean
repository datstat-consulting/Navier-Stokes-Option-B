import AffineBesselDirection
import AffineCoreQuadraticResidual

open Filter MeasureTheory Set
open scoped ENNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
local notation "Stress" => Lp ComplexPressureStress 2 vol

private theorem rootStressLedger_step
    (D : C³ ≃L[ℂ] C³) (M : C³ →L[ℂ] C³) (w W du dU linear linearU : Packet) :
    let J := negativeBesselSnapshot (F := C³) 3 (by norm_num)
    let B := affineBesselConvectionL1 D M
    let δ := W - w
    (J dU - J linearU + B W W) - (J du - J linear + B w w) =
      J (dU - du) - J (linearU - linear) + B w δ + B δ w + B δ δ := by
  intro J B δ
  let Q := @negativeBesselSnapshotCLM C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ _) 3 (by norm_num)
  have hC : B W W = B w w + B w δ + B δ w + B δ δ := by
    have hW : W = w + δ := by dsimp only [δ]; abel
    conv_lhs => rw [hW]
    dsimp only [B]
    simp only [affineBesselConvectionL1_add_left, affineBesselConvectionL1_add_right]
    abel
  change (Q dU - Q linearU + B W W) - (Q du - Q linear + B w w) =
    Q (dU - du) - Q (linearU - linear) + B w δ + B δ w + B δ δ
  rw [hC, map_sub, map_sub]
  abel

private theorem advancingBoundary_prefix {E : Type*} [AddCommGroup E]
    (momentum boundary row : ℕ → E) (start : E) (N : ℕ)
    (hStart : momentum 0 = start + boundary 0)
    (hStep : ∀ j < N, momentum (j + 1) - momentum j = row j + (boundary (j + 1) - boundary j)) :
    momentum N = start + (∑ j ∈ Finset.range N, row j) + boundary N := by
  have hPrefix (k : ℕ) (hk : k ≤ N) :
      momentum k = start + (∑ j ∈ Finset.range k, row j) + boundary k := by
    induction k with
    | zero => simpa only [Finset.range_zero, Finset.sum_empty, add_zero] using hStart
    | succ k ih =>
      have hprev := ih ((Nat.le_succ k).trans hk)
      have hNext : momentum (k + 1) = momentum k + (row k + (boundary (k + 1) - boundary k)) :=
        ((sub_eq_iff_eq_add.mp (hStep k hk))).trans (add_comm _ _)
      rw [hNext, hprev, Finset.sum_range_succ]
      abel
  exact hPrefix N le_rfl

set_option maxHeartbeats 1250000 in
/-- Telescope the actual weak momenta of the successive retained stress
    slices. The signed mixed terms use the actual differences of the
    velocities, their time derivatives and their linear packets. The
    advancing boundary occurs only at the final prefix. -/
theorem rootStressLedger_prefix_of_advancing_boundary
    (F : Space ≃L[ℝ] Space) (w du linear : ℕ → Packet) (S : ℕ → Stress)
    (start : Packet) (boundary row : ℕ → Packet) (N : ℕ) :
    let D := affineFrameInverseTranspose F
    let M := D.toContinuousLinearMap.adjoint.comp D.toContinuousLinearMap
    let B := affineBesselConvectionL1 D M
    let J := negativeBesselSnapshot (F := C³) 3 (by norm_num)
    let momentum (j : ℕ) := J (du j) - J (linear j) + affineBesselStressDivergence D 3 (by norm_num) (S j)
    let δ (j : ℕ) := w (j + 1) - w j
    (∀ j ≤ N, (velocityPressureStressL1 (w j) (M.compLpL 2 vol (w j)) : V → ComplexPressureStress)
      =ᵐ[vol] (S j : V → ComplexPressureStress)) →
    momentum 0 = start + boundary 0 →
    (∀ j < N, J (du (j + 1) - du j) - J (linear (j + 1) - linear j) +
      B (w j) (δ j) + B (δ j) (w j) + B (δ j) (δ j) = row j + (boundary (j + 1) - boundary j)) →
    momentum N = start + (∑ j ∈ Finset.range N, row j) + boundary N := by
  intro D M B J momentum δ hStress hStart hStep
  have hC (j : ℕ) (hj : j ≤ N) : momentum j = J (du j) - J (linear j) + B (w j) (w j) := by
    let stress₁ : Lp ComplexPressureStress 1 vol := velocityPressureStressL1 (w j) (M.compLpL 2 vol (w j))
    have hRep : (stress₁ : V → ComplexPressureStress) =ᵐ[vol] (S j : V → ComplexPressureStress) := hStress j hj
    have hMatch : affineBesselStressDivergence D 3 (by norm_num) (S j) = affineBesselStressDivergenceL1 D stress₁ :=
      (affineBesselStressDivergenceL1_eq_of_ae D stress₁ (S j) hRep).symm
    unfold momentum B affineBesselConvectionL1
    rw [hMatch]
  have hDifference (j : ℕ) (hj : j < N) :
      momentum (j + 1) - momentum j = row j + (boundary (j + 1) - boundary j) := by
    have hParts := congrArg₂ (fun before after : Packet => after - before) (hC j hj.le) (hC (j + 1) hj)
    have hResidual := rootStressLedger_step D M (w j) (w (j + 1)) (du j) (du (j + 1)) (linear j) (linear (j + 1))
    exact hParts.trans (hResidual.trans (hStep j hj))
  exact @advancingBoundary_prefix Packet _ momentum boundary row start N hStart hDifference

end NavierStokes
