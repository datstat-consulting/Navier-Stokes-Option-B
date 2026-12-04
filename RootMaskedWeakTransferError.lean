import LacunaryWeakLimit
import RootMaskedMomentumLedger

open MeasureTheory Filter
open scoped ENNReal Topology

namespace NavierStokes

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

local notation "Field" => Lp Space 2 μ

private theorem maskedMomentumResidualIncrement_sub_split
    (linear : Field →L[ℝ] ℝ) (B : Field →+ (Field →+ ℝ)) (w z w' z' : Field) :
    maskedMomentumResidualIncrement linear.toAddMonoidHom B w z -
      maskedMomentumResidualIncrement linear.toAddMonoidHom B w' z' =
      linear (z - z') + B (w - w') z + B w' (z - z') +
        B (z - z') w + B z' (w - w') + B (z - z') z + B z' (z - z') := by
  change (linear z + B w z + B z w + B z z) -
    (linear z' + B w' z' + B z' w' + B z' z') = _
  simp only [map_sub, AddMonoidHom.sub_apply]
  abel

/-- Compare the signed root mask change and a transported child change
    in a fixed weak momentum test after expressing both on its cylinder. -/
theorem abs_maskedMomentumResidualIncrement_sub_le
    (linear : Field →L[ℝ] ℝ) (b : X → Fin 3 → Fin 3 → ℝ)
    (hb : ∀ i j, AEStronglyMeasurable (fun t => b t i j) μ)
    {C : ℝ} (hC : 0 ≤ C) (hcap : ∀ i j, ∀ᵐ t ∂μ, |b t i j| ≤ C)
    (w z w' z' : Field) :
    let B := localConvectionAddHom b hb hcap
    |maskedMomentumResidualIncrement linear.toAddMonoidHom B w z -
      maskedMomentumResidualIncrement linear.toAddMonoidHom B w' z'| ≤
      ‖linear‖ * ‖z - z'‖ +
        (9 * C) * ((‖z‖ + ‖z'‖) * ‖w - w'‖ +
          (‖w‖ + ‖w'‖ + ‖z‖ + ‖z'‖) * ‖z - z'‖) := by
  intro B
  have hbnd (u v : Field) : |B u v| ≤ (9 * C) * ‖u‖ * ‖v‖ :=
    abs_localConvectionAddHom_le b hb hC hcap u v
  have hlin : |linear (z - z')| ≤ ‖linear‖ * ‖z - z'‖ := by
    simpa only [Real.norm_eq_abs] using linear.le_opNorm (z - z')
  rw [maskedMomentumResidualIncrement_sub_split]
  calc
    _ ≤ |linear (z - z')| + |B (w - w') z| + |B w' (z - z')| +
        |B (z - z') w| + |B z' (w - w')| + |B (z - z') z| + |B z' (z - z')| := by
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      exact abs_add_le _ _
    _ ≤ ‖linear‖ * ‖z - z'‖ + (9 * C) * ‖w - w'‖ * ‖z‖ +
        (9 * C) * ‖w'‖ * ‖z - z'‖ + (9 * C) * ‖z - z'‖ * ‖w‖ +
        (9 * C) * ‖z'‖ * ‖w - w'‖ + (9 * C) * ‖z - z'‖ * ‖z‖ +
        (9 * C) * ‖z'‖ * ‖z - z'‖ := by
      exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
        (add_le_add hlin (hbnd _ _)) (hbnd _ _)) (hbnd _ _)) (hbnd _ _)) (hbnd _ _)) (hbnd _ _)
    _ = _ := by ring

/-- A signed update of the root velocity has small weak residual when
    the actual added-mask velocity is small on the cylinder. -/
theorem abs_maskedMomentumResidualIncrement_le
    (linear : Field →L[ℝ] ℝ) (b : X → Fin 3 → Fin 3 → ℝ)
    (hb : ∀ i j, AEStronglyMeasurable (fun t => b t i j) μ)
    {C : ℝ} (hC : 0 ≤ C) (hcap : ∀ i j, ∀ᵐ t ∂μ, |b t i j| ≤ C)
    (w z : Field) :
    |maskedMomentumResidualIncrement linear.toAddMonoidHom (localConvectionAddHom b hb hcap) w z| ≤
      (‖linear‖ + (9 * C) * (2 * ‖w‖ + ‖z‖)) * ‖z‖ := by
  have h := abs_maskedMomentumResidualIncrement_sub_le linear b hb hC hcap w z w 0
  have hz : maskedMomentumResidualIncrement linear.toAddMonoidHom (localConvectionAddHom b hb hcap) w 0 = 0 := by
    simp [maskedMomentumResidualIncrement]
  dsimp only at h
  simp only [hz, sub_zero, sub_self, norm_zero, mul_zero, zero_add, add_zero] at h
  exact h.trans_eq (by ring)

end NavierStokes
