import PeriodicTorus
import PeriodicPacketFrame

namespace NavierStokes

/-- Every torus label has a physical representative at its exact torus
    distance from the given chart center. -/
theorem exists_centered_torusPoint_lift (center : Space) (z : PacketTorus) :
    ∃ y : Space, torusPoint y = z ∧ ‖y - center‖ = ‖z - torusPoint center‖ := by
  obtain ⟨r, hr⟩ := isOpenQuotientMap_torusPoint.surjective z
  let y : Space := fun i => r i - (round (r i - center i) : ℝ)
  have hy (i : Fin 3) : torusPoint y i = z i := by
    change ((↑(r i - (round (r i - center i) : ℝ)) : UnitAddCircle)) = z i
    rw [AddCircle.coe_sub]
    have hRound : (↑(round (r i - center i) : ℝ) : UnitAddCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨round (r i - center i), by simp [zsmul_eq_mul]⟩
    rw [hRound, sub_zero]
    exact congrFun hr i
  have hCoord (i : Fin 3) : ‖(y - center) i‖ = ‖(z - torusPoint center) i‖ := by
    change |r i - (round (r i - center i) : ℝ) - center i| = ‖z i - torusPoint center i‖
    rw [show r i - (round (r i - center i) : ℝ) - center i =
      (r i - center i) - (round (r i - center i) : ℝ) by ring, ← UnitAddCircle.norm_eq]
    rw [AddCircle.coe_sub, show ((r i : ℝ) : UnitAddCircle) = z i from congrFun hr i]
    rfl
  refine ⟨y, funext hy, le_antisymm ?_ ?_⟩
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun i => (hCoord i).trans_le (norm_le_pi_norm _ i))
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun i => (hCoord i).symm.trans_le (norm_le_pi_norm _ i))

/-- A physical anchor chosen relative to the center of the actual chart. -/
noncomputable def centeredTorusPointLift (center : Space) (z : PacketTorus) : Space :=
  (exists_centered_torusPoint_lift center z).choose

theorem torusPoint_centeredTorusPointLift (center : Space) (z : PacketTorus) :
    torusPoint (centeredTorusPointLift center z) = z := (exists_centered_torusPoint_lift center z).choose_spec.1

theorem norm_centeredTorusPointLift_sub_center (center : Space) (z : PacketTorus) :
    ‖centeredTorusPointLift center z - center‖ = ‖z - torusPoint center‖ :=
  (exists_centered_torusPoint_lift center z).choose_spec.2

#print axioms exists_centered_torusPoint_lift
#print axioms torusPoint_centeredTorusPointLift
#print axioms norm_centeredTorusPointLift_sub_center

end NavierStokes
