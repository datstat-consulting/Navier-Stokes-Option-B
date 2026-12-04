import PeriodicAffineCutoffMovingCoreCell
import PeriodicAffineOwnedReceiverCaps

open MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxHeartbeats 1800000 in
/-- A root cutoff of radius proportional to the scale has fixed physical
    width. It fits in the moving centered cell and the pressure test for
    the actual Leray receiver has a derivative cap of order scale⁻¹. -/
theorem exists_cellWidthCutoffProjectedAdjoint_cap
    {χ : Space → ℝ} (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ)
    {E : ℝ} (hE : 0 ≤ E) :
    ∃ C ≥ (1 : ℝ), ∃ B ≥ (0 : ℝ), ∀ a ≥ C,
      let cut := scaledCutoff (a / C) χ
      ContDiff ℝ 1 cut ∧ HasCompactSupport cut ∧
      (∀ {J : Set ℝ} (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space),
        (∀ t ∈ J, ‖(F t).toContinuousLinearMap‖ ≤ E) →
        ∀ t ∈ J, tsupport cut ⊆ affinePosition a (center t) (F t) ⁻¹'
          {x : Space | ∀ i, x i ∈ Ioc (center t i - 1 / 2) (center t i - 1 / 2 + 1)}) ∧
      (∀ (z : AffinePacketVectorL2) (Φ : V → C³), Continuous Φ →
        Φ =ᵐ[(volume : Measure V)] (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) z : V → C³) →
        let Ψ (x : Space) := complexPacketRealVelocity (Φ (chart.symm x))
        Real.sqrt (∫ x, |fderiv ℝ cut x (Ψ x)| ^ 2) ≤ (B / a) * ‖z‖) := by
  obtain ⟨b, hb⟩ := hχc.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨D, hD, hCap⟩ := exists_cutoffProjectedAdjoint_scaled_derivative_cap hχ hχc
  let R := max 0 b
  let C := 1 + 2 * (E * R)
  have hR : 0 ≤ R := le_max_left _ _
  have hC : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  refine ⟨C, hC, D * C, mul_nonneg hD hC₀.le, ?_⟩
  intro a ha cut
  have ha₀ : 0 < a := hC₀.trans_le ha
  let r := a / C
  have hr : 0 < r := div_pos ha₀ hC₀
  let Q : Space →L[ℝ] Space := r⁻¹ • ContinuousLinearMap.id ℝ Space
  have hCut : ContDiff ℝ 1 cut := hχ.comp Q.contDiff
  refine ⟨hCut, hasCompactSupport_scaledCutoff hχc hr, ?_, ?_⟩
  · intro J F center hFrame
    have hSupp : tsupport cut ⊆ Q ⁻¹' tsupport χ := by
      apply closure_minimal _ ((isClosed_tsupport χ).preimage Q.continuous)
      intro x hx
      exact subset_tsupport χ (show χ (Q x) ≠ 0 from hx)
    have hSize : 2 * ((E * R) * r) < a := by
      have hlt : 2 * (E * R) * r < C * r :=
        mul_lt_mul_of_pos_right (by dsimp only [C]; linarith) hr
      have hCr : C * r = a := by dsimp only [r]; field_simp [hC₀.ne']
      rwa [← mul_assoc, ← hCr]
    refine moving_affineCore_fits_centered_cells ha₀ hSize F center ?_
    intro t ht x hx
    have hQ : ‖Q x‖ ≤ R := (hb (Q x) (hSupp hx)).trans (le_max_right _ _)
    have hX : ‖x‖ ≤ r * R := by
      have hEq : r • Q x = x := by
        change r • (r⁻¹ • x) = x
        rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      have hp := mul_le_mul_of_nonneg_left hQ hr.le
      calc
        ‖x‖ = ‖r • Q x‖ := congrArg norm hEq.symm
        _ = r * ‖Q x‖ := by rw [norm_smul, Real.norm_of_nonneg hr.le]
        _ ≤ _ := hp
    calc
      ‖F t x‖ ≤ ‖(F t).toContinuousLinearMap‖ * ‖x‖ := (F t).toContinuousLinearMap.le_opNorm x
      _ ≤ E * (r * R) := mul_le_mul (hFrame t ht) hX (norm_nonneg _) hE
      _ = (E * R) * r := by ring
  · intro z Φ hΦ hRep Ψ
    refine (hCap hr z Φ hΦ hRep).trans_eq ?_
    rw [show D / r = D * C / a by dsimp only [r]; field_simp [ha₀.ne', hC₀.ne']]

#print axioms exists_cellWidthCutoffProjectedAdjoint_cap

end NavierStokes
