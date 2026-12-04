import AffineBandGeneratorBounds

open Filter MeasureTheory
open scoped ENNReal SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)

local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet

/-- Coefficients dominated by a nonnegative weight act on the actual
    weighted physical packet with the same bound. -/
theorem norm_schwartzRealL2Multiplier_le_of_weight
    (a : 𝓢(V, ℝ)) {B : ℝ} (hB : 0 ≤ B) (W : V → ℝ) (hW : ∀ x, 0 ≤ W x)
    (ha : ∀ x, |a x| ≤ B * W x) (v : Packet)
    (hv : MemLp (fun x => W x • v x) 2 vol) :
    ‖schwartzRealL2Multiplier a v‖ ≤ B * ‖hv.toLp (fun x => W x • v x)‖ := by
  let vW := hv.toLp (fun x => W x • v x)
  have h : ‖schwartzRealL2Multiplier a v‖ ≤ ‖(B : ℂ) • vW‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [coeFn_schwartzRealL2Multiplier a v, Lp.coeFn_smul (B : ℂ) vW,
      hv.coeFn_toLp] with x h₁ h₂ h₃
    have hreal (r : ℝ) (z : C³) : r • z = (r : ℂ) • z := by
      apply PiLp.ext
      intro j
      change r • z j = (r : ℂ) * z j
      exact Complex.real_smul
    change vW x = W x • v x at h₃
    rw [h₁, h₂, Pi.smul_apply, h₃, hreal (a x) (v x), hreal (W x) (v x),
      norm_smul, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg hB, Real.norm_of_nonneg (hW x), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ha x) (norm_nonneg _)
  simpa only [vW, norm_smul, Complex.norm_real, Real.norm_of_nonneg hB] using h

/-- The physical partial derivative read from the order-one Fourier
    Sobolev coordinate. -/
noncomputable def physicalBesselPartialDerivative (i : Fin 3) : Packet →L[ℝ] Packet :=
  @physicalBesselDirectionalDerivative C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³)
    1 le_rfl (EuclideanSpace.basisFun (Fin 3) ℝ i)

set_option maxHeartbeats 1600000 in
/-- The drift and divergence readouts are bounded by the weighted
    derivatives and weighted physical packet. -/
theorem norm_weightedSchwartzDrift_readout_le
    (ρ : Fin 3 → 𝓢(V, ℝ)) {H B : ℝ} (hH : 0 ≤ H) (hB : 0 ≤ B)
    (W : V → ℝ) (hW : ∀ x, 0 ≤ W x)
    (hρ : ∀ i x, |ρ i x| ≤ H * W x)
    (hdiv : ∀ x, |schwartzDriftDivergence ρ x| ≤ B * W x)
    (w z : Packet) (hw : MemLp (fun x => W x • w x) 2 vol)
    (hD : ∀ i, MemLp (fun x => W x • physicalBesselPartialDerivative i z x) 2 vol) :
    ‖physicalBesselSchwartzDrift 1 le_rfl ρ z‖ + ‖schwartzRealL2Multiplier (schwartzDriftDivergence ρ) w‖ ≤
      (∑ i : Fin 3, H * ‖(hD i).toLp (fun x => W x • physicalBesselPartialDerivative i z x)‖) +
        B * ‖hw.toLp (fun x => W x • w x)‖ := by
  let d (i : Fin 3) := physicalBesselPartialDerivative i z
  have hTerm (i : Fin 3) :
      ‖schwartzRealL2Multiplier (ρ i) (d i)‖ ≤ H * ‖(hD i).toLp (fun x => W x • d i x)‖ :=
    norm_schwartzRealL2Multiplier_le_of_weight (ρ i) hH W hW (hρ i) (d i) (hD i)
  have hDrift : ‖physicalBesselSchwartzDrift 1 le_rfl ρ z‖ ≤
      ∑ i : Fin 3, H * ‖(hD i).toLp (fun x => W x • d i x)‖ := by
    calc
      _ = ‖∑ i : Fin 3, schwartzRealL2Multiplier (ρ i) (d i)‖ := by
        simp only [physicalBesselSchwartzDrift, schwartzRealL2Multiplier, ContinuousLinearMap.sum_apply,
          ContinuousLinearMap.comp_apply, physicalBesselPartialDerivative, d]
      _ ≤ ∑ i : Fin 3, ‖schwartzRealL2Multiplier (ρ i) (d i)‖ := norm_sum_le _ _
      _ ≤ _ := Finset.sum_le_sum fun i _ => hTerm i
  exact add_le_add hDrift
    (norm_schwartzRealL2Multiplier_le_of_weight (schwartzDriftDivergence ρ) hB W hW hdiv w hw)

#print axioms norm_schwartzRealL2Multiplier_le_of_weight
#print axioms norm_weightedSchwartzDrift_readout_le

end NavierStokes
