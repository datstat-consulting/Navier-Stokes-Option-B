import PeriodicCollarParentNormalizedFourierDerivatives

open Set

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxHeartbeats 4000000 in
/-- Compact support in each retained input shell leaves a fixed gap at
    chart frequency zero after the affine change of coordinates. -/
theorem exists_periodicCollarParentNormalizedContinuumFourierProfile_eq_zero_near_origin
    {lo E : ℝ} (hlo : 0 < lo) (hE : 0 ≤ E) :
    ∃ δ > (0 : ℝ), ∀ {scale : ℝ}, 0 < scale → ∀ (F : Space ≃L[ℝ] Space),
      ‖F.symm.toContinuousLinearMap‖ ≤ E → ∀ (H : Finset GridPhase),
      (∀ z ∈ H, lo * scale ≤ periodicDyadicScale z.1) →
      ∀ (center : Space) (a : OwnershipInputPacketIndex → ℂ) (i : Fin 3) (ξ : V), ‖ξ‖ ≤ δ →
      periodicCollarParentNormalizedContinuumFourierProfile scale F center H a i ξ = 0 := by
  let A := ‖spatialTranspose‖ * E / lo
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  let δ := (1 + 4 * (2 * Real.pi) * A)⁻¹
  have hDen : 0 < 1 + 4 * (2 * Real.pi) * A := by positivity
  refine ⟨δ, inv_pos.mpr hDen, ?_⟩
  intro scale hscale F hF H hH center a i ξ hξ
  have hChart : ‖chart ξ‖ ≤ ‖ξ‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro l
    change ‖ξ l‖ ≤ ‖ξ‖
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.single_le_sum (fun k _ => sq_nonneg ‖ξ k‖) (Finset.mem_univ l)
  unfold periodicCollarParentNormalizedContinuumFourierProfile
  rw [Finset.sum_eq_zero, mul_zero]
  intro z hz
  apply Finset.sum_eq_zero
  intro j _
  let R := periodicDyadicScale z.1
  let y := terminalAtomNormalizedFrequency scale F z ξ
  let q : Space := fun l => (z.2.2 l : ℝ) / R
  have hR : 0 < R := periodicDyadicScale_pos z.1
  have hRatio : scale / R ≤ lo⁻¹ := by
    rw [le_inv_comm₀ (div_pos hscale hR) hlo, inv_div]
    exact (le_div_iff₀ hscale).mpr (hH z hz)
  have hTrans : ‖spatialTranspose F.symm.toContinuousLinearMap‖ ≤ ‖spatialTranspose‖ * E :=
    (spatialTranspose.le_opNorm _).trans (mul_le_mul_of_nonneg_left hF (norm_nonneg _))
  have hy : ‖y‖ ≤ A * δ := by
    change ‖(scale / R) • spatialTranspose F.symm.toContinuousLinearMap (chart ξ)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hscale.le hR.le)]
    calc
      _ ≤ (scale / R) * (‖spatialTranspose F.symm.toContinuousLinearMap‖ * ‖chart ξ‖) :=
        mul_le_mul_of_nonneg_left ((spatialTranspose F.symm.toContinuousLinearMap).le_opNorm _) (by positivity)
      _ ≤ lo⁻¹ * ((‖spatialTranspose‖ * E) * δ) := mul_le_mul hRatio
        (mul_le_mul hTrans (hChart.trans hξ) (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
      _ = _ := by dsimp only [A]; ring
  have hQuarter : (2 * Real.pi) * ‖y‖ ≤ 1 / 4 := by
    refine (mul_le_mul_of_nonneg_left hy (by positivity)).trans ?_
    dsimp only [δ]
    rw [← div_eq_mul_inv (A), ← mul_div_assoc]
    exact (div_le_iff₀ hDen).mpr (by ring_nf; norm_num)
  have hSq : (2 * Real.pi) ^ 2 * (∑ l : Fin 3, (y l) ^ 2) ≤ 1 := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _l : Fin 3, (1 / 4 : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun l _ => ?_
        rw [← mul_pow, ← sq_abs]
        apply pow_le_pow_left₀ (abs_nonneg _) _ _
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm y l) (by positivity)).trans hQuarter
      _ ≤ _ := by norm_num
  have hZero := terminalGradientGaussianProfile_eq_zero_of_sq_outside i j q (Or.inl hSq)
  dsimp only [q, R, y] at hZero
  simp only [terminalCenteredAtomFourierProfile, terminalCenteredGradientGaussianProfile, hZero,
    Complex.ofReal_zero, zero_mul, smul_zero, mul_zero]

private theorem sum_mul_terminalCenteredAtomFourierProfile_eq_zero
    (z : GridPhase) (anchor center : Space) (j : Fin 3) (y : Space) :
    (∑ i : Fin 3, (y i : ℂ) * terminalCenteredAtomFourierProfile z anchor center i j y) = 0 := by
  let R := periodicDyadicScale z.1
  let q : Space := fun l => (z.2.2 l : ℝ) / R
  let A : ℂ := (periodicConvectionGridAmplitude z.1 * R / periodicGaussianNormalization R : ℝ)
  let φ := terminalCenteredFrequencyPhase (R • (anchor - center)) y
  calc
    _ = (A * φ) * (↑(∑ i : Fin 3, y i * terminalGradientGaussianProfile i j q y) : ℂ) := by
      push_cast
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        change _ * (A * ((terminalGradientGaussianProfile i j q y : ℂ) * φ)) = _
        ring
    _ = _ := by rw [sum_mul_terminalGradientGaussianProfile_eq_zero, Complex.ofReal_zero, mul_zero]

set_option maxHeartbeats 4000000 in
/-- Before applying the inverse frame to the velocity components, the
    chart Fourier profile is transverse to the corresponding physical
    covector. The centered phases leave the vanishing sum exact. -/
theorem sum_mul_periodicCollarParentNormalizedContinuumFourierProfile_eq_zero
    (scale : ℝ) (F : Space ≃L[ℝ] Space) (center : Space)
    (H : Finset GridPhase) (a : OwnershipInputPacketIndex → ℂ) (ξ : V) (hscale : 0 < scale) :
    let η := spatialTranspose F.symm.toContinuousLinearMap (chart ξ)
    (∑ i : Fin 3, (η i : ℂ) * periodicCollarParentNormalizedContinuumFourierProfile scale F center H a i ξ) = 0 := by
  intro η
  let A : ℂ := (scale * Real.sqrt scale : ℝ)
  let t (z : GridPhase) := terminalAtomNormalizedFrequency scale F z ξ
  let P (z : GridPhase) (i j : Fin 3) := terminalCenteredAtomFourierProfile z
    (centeredTorusPointLift center (periodicPacketGridPoint z.2.1)) center i j (t z)
  have hAux (z : GridPhase) (j : Fin 3) : ∑ i : Fin 3, (η i : ℂ) * P z i j = 0 := by
    have hEq (i : Fin 3) : (η i : ℂ) = ((periodicDyadicScale z.1 / scale : ℝ) : ℂ) * (t z i : ℂ) := by
      have hR := periodicDyadicScale_pos z.1
      rw [← Complex.ofReal_mul]
      apply congrArg (fun w : ℝ => (w : ℂ))
      change η i = (periodicDyadicScale z.1 / scale) * ((scale / periodicDyadicScale z.1) * η i)
      field_simp [hscale.ne', hR.ne']
    simp_rw [hEq, mul_assoc, ← Finset.mul_sum]
    rw [show (∑ i : Fin 3, (t z i : ℂ) * P z i j) = 0 from
      sum_mul_terminalCenteredAtomFourierProfile_eq_zero z _ center j (t z), mul_zero]
  change ∑ i : Fin 3, (η i : ℂ) * (A * ∑ z ∈ H, ∑ j : Fin 3, a (Sum.inr z, j) * P z i j) = 0
  rw [show (∑ i : Fin 3, (η i : ℂ) * (A * ∑ z ∈ H, ∑ j : Fin 3, a (Sum.inr z, j) * P z i j)) =
      A * ∑ z ∈ H, ∑ j : Fin 3, a (Sum.inr z, j) * (∑ i : Fin 3, (η i : ℂ) * P z i j) from ?_]
  · simp only [hAux, mul_zero, Finset.sum_const_zero]
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

#print axioms exists_periodicCollarParentNormalizedContinuumFourierProfile_eq_zero_near_origin
#print axioms sum_mul_periodicCollarParentNormalizedContinuumFourierProfile_eq_zero

end NavierStokes
