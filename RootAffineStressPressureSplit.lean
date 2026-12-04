import AffineLerayPressureGradient

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Stress" => Lp ComplexPressureStress 2 vol
local notation "Packet" => Lp C³ 2 vol
local notation "Index" => Fin 3 × Fin 3
private noncomputable abbrev κ : ℂ := 2 * Real.pi * Complex.I

/-- Raise the covector index of a convection stress, column by column. -/
noncomputable def affineStressRaiseFirstIndex (M : C³ →L[ℂ] C³) :
    ComplexPressureStress →L[ℂ] ComplexPressureStress :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Index => ℂ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun k =>
      (EuclideanSpace.proj k.1).comp (M.comp (affineStressColumn k.2)))

theorem affineStressRaiseFirstIndex_apply (M : C³ →L[ℂ] C³)
    (S : ComplexPressureStress) (i j : Fin 3) :
    affineStressRaiseFirstIndex M S (i, j) = M (affineStressColumn j S) i := rfl

theorem affineStressRaiseFirstIndex_velocityPressureStress (M : C³ →L[ℂ] C³) (u v : C³) :
    affineStressRaiseFirstIndex M (velocityPressureStress u v) = velocityPressureStress (M u) v := by
  apply PiLp.ext
  rintro ⟨i, j⟩
  have hcol : affineStressColumn j (velocityPressureStress u v) = v j • u := by
    apply PiLp.ext
    intro k
    change u k * v j = v j * u k
    exact mul_comm _ _
  rw [affineStressRaiseFirstIndex_apply, hcol, map_smul]
  change v j * M u i = M u i * v j
  exact mul_comm _ _

/-- The pressure stress is the actual velocity stress with the covector
    velocity raised. In self-convection the advecting factor is already raised. -/
theorem ae_affineStressRaiseFirstIndex_eq_velocityPressureStressL1
    (M : C³ →L[ℂ] C³) (u v : Packet) (S : Stress)
    (hS : (velocityPressureStressL1 u v : V → ComplexPressureStress) =ᵐ[vol] (S : V → ComplexPressureStress)) :
    ((affineStressRaiseFirstIndex M).compLpL 2 vol S : V → ComplexPressureStress) =ᵐ[vol]
      (velocityPressureStressL1 (M.compLpL 2 vol u) v : V → ComplexPressureStress) := by
  filter_upwards [hS, coeFn_velocityPressureStressL1 u v,
    coeFn_velocityPressureStressL1 (M.compLpL 2 vol u) v,
    M.coeFn_compLpL (p := 2) (μ := vol) u,
    (affineStressRaiseFirstIndex M).coeFn_compLpL (p := 2) (μ := vol) S] with x hSx hL hR hM hLift
  change (affineStressRaiseFirstIndex M).compLpL 2 vol S x = affineStressRaiseFirstIndex M (S x) at hLift
  change M.compLpL 2 vol u x = M (u x) at hM
  rw [hLift, ← hSx, hL, hR, hM, affineStressRaiseFirstIndex_velocityPressureStress]

/-- The unprojected stress divergence symbol with the Fourier derivative factor. -/
noncomputable def rootStressDivergenceSymbol (ξ : V) (S : ComplexPressureStress) : C³ :=
  κ • ∑ j : Fin 3, (ξ j : ℂ) • affineStressColumn j S

private theorem inner_rootStressDivergenceSymbol (D : C³ ≃L[ℂ] C³) (ξ : V) (S : ComplexPressureStress) :
    let M := D.toContinuousLinearMap.adjoint.comp D.toContinuousLinearMap
    ⟪D (affineFrequencyCovector ξ), D (rootStressDivergenceSymbol ξ S)⟫_ℂ =
      κ * ∑ k : Index, (↑(ξ k.1 * ξ k.2) : ℂ) * affineStressRaiseFirstIndex M S k := by
  intro M
  have hmove (z : C³) : ⟪D (affineFrequencyCovector ξ), D z⟫_ℂ =
      ⟪affineFrequencyCovector ξ, M z⟫_ℂ :=
    (D.toContinuousLinearMap.adjoint_inner_right (affineFrequencyCovector ξ) (D z)).symm
  rw [hmove, rootStressDivergenceSymbol, map_smul, inner_smul_right, map_sum, inner_sum]
  congr 1
  simp only [map_smul, inner_smul_right]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [PiLp.inner_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [affineStressRaiseFirstIndex_apply, RCLike.inner_apply']
  change (ξ j : ℂ) * ((starRingEnd ℂ) (ξ i : ℂ) * M (affineStressColumn j S) i) =
    (↑(ξ i * ξ j) : ℂ) * M (affineStressColumn j S) i
  rw [Complex.conj_ofReal, Complex.ofReal_mul]
  ring

/-- The scalar `L²` pressure cancels exactly the complementary Leray
    component of the actual convection divergence. The equality is a.e.
    in frequency, with no positive frequency floor. -/
theorem ae_affineStressDivergence_add_pressure_eq_projected
    (D : C³ ≃L[ℂ] C³) (A : V →L[ℝ] V) {c : ℝ} (hc : 0 < c)
    (hA : ∀ ξ, c * ‖ξ‖ ^ 2 ≤ ‖A ξ‖ ^ 2)
    (hNorm : ∀ ξ, ‖D (affineFrequencyCovector ξ)‖ = ‖A ξ‖) (S : Stress) :
    let M := D.toContinuousLinearMap.adjoint.comp D.toContinuousLinearMap
    let p := affinePressureL2 A hc hA ((affineStressRaiseFirstIndex M).compLpL 2 vol S)
    ∀ᵐ ξ ∂vol, rootStressDivergenceSymbol ξ ((𝓕 S : Stress) ξ) +
      (κ * (𝓕 p : Lp ℂ 2 vol) ξ) • affineFrequencyCovector ξ =
      affineBesselLeraySymbol D ξ (rootStressDivergenceSymbol ξ ((𝓕 S : Stress) ξ)) := by
  intro M p
  let E := affineStressRaiseFirstIndex M
  have hp := affinePressureL2_fourier_poisson A hc hA (E.compLpL 2 vol S)
  have hF : (𝓕 (E.compLpL 2 vol S) : Stress) = E.compLpL 2 vol (𝓕 S : Stress) :=
    fourier_compLpL E S
  rw [hF] at hp
  have hne : ∀ᵐ ξ ∂vol, ξ ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not, setOf_eq_eq_singleton] using measure_singleton (0 : V)
  filter_upwards [hp, E.coeFn_compLpL (p := 2) (μ := vol) (𝓕 S : Stress), hne] with ξ hpx hEx hξ
  change (↑(‖A ξ‖ ^ 2) : ℂ) * (𝓕 p : Lp ℂ 2 vol) ξ =
    -(∑ k : Index, (↑(ξ k.1 * ξ k.2) : ℂ) * E.compLpL 2 vol (𝓕 S : Stress) ξ k) at hpx
  rw [hEx] at hpx
  have hpos : 0 < ‖A ξ‖ ^ 2 := (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hξ))).trans_le (hA ξ)
  have hnz : (↑(‖A ξ‖ ^ 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hpdiv : (𝓕 p : Lp ℂ 2 vol) ξ =
      -(∑ k : Index, (↑(ξ k.1 * ξ k.2) : ℂ) * E ((𝓕 S : Stress) ξ) k) /
        (↑(‖A ξ‖ ^ 2) : ℂ) := (eq_div_iff hnz).mpr (by simpa only [mul_comm] using hpx)
  rw [affineBesselLeraySymbol_apply, inner_rootStressDivergenceSymbol, hNorm, hpdiv, sub_eq_add_neg, ← neg_smul]
  congr 1
  congr 1
  ring

end NavierStokes
