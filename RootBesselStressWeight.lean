import AffineBesselLeray

open Filter MeasureTheory
open scoped ENNReal FourierTransform

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "L²" F:max => Lp F 2 vol

private theorem ae_stressWeight_sum (S : Finset (Fin 3)) (f : Fin 3 → L² C³) :
    ((∑ i ∈ S, f i : L² C³) : V → C³) =ᵐ[vol] fun ξ => ∑ i ∈ S, f i ξ := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Lp.coeFn_zero (μ := vol) (p := 2) (E := C³))
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [ih, Lp.coeFn_add (f i) (∑ j ∈ S, f j)] with ξ hξ hsum
    simpa only [Finset.sum_insert hi, Pi.add_apply, hξ] using hsum

/-- Reweight the same Leray-projected divergence frequency by frequency
    when comparing two negative Bessel coordinates. -/
theorem ae_affineBesselStressDivergence_reweight
    (G : C³ ≃L[ℂ] C³) {σ τ : ℝ} (hσ : 1 ≤ σ) (hτ : 1 ≤ τ)
    (S : L² ComplexPressureStress) :
    (affineBesselStressDivergence G σ hσ S : V → C³) =ᵐ[vol]
      fun ξ => (annularSobolevWeight (τ - σ) ξ : ℂ) • affineBesselStressDivergence G τ hτ S ξ := by
  let q (i : Fin 3) := (affineStressColumn i).compLpL 2 vol S
  let d (a : ℝ) (ha : 1 ≤ a) (i : Fin 3) :=
    @besselFluxDerivative C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³) a ha i (q i)
  have hterms (a : ℝ) (ha : 1 ≤ a) :
      ∀ᵐ ξ ∂vol, ∀ i, d a ha i ξ =
        ((annularSobolevWeight (-a) ξ : ℂ) * besselPartialDerivativeSymbol i ξ) • (𝓕 (q i) : L² C³) ξ :=
    ae_all_iff.mpr fun i =>
      @coeFn_besselFluxDerivative C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³) a ha i (q i)
  rw [affineBesselStressDivergence_eq_sum, affineBesselStressDivergence_eq_sum]
  change (affineBesselLerayCoordinate G (∑ i, d σ hσ i) : V → C³) =ᵐ[vol]
    fun ξ => (annularSobolevWeight (τ - σ) ξ : ℂ) • affineBesselLerayCoordinate G (∑ i, d τ hτ i) ξ
  filter_upwards [coeFn_affineBesselLerayCoordinate G (∑ i, d σ hσ i),
    coeFn_affineBesselLerayCoordinate G (∑ i, d τ hτ i),
    ae_stressWeight_sum Finset.univ (d σ hσ), ae_stressWeight_sum Finset.univ (d τ hτ),
    hterms σ hσ, hterms τ hτ] with ξ h1 h2 h3 h4 h5 h6
  rw [h1, h2, h3, h4, ← map_smul, Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [h5 i, h6 i, smul_smul, ← mul_assoc]
  change _ = (↑(annularSobolevWeight (τ - σ) ξ) * ↑(annularSobolevWeight (-τ) ξ) *
    besselPartialDerivativeSymbol i ξ) • (𝓕 (q i) : L² C³) ξ
  rw [← Complex.ofReal_mul, ← annularSobolevWeight_add, show τ - σ + -τ = -σ by ring]

end NavierStokes
