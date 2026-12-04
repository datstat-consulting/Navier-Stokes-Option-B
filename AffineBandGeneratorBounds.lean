import AffineCompactBandSymbol
import AffineSobolevDriftWorkBound

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)

local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet

/-- A bounded Fourier symbol gives the same operator bound on packets
    supported in the prescribed band. -/
theorem norm_compactBand_symbol_le {K : Set V} (D : Packet →L[ℝ] Packet)
    (m : V → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ ξ ∈ K, ‖m ξ‖ ≤ C)
    (hD : ∀ u ∈ packetFourierBand K, ∀ᵐ ξ ∂vol,
      (𝓕 (D u) : Packet) ξ = m ξ • (𝓕 u : Packet) ξ)
    (u : Packet) (hu : u ∈ packetFourierBand K) :
    ‖D u‖ ≤ C * ‖u‖ := by
  have hfourier : ‖(𝓕 (D u) : Packet)‖ ≤ ‖(C : ℂ) • (𝓕 u : Packet)‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hD u hu, hu, Lp.coeFn_smul (C : ℂ) (𝓕 u : Packet)] with ξ hd hz hs
    change ‖(𝓕 (D u) : Packet) ξ‖ ≤ ‖((C : ℂ) • (𝓕 u : Packet)) ξ‖
    rw [hd, hs, Pi.smul_apply, norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hC]
    by_cases hξ : ξ ∈ K
    · exact mul_le_mul_of_nonneg_right (hm ξ hξ) (norm_nonneg _)
    · rw [hz hξ, norm_zero, mul_zero, mul_zero]
  simpa only [norm_smul, Complex.norm_real, Real.norm_of_nonneg hC, Lp.norm_fourier_eq] using hfourier

set_option maxHeartbeats 5000000 in
/-- The physical Bessel-coordinate drift is uniformly bounded by the
    supremum of its three real coefficients. -/
theorem norm_physicalBesselSchwartzDrift_le_of_bound
    (ρ : Fin 3 → 𝓢(V, ℝ)) {M : ℝ} (hM : 0 ≤ M)
    (hρ : ∀ i x, |ρ i x| ≤ M) (z : Packet) :
    ‖physicalBesselSchwartzDrift 1 le_rfl ρ z‖ ≤ (9 * (2 * Real.pi) * M) * ‖z‖ := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let D (i : Fin 3) : Packet →L[ℝ] Packet :=
    @physicalBesselDirectionalDerivative C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³) 1 le_rfl (e i)
  have hD (i : Fin 3) : ‖D i z‖ ≤ (3 * (2 * Real.pi)) * ‖z‖ := by
    have h := (@norm_physicalBesselDirectionalDerivative_le C³ _ _ _
      (IsScalarTower.restrictScalars ℝ ℂ C³) 1 le_rfl (e i))
    have hi : ‖e i‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one i
    have h' : ‖D i‖ ≤ 3 * (2 * Real.pi) := by simpa only [hi, mul_one] using h
    exact (D i).le_of_opNorm_le h' z
  have hterm (i : Fin 3) :
      ‖schwartzRealL2Multiplier (ρ i) (D i z)‖ ≤ (M * (3 * (2 * Real.pi))) * ‖z‖ := by
    calc
      _ ≤ M * ‖D i z‖ := norm_schwartzRealL2Multiplier_le_of_bound (ρ i) hM (hρ i) _
      _ ≤ M * ((3 * (2 * Real.pi)) * ‖z‖) := mul_le_mul_of_nonneg_left (hD i) hM
      _ = _ := by ring
  calc
    ‖physicalBesselSchwartzDrift 1 le_rfl ρ z‖ =
        ‖∑ i : Fin 3, schwartzRealL2Multiplier (ρ i) (D i z)‖ := by
      simp only [physicalBesselSchwartzDrift, schwartzRealL2Multiplier,
        ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply, D, e]
    _ ≤ ∑ i : Fin 3, ‖schwartzRealL2Multiplier (ρ i) (D i z)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 3, (M * (3 * (2 * Real.pi))) * ‖z‖ :=
      Finset.sum_le_sum fun i _ => hterm i
    _ = _ := by simp [nsmul_eq_mul]; ring

end NavierStokes
