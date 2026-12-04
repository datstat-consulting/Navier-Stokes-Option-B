import AffineSobolevDriftWorkBound
import AffineCutoffDriftDivergence

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxHeartbeats 5000000 in
/-- Cutting off a divergence-free drift costs at most the drift amplitude
    times the cutoff-gradient bound in the packet energy balance. -/
theorem cutoffDivergenceFreeDrift_energy_work_bound
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (ρ : V → V) (hρ : ContDiff ℝ ∞ ρ)
    (hdiv : ∀ x, ∑ i : Fin 3,
      fderiv ℝ (fun y => ρ y i) x (EuclideanSpace.basisFun (Fin 3) ℝ i) = 0)
    {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hχ₁ : ∀ x, |χ x| ≤ 1)
    (hχ' : ∀ i : Fin 3, ∀ x, |fderiv ℝ χ x (EuclideanSpace.basisFun (Fin 3) ℝ i)| ≤ K)
    (hρ₀ : ∀ x ∈ tsupport χ, ∀ i : Fin 3, |ρ x i| ≤ M)
    {u z : Packet} (hz : RepresentsFourierSobolev 1 u z) :
    let q := schwartzCutoffDrift χ hχ hc ρ hρ
    |⟪u, physicalBesselSchwartzDrift 1 le_rfl q z⟫_ℝ| ≤ (3 * (M * K) / 2) * ‖u‖ ^ 2 := by
  intro q
  have hq (i : Fin 3) (x : V) : |q i x| ≤ M := by
    change |χ x * ρ x i| ≤ M
    rw [abs_mul]
    by_cases hx : x ∈ tsupport χ
    · exact (mul_le_of_le_one_left (abs_nonneg _) (hχ₁ x)).trans (hρ₀ x hx i)
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero, zero_mul]
      exact hM
  have hqdiv (x : V) : |schwartzDriftDivergence q x| ≤ 3 * (M * K) := by
    rw [schwartzCutoffDrift_divergence_of_divergence_free χ hχ hc ρ hρ hdiv x]
    calc
      _ ≤ ∑ i : Fin 3, |ρ x i * fderiv ℝ χ x (EuclideanSpace.basisFun (Fin 3) ℝ i)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 3, M * K := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hx : x ∈ tsupport χ
        · rw [abs_mul]
          exact mul_le_mul (hρ₀ x hx i) (hχ' i x) (abs_nonneg _) hM
        · rw [fderiv_of_notMem_tsupport ℝ hx]
          simp only [ContinuousLinearMap.zero_apply, mul_zero, abs_zero]
          exact mul_nonneg hM hK
      _ = _ := by simp [nsmul_eq_mul]
  exact abs_real_inner_physicalBesselSchwartzDrift_le q hM
    (by positivity : 0 ≤ 3 * (M * K)) hq hqdiv hz

end NavierStokes
