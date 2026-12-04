import AffineSobolevDriftDivergence

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

/-- A pointwise coefficient bound controls its physical L² multiplier. -/
theorem norm_schwartzRealL2Multiplier_le_of_bound
    (a : 𝓢(V, ℝ)) {B : ℝ} (hB : 0 ≤ B) (ha : ∀ x, |a x| ≤ B) (u : Packet) :
    ‖schwartzRealL2Multiplier a u‖ ≤ B * ‖u‖ := by
  have h : ‖schwartzRealL2Multiplier a u‖ ≤ ‖(B : ℂ) • u‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [coeFn_schwartzRealL2Multiplier a u, Lp.coeFn_smul (B : ℂ) u] with x h₁ h₂
    have hreal (r : ℝ) (w : C³) : r • w = (r : ℂ) • w := by
      apply PiLp.ext
      intro j
      change r • w j = (r : ℂ) * w j
      exact Complex.real_smul
    rw [h₁, h₂, Pi.smul_apply, hreal (a x) (u x), norm_smul, norm_smul,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_of_nonneg hB]
    exact mul_le_mul_of_nonneg_right (ha x) (norm_nonneg _)
  rwa [norm_smul, Complex.norm_real, Real.norm_of_nonneg hB] at h

set_option maxHeartbeats 5000000 in
/-- The energy loss from a localized drift is controlled by half the
    supremum bound on its divergence. -/
theorem abs_real_inner_physicalBesselSchwartzDrift_le
    (ρ : Fin 3 → 𝓢(V, ℝ)) {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hρ : ∀ i x, |ρ i x| ≤ M) (hdiv : ∀ x, |schwartzDriftDivergence ρ x| ≤ B)
    {u z : Packet} (hz : RepresentsFourierSobolev 1 u z) :
    |⟪u, physicalBesselSchwartzDrift 1 le_rfl ρ z⟫_ℝ| ≤ (B / 2) * ‖u‖ ^ 2 := by
  let D := schwartzRealL2Multiplier (schwartzDriftDivergence ρ)
  have hD : ‖D u‖ ≤ B * ‖u‖ := norm_schwartzRealL2Multiplier_le_of_bound _ hB hdiv u
  have hpair : |⟪u, D u⟫_ℝ| ≤ B * ‖u‖ ^ 2 := by
    calc
      _ ≤ ‖u‖ * ‖D u‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖u‖ * (B * ‖u‖) := mul_le_mul_of_nonneg_left hD (norm_nonneg _)
      _ = _ := by ring
  have hwork := real_inner_physicalBesselSchwartzDrift_divergence ρ hM hB hρ hdiv hz
  change 2 * ⟪u, physicalBesselSchwartzDrift 1 le_rfl ρ z⟫_ℝ = -⟪u, D u⟫_ℝ at hwork
  have hp := abs_le.mp hpair
  apply abs_le.mpr
  constructor <;> nlinarith

end NavierStokes
