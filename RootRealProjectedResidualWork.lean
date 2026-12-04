import RootPacketRealProjection

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

local instance rootProjectedWorkScalarTower : IsScalarTower ℝ ℂ C³ where
  smul_assoc a b v := by
    apply PiLp.ext
    intro i
    exact smul_assoc a b (v i)

set_option maxHeartbeats 750000 in
/-- The localized metric test is real wherever it is nonzero, so its work
    pairs the full complex residual with the physical real force. -/
theorem re_inner_affineLocalizedEnergyVelocity_eq_realProjectedCutoffWork
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {frame : Space ≃L[ℝ] Space} {w R : Space → Space} {u r : Packet}
    {A : C³ →L[ℂ] C³}
    (hA : ∀ v, A (complexAffineVelocity v) = complexAffineVelocity (affineSharp frame v))
    (hw : ∀ᵐ x ∂vol, χ (chart x) ≠ 0 → u x = complexAffineVelocity (w (chart x)))
    (hr : ∀ᵐ x ∂vol, χ (chart x) ≠ 0 → rootPacketRealProjection r x = complexAffineVelocity (R (chart x))) :
    (⟪r, affineLocalizedEnergyVelocity (realAffineCutoffSchwartz hχ hχc) 1 one_ne_zero A u⟫_ℂ).re =
      ∫ x, χ x ^ 2 * dotVelocity (affineSharp frame (w x)) (R x) := by
  let φ := realAffineCutoffSchwartz hχ hχc
  let test : Packet := affineLocalizedEnergyVelocity φ 1 one_ne_zero A u
  let v (x : V) := χ (chart x) ^ 2 • affineSharp frame (w (chart x))
  have hTestReal : ∀ᵐ x ∂vol, test x = complexAffineVelocity (v x) := by
    filter_upwards [hw, coeFn_affineLocalizedEnergyVelocity φ 1 one_ne_zero A u] with x hx hTest
    have hφ : φ ((1 : ℝ)⁻¹ • x) = (χ (chart x) : ℂ) := by
      rw [inv_one, one_smul]
      rfl
    change test x = _ at hTest
    rw [hTest, hφ]
    by_cases h : χ (chart x) = 0
    · apply PiLp.ext
      intro i
      change (χ (chart x) : ℂ) ^ 2 * A (u x) i =
        ((χ (chart x) ^ 2 * affineSharp frame (w (chart x)) i : ℝ) : ℂ)
      simp [h]
    · rw [hx h, hA]
      apply PiLp.ext
      intro i
      change (χ (chart x) : ℂ) ^ 2 * (affineSharp frame (w (chart x)) i : ℂ) =
        ((χ (chart x) ^ 2 * affineSharp frame (w (chart x)) i : ℝ) : ℂ)
      exact (by push_cast; rfl)
  calc
    (⟪r, test⟫_ℂ).re = (⟪test, r⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) _ _
    _ = (⟪test, rootPacketRealProjection r⟫_ℂ).re :=
      (re_inner_rootPacketRealProjection_of_real_input test r v hTestReal).symm
    _ = (⟪rootPacketRealProjection r, test⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) _ _
    _ = _ := re_inner_affineLocalizedEnergyVelocity_eq_cutoffWork hχ hχc hA hw hr

set_option maxHeartbeats 750000 in
/-- The original complex residual supplies the negative Sobolev coordinate
    while its real projection supplies the force in the physical strip work. -/
theorem integral_affineCutoffResidualPairing_eq_realProjectedWork
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {a b s : ℝ} (hab : a ≤ b) (frame : ℝ → Space ≃L[ℝ] Space) (W R : Velocity)
    (u r z d : ℝ → Packet) (A : ℝ → C³ →L[ℂ] C³)
    (hcompat : ∀ t v, A t (complexAffineVelocity v) = complexAffineVelocity (affineSharp (frame t) v)) :
    let μ := (volume : Measure ℝ).restrict (Ioc a b)
    (∀ᵐ t ∂μ, ∀ᵐ x ∂vol, χ (chart x) ≠ 0 → u t x = complexAffineVelocity (W (chart x, t))) →
    (∀ᵐ t ∂μ, ∀ᵐ x ∂vol, χ (chart x) ≠ 0 → rootPacketRealProjection (r t) x =
      complexAffineVelocity (R (chart x, t))) →
    (∀ᵐ t ∂μ, RepresentsFourierSobolev s
      (affineLocalizedEnergyVelocity (realAffineCutoffSchwartz hχ hχc) 1 one_ne_zero (A t) (u t)) (z t)) →
    (∀ᵐ t ∂μ, RepresentsFourierSobolev (-s) (r t) (d t)) →
    (∫ t, realSobolevResidualPairing (d t) (z t) ∂μ) =
      ∫ t in a..b, ∫ x, χ x ^ 2 * dotVelocity (affineSharp (frame t) (W (x, t))) (R (x, t)) := by
  intro μ hW hR hTest hForce
  rw [intervalIntegral.integral_of_le hab]
  apply integral_congr_ae
  filter_upwards [hW, hR, hTest, hForce] with t htW htR htTest htForce
  rw [realSobolevResidualPairing_apply]
  exact (congrArg Complex.re (@inner_eq_of_opposite_fourierSobolevCoordinates C³ _ _ _
    rootProjectedWorkScalarTower s _ (r t) (z t) (d t) htTest htForce)).trans
    (re_inner_affineLocalizedEnergyVelocity_eq_realProjectedCutoffWork hχ hχc (hcompat t) htW htR)

/-- Matching the signed negative coordinate identifies the physical
    force on the cutoff. Its energy work can use the original owned
    representative on the same strip. -/
theorem integral_affineCutoffWork_congr_of_same_negativeForce
    {a b s : ℝ} (hab : a ≤ b) (hs : 0 ≤ s)
    (χ : Space → ℝ) (frame : ℝ → Space ≃L[ℝ] Space) (w R₁ R₂ : Velocity)
    (force₁ force₂ : ℝ → Packet) :
    let μ := (volume : Measure ℝ).restrict (Ioc a b)
    (∀ᵐ t ∂μ, negativeBesselSnapshot s hs (force₁ t) = negativeBesselSnapshot s hs (force₂ t)) →
    (∀ᵐ t ∂μ, ∀ᵐ x ∂vol, χ (chart x) ≠ 0 →
      rootPacketRealProjection (force₁ t) x = complexAffineVelocity (R₁ (chart x, t))) →
    (∀ᵐ t ∂μ, ∀ᵐ x ∂vol, χ (chart x) ≠ 0 →
      rootPacketRealProjection (force₂ t) x = complexAffineVelocity (R₂ (chart x, t))) →
    (∫ t in a..b, ∫ x, χ x ^ 2 * dotVelocity (affineSharp (frame t) (w (x, t))) (R₁ (x, t))) =
    (∫ t in a..b, ∫ x, χ x ^ 2 * dotVelocity (affineSharp (frame t) (w (x, t))) (R₂ (x, t))) := by
  intro μ hCoord hR₁ hR₂
  have hChart : MeasurePreserving (chart : V → Space) vol volume :=
    PiLp.volume_preserving_ofLp (Fin 3)
  have hInverse : MeasurePreserving (chart.symm : Space → V) volume vol :=
    hChart.symm chart.toHomeomorph.toMeasurableEquiv
  have hReal (v : Space) : complexPacketRealVelocity (complexAffineVelocity v) = v :=
    funext fun j => Complex.ofReal_re (v j)
  simp only [intervalIntegral.integral_of_le hab]
  apply integral_congr_ae
  filter_upwards [hCoord, hR₁, hR₂] with t hEq h₁ h₂
  have hForce := negativeBesselSnapshot_injective s hs hEq
  rw [hForce] at h₁
  apply integral_congr_ae
  filter_upwards [hInverse.quasiMeasurePreserving.ae h₁, hInverse.quasiMeasurePreserving.ae h₂]
    with x hx₁ hx₂
  rw [chart.apply_symm_apply] at hx₁ hx₂
  by_cases hx : χ x = 0
  · simp [hx]
  · have h := congrArg complexPacketRealVelocity ((hx₁ hx).symm.trans (hx₂ hx))
    rw [hReal, hReal] at h
    rw [h]

end NavierStokes
