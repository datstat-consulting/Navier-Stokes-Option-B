import AffineCutoffPacketGradient

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
/-- One fixed cutoff and compact Fourier band give a common spatial
    derivative bound for all continuous packet representatives. -/
theorem exists_cutoffRealAdjoint_gradient_bound
    {K : Set V} (hK : IsCompact K) {r : ℝ} (hr : 0 ≤ r)
    (hball : K ⊆ Metric.closedBall (0 : V) r)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ D ≥ (0 : ℝ), ∀ (u : Packet), u ∈ packetFourierBand K →
      ∀ (F : V → C³), Continuous F → F =ᵐ[vol] (u : V → C³) →
      ∀ x : Space, ‖fderiv ℝ (fun y : Space => χ (chart.symm y) •
        complexPacketRealVelocity (F (chart.symm y))) x‖ ≤ D * ‖u‖ := by
  let L := chart.symm.toContinuousLinearMap
  let a (x : Space) := χ (L x)
  have ha : ContDiff ℝ ∞ a := hχ.comp L.contDiff
  have hac : HasCompactSupport a := hc.comp_homeomorph chart.symm.toHomeomorph
  obtain ⟨A, hA⟩ := hac.exists_bound_of_continuousOn ha.continuous.continuousOn
  have hdcompact : IsCompact (tsupport (fderiv ℝ a)) := hac.fderiv ℝ
  obtain ⟨B, hB⟩ := hdcompact.exists_bound_of_continuousOn
    (ha.continuous_fderiv (by simp)).continuousOn
  let A' := max 0 A
  let B' := max 0 B
  have hA' : 0 ≤ A' := le_max_left _ _
  have hB' : 0 ≤ B' := le_max_left _ _
  have ha0 (x : Space) : ‖a x‖ ≤ A' := by
    by_cases hx : x ∈ tsupport a
    · exact (hA x hx).trans (le_max_right _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
      exact hA'
  have ha1 (x : Space) : ‖fderiv ℝ a x‖ ≤ B' := by
    by_cases hx : x ∈ tsupport (fderiv ℝ a)
    · exact (hB x hx).trans (le_max_right _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
      exact hB'
  let D := A' * ‖complexPacketRealVelocity‖ * ((2 * Real.pi) * r *
    Real.sqrt (vol (Metric.closedBall 0 r)).toReal) * ‖L‖ +
    B' * ‖complexPacketRealVelocity‖ * Real.sqrt (vol K).toReal
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨D, hD, ?_⟩
  intro u hu F hF hrep x
  exact norm_fderiv_cutoff_compactBand_le hK hr hball hu hF hrep L complexPacketRealVelocity
    (ha.differentiable (by simp) x) hA' hB' (ha0 x) (ha1 x)

end NavierStokes
