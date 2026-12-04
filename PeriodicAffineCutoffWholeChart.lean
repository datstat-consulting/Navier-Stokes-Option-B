import PeriodicAffineCutoffMovingTest

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxHeartbeats 7000000 in
/-- The regular cutoff one-form satisfies its moving-test momentum
    identity over the whole chart. All source terms retain the exact
    cutoff, pressure, high-frequency, and residual contributions. -/
theorem SolvesOn.periodicAffineLowCutoffMomentum_wholeChart_movingTest
    {T ν M origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a < b) (scale : ℝˣ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (Φ Φ' : V × ℝ → Space)
    (hΦ : ContinuousOn Φ (tsupport χ ×ˢ Icc a b))
    (hΦ' : ContinuousOn Φ' (tsupport χ ×ˢ Icc a b))
    (hΦderiv : ∀ y ∈ tsupport χ, ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun s => Φ (y, s)) (Φ' (y, t)) (Icc a b) t) :
    let χS (x : Space) := χ (chart.symm x)
    let W := affineOneForm (physicalTime scale origin) center (parabolicFrame (fun _ => scale) F) u
    let R := periodicAffineLowCutoffMomentumSource ν M scale origin F center χS u p
    let Vcut (z : V × ℝ) := χS (chart z.1) • W (chart z.1, z.2)
    let f (z : V × ℝ) := dotVelocity (Φ z) (Vcut z)
    let g (z : V × ℝ) := dotVelocity (Φ' z) (Vcut z) + dotVelocity (Φ z) (R (chart z.1, z.2))
    (∫ y, f (y, b)) - (∫ y, f (y, a)) = ∫ t in a..b, ∫ y, g (y, t) := by
  intro χS W R Vcut f g
  let K := tsupport χ
  have hχS : ContDiff ℝ ∞ χS := hχ.comp chart.symm.contDiff
  have hχzero (y : V) (hy : y ∉ K) : χS (chart y) = 0 := by
    change χ (chart.symm (chart y)) = 0
    rw [chart.symm_apply_apply]
    exact image_eq_zero_of_notMem_tsupport hy
  have hRzero (t : ℝ) (ht : t ∈ Icc a b) (y : V) (hy : y ∉ K) : R (chart y, t) = 0 := by
    change periodicAffineLowCutoffMomentumSource ν M scale origin F center χS u p (chart y, t) = 0
    rw [hu.periodicAffineLowCutoffMomentumSource_eq_chain hab scale F center hclock hchart χS hχS (chart y) ht]
    change χS (chart y) • _ = 0
    rw [hχzero y hy, zero_smul]
  have hfzero (t : ℝ) (_ht : t ∈ Icc a b) (y : V) (hy : y ∉ K) : f (y, t) = 0 := by
    change dotVelocity (Φ (y, t)) (χS (chart y) • W (chart y, t)) = 0
    rw [hχzero y hy, zero_smul]
    simp [dotVelocity]
  have hgzero (t : ℝ) (ht : t ∈ Icc a b) (y : V) (hy : y ∉ K) : g (y, t) = 0 := by
    change dotVelocity (Φ' (y, t)) (χS (chart y) • W (chart y, t)) +
      dotVelocity (Φ (y, t)) (R (chart y, t)) = 0
    rw [hχzero y hy, zero_smul, hRzero t ht y hy]
    simp [dotVelocity]
  have hweak := hu.periodicAffineLowCutoffMomentum_movingTest_time_change hν hM hab scale F center hclock hchart
    χS hχS K hc Φ Φ' hΦ hΦ' hΦderiv
  change (∫ y in K, f (y, b)) - (∫ y in K, f (y, a)) =
    ∫ t in a..b, ∫ y in K, g (y, t) at hweak
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (hfzero b ⟨hab.le, le_rfl⟩),
    setIntegral_eq_integral_of_forall_compl_eq_zero (hfzero a ⟨le_rfl, hab.le⟩)] at hweak
  calc
    _ = ∫ t in a..b, ∫ y in K, g (y, t) := hweak
    _ = ∫ t in a..b, ∫ y, g (y, t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : t ∈ Icc a b := by simpa only [uIcc_of_le hab.le] using ht
      exact setIntegral_eq_integral_of_forall_compl_eq_zero (hgzero t ht')

end NavierStokes
