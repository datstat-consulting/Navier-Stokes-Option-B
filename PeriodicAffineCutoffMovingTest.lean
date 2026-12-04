import PeriodicAffineCutoffSourceContinuity

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxHeartbeats 7000000 in
/-- A time-dependent chart test obeys the exact integrated cutoff
    momentum identity, including the derivative of the test itself. -/
theorem SolvesOn.periodicAffineLowCutoffMomentum_movingTest_time_change
    {T ν M origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a < b) (scale : ℝˣ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : Space → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (K : Set V) (hK : IsCompact K) (Φ Φ' : V × ℝ → Space)
    (hΦ : ContinuousOn Φ (K ×ˢ Icc a b)) (hΦ' : ContinuousOn Φ' (K ×ˢ Icc a b))
    (hΦderiv : ∀ y ∈ K, ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun s => Φ (y, s)) (Φ' (y, t)) (Icc a b) t) :
    let W := affineOneForm (physicalTime scale origin) center (parabolicFrame (fun _ => scale) F) u
    let R := periodicAffineLowCutoffMomentumSource ν M scale origin F center χ u p
    let Vcut (z : V × ℝ) := χ (chart z.1) • W (chart z.1, z.2)
    let f (z : V × ℝ) := dotVelocity (Φ z) (Vcut z)
    let g (z : V × ℝ) := dotVelocity (Φ' z) (Vcut z) + dotVelocity (Φ z) (R (chart z.1, z.2))
    (∫ y in K, f (y, b)) - (∫ y in K, f (y, a)) =
      ∫ t in a..b, ∫ y in K, g (y, t) := by
  intro W R Vcut f g
  let J := K ×ˢ Icc a b
  have hV : ContinuousOn Vcut J := by
    apply continuousOn_pi.mpr
    intro i
    have h := hu.continuousOn_periodicAffineLowCutoff_testField scale F center hclock hchart χ hχ.continuous
      K (fun _ => basis i) continuousOn_const
    change ContinuousOn (fun z : V × ℝ => dotVelocity (basis i) (Vcut z)) J at h
    simpa [dotVelocity, basis, Pi.single_apply] using h
  have hR : ContinuousOn (fun z : V × ℝ => R (chart z.1, z.2)) J :=
    hu.continuousOn_periodicAffineLowCutoffMomentumSource hν hM hab scale F center hclock hchart χ hχ K
  have hpair (A B : V × ℝ → Space) (hA : ContinuousOn A J) (hB : ContinuousOn B J) :
      ContinuousOn (fun z => dotVelocity (A z) (B z)) J := by
    unfold dotVelocity
    exact continuousOn_finset_sum _ fun i _ =>
      ((continuous_apply i).comp_continuousOn hA).mul ((continuous_apply i).comp_continuousOn hB)
  have hf : ContinuousOn f J := hpair Φ Vcut hΦ hV
  have hg : ContinuousOn g J := (hpair Φ' Vcut hΦ' hV).add (hpair Φ _ hΦ hR)
  apply compactChart_integral_time_change hK hab.le f g hf hg
  intro y hy t ht
  have hW := hu.parabolicOneForm_lowFrequency_cutoff_hasDerivWithinAt
    scale F center ht hclock (hchart t ht).1 (hchart t ht).2 χ hχ (chart y)
  change HasDerivWithinAt (fun s => Vcut (y, s)) (R (chart y, t)) (Icc a b) t at hW
  change HasDerivWithinAt (fun s => dotVelocity (Φ (y, s)) (Vcut (y, s)))
    (dotVelocity (Φ' (y, t)) (Vcut (y, t)) + dotVelocity (Φ (y, t)) (R (chart y, t))) (Icc a b) t
  simp only [dotVelocity, ← Finset.sum_add_distrib]
  apply HasDerivWithinAt.fun_sum
  intro i _
  exact ((hasDerivWithinAt_pi.mp (hΦderiv y hy t ht)) i).mul ((hasDerivWithinAt_pi.mp hW) i)

end NavierStokes
