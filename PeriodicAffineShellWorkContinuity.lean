import PeriodicAffineHighConvectionContinuity
import PeriodicAffineShellSourceContinuity
import PeriodicAffineHighSourceShell
import PeriodicLowFrequencyJointChart
import PeriodicAffineMetricSourceLeakageContinuity

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxHeartbeats 5000000 in
/-- A continuous adjoint test pairs with the cutoff-shell source continuously
    in time on a regular cutoff chart. -/
theorem SolvesOn.continuousOn_periodicAffine_shellSource_work
    {T ν M origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a ≤ b)
    (scale : ℝˣ) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (Ψ : V × ℝ → C³) (hΨ : ContinuousOn Ψ (univ ×ˢ Icc a b)) :
    let χS (x : Space) := χ (chart.symm x)
    let work (t : ℝ) (y : V) := dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
      (periodicAffineLowCutoffShellSource ν M scale origin F center χS u p (chart y, t))
    ContinuousOn (fun t => ∫ y : V, work t y) (Icc a b) ∧
      ∀ t ∈ Icc a b, Integrable (work t) := by
  intro χS work
  let H (q : ℝ × V) := periodicAffineLowCutoffShellSource ν M scale origin F center χS u p (chart q.2, q.1)
  obtain ⟨hH, hHzero⟩ := hu.continuousOn_periodicAffine_shellSource hν hM hab scale F center hclock hchart χ hχ
  have hΨ' : ContinuousOn (fun q : ℝ × V => complexPacketRealVelocity (Ψ (q.2, q.1))) (Icc a b ×ˢ univ) :=
    complexPacketRealVelocity.continuous.comp_continuousOn
      (hΨ.comp continuous_swap.continuousOn (fun q hq => ⟨mem_univ _, hq.1⟩))
  have hpair : ContinuousOn (fun q : ℝ × V => dotVelocity
      (complexPacketRealVelocity (Ψ (q.2, q.1))) (H q)) (Icc a b ×ˢ univ) := by
    unfold dotVelocity
    exact continuousOn_finset_sum _ fun i _ =>
      ((continuous_apply i).comp_continuousOn hΨ').mul ((continuous_apply i).comp_continuousOn hH)
  have hzero (t : ℝ) (ht : t ∈ Icc a b) (y : V) (hy : y ∉ tsupport χ) : work t y = 0 := by
    change dotVelocity (complexPacketRealVelocity (Ψ (y, t))) (H (t, y)) = 0
    have hzH : H (t, y) = 0 := hHzero t ht y hy
    rw [hzH]
    simp [dotVelocity]
  constructor
  · exact continuousOn_integral_of_compact_support hc hpair (fun t y ht hy => hzero t ht y hy)
  · intro t ht
    have hslice : ContinuousOn (work t) (tsupport χ) :=
      hpair.comp (continuous_const.prodMk continuous_id).continuousOn (fun y _ => ⟨ht, mem_univ _⟩)
    exact integrable_of_compact_continuousOn_zero_off hc hslice (hzero t ht)

end NavierStokes
