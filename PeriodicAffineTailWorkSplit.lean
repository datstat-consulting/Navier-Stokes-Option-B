import PeriodicAffineTailWorkContinuity
import IntervalWorkSplit

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
/-- Charged non-drift tail work on a regular chart gives half its charge
    to high convection or to the cutoff shell on the same subwindow. -/
theorem SolvesOn.periodicAffine_nonDriftTail_work_split
    {T ν M origin a b r t δ : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a ≤ b)
    (scale : ℝˣ) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun q => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin q)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (Ψ : V × ℝ → C³) (hΨ : ContinuousOn Ψ (univ ×ˢ Icc a b))
    (hr : r ∈ Icc a b) (ht : t ∈ Icc r b) :
    let χS (x : Space) := χ (chart.symm x)
    let tail (q : ℝ) := ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, q)))
      (periodicAffineLowCutoffNonDriftTail ν M scale origin F center χS u p (chart y, q))
    let high (q : ℝ) := ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, q)))
      (periodicAffineLowCutoffHighConvection M scale origin F center χS u (chart y, q))
    let shell (q : ℝ) := ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, q)))
      (periodicAffineLowCutoffShellSource ν M scale origin F center χS u p (chart y, q))
    δ ≤ |∫ q in r..t, tail q| →
    δ / 2 ≤ |∫ q in r..t, high q| ∨ δ / 2 ≤ |∫ q in r..t, shell q| := by
  intro χS tail high shell hcharge
  obtain ⟨hhigh, hhighInt⟩ := hu.continuousOn_periodicAffine_highConvection_work
    hν hM hab scale F center hclock hchart χ hχ.continuous hc Ψ hΨ
  obtain ⟨hshell, hshellInt⟩ := hu.continuousOn_periodicAffine_shellSource_work
    hν hM hab scale F center hclock hchart χ hχ hc Ψ hΨ
  have hsub : Icc r t ⊆ Icc a b := Icc_subset_Icc hr.1 ht.2
  have hhi : IntervalIntegrable high volume r t := (hhigh.mono hsub).intervalIntegrable_of_Icc ht.1
  have hsi : IntervalIntegrable shell volume r t := (hshell.mono hsub).intervalIntegrable_of_Icc ht.1
  have hpair (q : ℝ) : (fun y : V => dotVelocity (complexPacketRealVelocity (Ψ (y, q)))
      (periodicAffineLowCutoffNonDriftTail ν M scale origin F center χS u p (chart y, q))) =
      (fun y : V => dotVelocity (complexPacketRealVelocity (Ψ (y, q)))
        (periodicAffineLowCutoffHighConvection M scale origin F center χS u (chart y, q))) +
      (fun y : V => dotVelocity (complexPacketRealVelocity (Ψ (y, q)))
        (periodicAffineLowCutoffShellSource ν M scale origin F center χS u p (chart y, q))) := by
    funext y
    dsimp only [Pi.add_apply]
    rw [periodicAffineLowCutoffNonDriftTail_eq_high_add_shell]
    simp [dotVelocity, mul_add, Finset.sum_add_distrib]
  have hpoint (q : ℝ) (hq : q ∈ Icc a b) : tail q = high q + shell q := by
    dsimp only [tail, high, shell]
    rw [hpair q]
    exact integral_add (hhighInt q hq) (hshellInt q hq)
  have heq : (∫ q in r..t, high q + shell q) = ∫ q in r..t, tail q := by
    apply intervalIntegral.integral_congr
    intro q hq
    rw [uIcc_of_le ht.1] at hq
    exact (hpoint q (hsub hq)).symm
  have hwork : δ ≤ |∫ q in r..t, high q + shell q| := by rw [heq]; exact hcharge
  exact interval_work_sum_split hhi hsi hwork

end NavierStokes
