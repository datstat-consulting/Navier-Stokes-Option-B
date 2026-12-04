import PeriodicAffineShellWorkContinuity
import PeriodicAffineHighConvectionContinuity

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxHeartbeats 8000000 in
/-- The tested physical tail is continuous and integrable directly from
    its high-convection and cutoff-shell components. -/
theorem SolvesOn.continuousOn_periodicAffine_nonDriftTail_work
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
    let tail (t : ℝ) (y : V) := dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
      (periodicAffineLowCutoffNonDriftTail ν M scale origin F center χS u p (chart y, t))
    ContinuousOn (fun t => ∫ y : V, tail t y) (Icc a b) ∧
      ∀ t ∈ Icc a b, Integrable (tail t) := by
  intro χS tail
  let high (t : ℝ) (y : V) := dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
    (periodicAffineLowCutoffHighConvection M scale origin F center χS u (chart y, t))
  let shell (t : ℝ) (y : V) := dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
    (periodicAffineLowCutoffShellSource ν M scale origin F center χS u p (chart y, t))
  obtain ⟨hhigh, hhighInt⟩ := hu.continuousOn_periodicAffine_highConvection_work
    hν hM hab scale F center hclock hchart χ hχ.continuous hc Ψ hΨ
  obtain ⟨hshell, hshellInt⟩ := hu.continuousOn_periodicAffine_shellSource_work
    hν hM hab scale F center hclock hchart χ hχ hc Ψ hΨ
  have hsplit (t : ℝ) : tail t = high t + shell t := by
    funext y
    have h := periodicAffineLowCutoffNonDriftTail_eq_high_add_shell ν M scale origin F center χS u p (chart y, t)
    change dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
      (periodicAffineLowCutoffNonDriftTail ν M scale origin F center χS u p (chart y, t)) =
      dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
        (periodicAffineLowCutoffHighConvection M scale origin F center χS u (chart y, t)) +
      dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
        (periodicAffineLowCutoffShellSource ν M scale origin F center χS u p (chart y, t))
    rw [h]
    simp [dotVelocity, mul_add, Finset.sum_add_distrib]
  have hsum (t : ℝ) (ht : t ∈ Icc a b) :
      (∫ y : V, tail t y) = (∫ y : V, high t y) + ∫ y : V, shell t y := by
    rw [hsplit t]
    exact integral_add (hhighInt t ht) (hshellInt t ht)
  constructor
  · exact (hhigh.add hshell).congr (fun t ht => hsum t ht)
  · intro t ht
    rw [hsplit t]
    exact (hhighInt t ht).add (hshellInt t ht)

end NavierStokes
