import PeriodicAffineHighConvectionContinuity
import PeriodicAffineNonDriftTailIntegrable

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000 in
/-- On a regular chart, the tested non-drift tail separates into
    continuous high-convection and cutoff-shell works. -/
theorem SolvesOn.periodicAffine_nonDriftTail_split_work
    {T ν M origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a ≤ b)
    (scale : ℝˣ) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : V → ℝ) (hχ : Continuous χ) (hc : HasCompactSupport χ)
    (Ψ : V × ℝ → C³) (hΨ : ContinuousOn Ψ (univ ×ˢ Icc a b)) :
    let χS (x : Space) := χ (chart.symm x)
    let tail (t : ℝ) (y : V) := dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
      (periodicAffineLowCutoffNonDriftTail ν M scale origin F center χS u p (chart y, t))
    let high (t : ℝ) (y : V) := dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
      (periodicAffineLowCutoffHighConvection M scale origin F center χS u (chart y, t))
    let shell (t : ℝ) (y : V) := dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
      (periodicAffineLowCutoffShellSource ν M scale origin F center χS u p (chart y, t))
    (∀ t ∈ Icc a b, Integrable (tail t)) →
    ContinuousOn (fun t => ∫ y : V, tail t y) (Icc a b) →
    ContinuousOn (fun t => ∫ y : V, high t y) (Icc a b) ∧
      ContinuousOn (fun t => ∫ y : V, shell t y) (Icc a b) ∧
      (∀ t ∈ Icc a b, Integrable (high t) ∧ Integrable (shell t) ∧
        (∫ y : V, tail t y) = (∫ y : V, high t y) + ∫ y : V, shell t y) := by
  intro χS tail high shell htailInt htailCont
  obtain ⟨hhighCont, hhighInt⟩ := hu.continuousOn_periodicAffine_highConvection_work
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
  have hshellInt (t : ℝ) (ht : t ∈ Icc a b) : Integrable (shell t) := by
    have h := (htailInt t ht).sub (hhighInt t ht)
    have heq : tail t - high t = shell t := by rw [hsplit t]; abel
    rwa [heq] at h
  have hsum (t : ℝ) (ht : t ∈ Icc a b) :
      (∫ y : V, tail t y) = (∫ y : V, high t y) + ∫ y : V, shell t y := by
    rw [hsplit t]
    exact integral_add (hhighInt t ht) (hshellInt t ht)
  have hshellCont : ContinuousOn (fun t => ∫ y : V, shell t y) (Icc a b) := by
    apply (htailCont.sub hhighCont).congr
    intro t ht
    have h := hsum t ht
    linarith only [h]
  exact ⟨hhighCont, hshellCont, fun t ht => ⟨hhighInt t ht, hshellInt t ht, hsum t ht⟩⟩

end NavierStokes
