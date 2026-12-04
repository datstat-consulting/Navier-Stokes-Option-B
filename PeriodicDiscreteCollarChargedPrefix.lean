import PeriodicDiscreteCollarLocalRegistry
import PeriodicLocalizedSignedTailDebit
import PeriodicAffineLowOutputDebitTime

open Set MeasureTheory
open scoped ENNReal

namespace NavierStokes

/-- A pointwise gradient-proportional error is paid by the physical
    dissipation on the original prefix, with the exact clock factor. -/
theorem SolvesOn.exists_credited_normalized_work_of_gradient_tail
    {T ν r s scale origin charge ε η : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hscale : 0 < scale)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (cell : Space) (work bound : ℝ → ℝ) :
    let l := normalizedTime scale origin r
    let b := normalizedTime scale origin s
    let I := Ioc l b
    let G (τ : ℝ) := cellIntegral cell (gradientSquared (fun x => u (x, physicalTime scale origin τ)))
    IntegrableOn work I →
    (∀ τ ∈ Ioo l b, 0 ≤ bound τ ∧ |work τ| ≤ (ε + (scale⁻¹ * η) * G τ) + bound τ) →
    charge + (ε * (scale ^ 2 * (s - r)) +
      ((η * scale) / ν) * (dissipationMeasure T ν cell u (Ioc r s)).toReal) ≤ |∫ τ in I, work τ| →
    ∃ credited : ℝ → ℝ, IntegrableOn credited I ∧
      (∀ τ ∈ Ioo l b, |credited τ| ≤ bound τ) ∧ charge ≤ |∫ τ in I, credited τ| := by
  intro l b I G hInt hPoint hCharge
  let err (τ : ℝ) := ε + (scale⁻¹ * η) * G τ
  obtain ⟨hG, hDiss⟩ := hu.integrableOn_normalizedCellGradient_eq_dissipation (origin := origin)
    hν.le hscale hr hrs hs cell
  have hErr : IntegrableOn err I := (integrable_const ε).add (hG.const_mul (scale⁻¹ * η))
  have hLen : b - l = scale ^ 2 * (s - r) := by
    dsimp only [b, l, normalizedTime]
    ring
  have hlb : l ≤ b := normalizedTime_monotone scale origin hrs
  have hIntegrated : (∫ τ in I, err τ) = ε * (scale ^ 2 * (s - r)) +
      ((η * scale) / ν) * (dissipationMeasure T ν cell u (Ioc r s)).toReal := by
    change (∫ τ in Ioc l b, ε + (scale⁻¹ * η) * G τ) = _
    rw [integral_add (integrable_const ε) (hG.const_mul _), integral_const_mul, setIntegral_const,
      measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hlb), smul_eq_mul, hLen]
    have h : (∫ τ in Ioc l b, G τ) = scale ^ 2 * (dissipationMeasure T ν cell u (Ioc r s)).toReal / ν :=
      (eq_div_iff hν.ne').mpr (by rw [mul_comm]; exact hDiss)
    rw [h]
    field_simp [hscale.ne', hν.ne']
  exact exists_localized_work_after_tail_debit work err bound hInt hErr hPoint (hIntegrated.symm ▸ hCharge)

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize

/-- The debited signed prefix selects an earlier parent from the same
    preassigned sampled collars. -/
theorem SolvesOn.exists_registered_parent_of_sampled_collar_charge
    {T ν reset horizon level floor M R : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hreset : reset ∈ Ico 0 T) (hhorizon : horizon < T)
    (hlevel : 0 < level) (hM : 0 < M) (hR : 1 ≤ R) (hfloor : floor ≤ M / 16)
    (hresetEnergy : cellIntegral 0 (gradientSquared (fun x => u (x, reset))) < level)
    (J₀ J₁ : Finset GridPhase) (p₀ p₁ : WaveVector → ℂ)
    (hp₀ : ∀ q, p₀ q ≠ 0 → M < frequencyMagnitude q ∧ frequencyMagnitude q ≤ 4 * R)
    (hp₁ : ∀ q, p₁ q ≠ 0 → M < frequencyMagnitude q ∧ frequencyMagnitude q ≤ 4 * R)
    (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) :
    let A₀ := periodicConvectionActiveGridLabels p₀ J₀
    let A₁ := periodicConvectionActiveGridLabels p₁ J₁
    (∀ z ∈ A₀ ∪ A₁, periodicDyadicBandModes z.1 ⊆ E) →
    let U := periodicConvectionGridOwnershipInputs (A₀ ∪ A₁)
    ∃ events : Finset FloorTaylorEvent, events.card ≤ 2 ^ U.card ∧
      ∀ {r s scale origin charge duration cap ε η : ℝ}, reset ≤ r → r < s → s ≤ horizon →
      0 < scale → 0 < charge → 0 < duration → 0 < cap → scale ^ 2 * (s - r) ≤ duration →
      level ≤ scale * (charge / (2 * cap * duration)) →
      ∀ (cell : Space) (work : ℝ → ℝ) (H : Bool → ℝ → Finset GridPhase),
      let l := normalizedTime scale origin r
      let b := normalizedTime scale origin s
      let clock := physicalTime scale origin
      let c (τ : ℝ) (n : WaveVector) := (frequencyMagnitude n : ℂ) •
        velocityFourierCoeff (fun x => u (x, clock τ)) n
      let power (j : Bool) (τ : ℝ) := ∑ i : Fin 3, ∑ z ∈ H j τ,
        ‖periodicDyadicDiscreteGaussianIsometry (periodicSolenoidalSectionSignal E hE₀ (c τ) i) z‖ ^ 2
      IntegrableOn work (Ioc l b) →
      (∀ τ ∈ Ioo l b, H false τ ⊆ A₀ ∧ H true τ ⊆ A₁) →
      (∀ τ ∈ Ioo l b, |work τ| ≤
        (ε + (scale⁻¹ * η) * cellIntegral cell (gradientSquared (fun x => u (x, clock τ)))) +
          (scale⁻¹ * cap) * (Real.sqrt (power false τ) * Real.sqrt (power true τ))) →
      charge + (ε * (scale ^ 2 * (s - r)) +
        ((η * scale) / ν) * (dissipationMeasure T ν cell u (Ioc r s)).toReal) ≤ |∫ τ in Ioc l b, work τ| →
      ∃ τ ∈ Ioo l b, ∃ j : Bool, ∃ v ∈ Ioc reset (clock τ),
        let P := periodicConvectionGridOwnershipInputs (H j τ)
        (P, v) ∈ events ∧ AffineStrictParentAtLevel hu reset s level (P, v) ∧
          HeatInputVelocityParent u reset v (4 * R) level P := by
  intro A₀ A₁ hPad U
  obtain ⟨events, hCard, hFind⟩ := hu.exists_registered_parent_of_sampled_collar_work
    hreset hhorizon hlevel hM hR hfloor hresetEnergy J₀ J₁ p₀ p₁ hp₀ hp₁ E hE₀ hPad
  refine ⟨events, hCard, ?_⟩
  intro r s scale origin charge duration cap ε η hr hrs hs hscale hcharge hdur hcap hWidth hfront
    cell work H l b clock c power hInt hLabels hPoint hCharge
  let bound (τ : ℝ) := (scale⁻¹ * cap) * (Real.sqrt (power false τ) * Real.sqrt (power true τ))
  obtain ⟨credited, hCInt, hCPoint, hCCharge⟩ := hu.exists_credited_normalized_work_of_gradient_tail
    hν hscale (hreset.1.trans hr) hrs.le (hs.trans_lt hhorizon) cell work bound hInt
    (fun τ hτ => ⟨by dsimp only [bound]; positivity, hPoint τ hτ⟩) hCharge
  exact hFind hr hrs hs hscale hcharge hdur hcap hWidth hfront credited H hCInt hLabels hCPoint hCCharge

end NavierStokes
