import PeriodicRecordedAffineTerminalExteriorCrossing
import PeriodicCoreUnfilteredContinuity
import HilbertAmplitudeCrossing

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

/-- An admitted exterior detector has an exact backward heat test in the
    same annular section. A cap on the forward section bounds the length of
    the detected source interval. -/
theorem SolvesOn.exists_annular_terminalExterior_heat_crossing
    {T ν r s scale origin ρ d C cap : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (hscale : 0 < scale)
    (hρ : 0 < ρ) (hd : 0 < d) (hC : 0 < C) (hcap : 0 < cap)
    (O : Finset WaveVector) (hlo : ∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k)
    (φ : PeriodicCoreEnergySpace O) (hφ : ‖φ‖ ≤ C)
    (hreset : ∀ ψ : PeriodicCoreEnergySpace O, ‖ψ‖ ≤ C →
      |⟪ψ, periodicTerminalAnnularState u O scale r⟫_ℝ| < d / 2)
    (hhit : d ≤ |⟪φ, periodicTerminalAnnularState u O scale s⟫_ℝ|) :
    let a := normalizedTime scale origin r
    let b := normalizedTime scale origin s
    let I := Icc a b
    let A := periodicCoreEnergyViscosity O ν scale
    let y (t : ℝ) := periodicTerminalAnnularState u O scale (physicalTime scale origin t)
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, physicalTime scale origin t))
    let f (t : ℝ) := periodicCoreEnergyTransport O scale (-(scale⁻¹ ^ 2 • sectionProjectedConvection O (c t) (c t)))
    (∀ t ∈ I, ‖y t‖ ≤ cap) →
    ∃ (z : ℝ → PeriodicCoreEnergySpace O) (q : ℝ),
      z b = φ ∧ (∀ t ∈ I, HasDerivWithinAt z (A.adjoint (z t)) I t) ∧
      (∫ t in a..b, ‖z t‖ ^ 2) ≤ C ^ 2 / (2 * (ν * ρ ^ 2)) ∧
      q ∈ Ioo a b ∧ |⟪y q, z q⟫_ℝ| = d / 2 ∧ (∀ t ∈ Ioc q b, d / 2 < |⟪y t, z t⟫_ℝ|) ∧
      b - q ≤ Real.log (2 * (cap * C) / d) / (ν * ρ ^ 2) ∧
      d / 2 ≤ |∫ t in q..b, ⟪f t, z t⟫_ℝ| := by
  intro a b I A y c f hsize
  have hab : a ≤ b := normalizedTime_monotone scale origin hrs
  have hκ : 0 < ν * ρ ^ 2 := by positivity
  obtain ⟨z, hzb, hz, hdecay⟩ := exists_backward_annular_adjoint hab hκ.le
    (fun _ => A) continuousOn_const
    (fun _ _ => periodicCoreEnergyViscosity_coercive hν.le hscale hρ.le O hlo) φ
  have hx (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt y (-(A (y t)) + f t) I t :=
    hu.hasDerivWithinAt_periodicCoreUnfilteredEnergy hν hscale hr hs ht O
  have hf : ContinuousOn f I := hu.continuousOn_periodicCoreUnfilteredForcing hscale hr hs O
  have hy : ContinuousOn y I := fun t ht => (hx t ht).continuousWithinAt
  have hzc : ContinuousOn z I := fun t ht => (hz t ht).continuousWithinAt
  have hdec (t : ℝ) (ht : t ∈ I) : ‖z t‖ ≤ C * Real.exp (-(ν * ρ ^ 2) * (b - t)) :=
    (hdecay t ht).trans ((mul_le_mul_of_nonneg_left hφ (Real.exp_nonneg _)).trans_eq (mul_comm _ _))
  have hzA : ‖z a‖ ≤ C := by
    simpa only [mul_one] using (hdec a ⟨le_rfl, hab⟩).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hκ.le) (sub_nonneg.mpr hab))) hC.le)
  have hya : y a = periodicTerminalAnnularState u O scale r := by
    dsimp only [y, a]
    rw [physicalTime_normalizedTime hscale.ne']
  have hyb : y b = periodicTerminalAnnularState u O scale s := by
    dsimp only [y, b]
    rw [physicalTime_normalizedTime hscale.ne']
  have hLower : |⟪y a, z a⟫_ℝ| < d / 2 := by
    rw [hya, real_inner_comm]
    exact hreset (z a) hzA
  have hUpper : d ≤ |⟪y b, z b⟫_ℝ| := by rwa [hyb, hzb, real_inner_comm]
  obtain ⟨q, hq, hhalf, hafter, hwindow⟩ := exists_last_annular_adjoint_half_crossing_with_amplitude
    hab hκ hd hcap hC hy hzc hsize hdec hLower hUpper
  have hbudget := integral_sq_norm_annular_adjoint_le hab hκ hzc hdecay
  have hbudget' : ‖φ‖ ^ 2 / (2 * (ν * ρ ^ 2)) ≤ C ^ 2 / (2 * (ν * ρ ^ 2)) :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hφ 2) (by positivity)
  have hbal := annular_adjoint_pairing_balance hq.1.le hq.2.le (fun _ => A) hx hz
    (((hf.inner hzc).mono (Icc_subset_Icc_left hq.1.le)).intervalIntegrable_of_Icc hq.2.le)
  refine ⟨z, q, hzb, hz, hbudget.trans hbudget', hq, hhalf, hafter, hwindow, ?_⟩
  rw [← hbal]
  calc
    _ ≤ |⟪y b, z b⟫_ℝ| - |⟪y q, z q⟫_ℝ| := by rw [hhalf]; linarith only [hUpper]
    _ ≤ _ := (le_abs_self _).trans (abs_abs_sub_abs_le_abs_sub _ _)

end NavierStokes
