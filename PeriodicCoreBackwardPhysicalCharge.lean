import PeriodicCorePhysicalSourceWindow

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

set_option maxHeartbeats 12000000 in
/-- Retain the backward core quadratic charge as a physical source test. -/
theorem SolvesOn.exists_periodic_core_backward_crossing_with_physicalSource {T ν scale origin r s ρ R frontier cap : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hscale : 0 < scale) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T)
    (hρ : 0 < ρ) (hR : 0 < R) (hfrontier : 0 < frontier) (hcap : 0 < cap)
    (O : Finset WaveVector) (hO : 0 ∉ O)
    (hlo : ∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k) (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale)
    (p₀ p₂ p'₀ p'₂ : ℝ → WaveVector → ℝ)
    (Q C : ℝ → PeriodicSignalL2 →L[ℂ] PeriodicSignalL2) (Q' C' : ℝ → PeriodicSignalL2 →L[ℝ] PeriodicSignalL2)
    (φ : PeriodicCoreEnergySpace O) (hφ : ‖φ‖ = 1) (base : Space) :
    let a := normalizedTime scale origin r
    let b := normalizedTime scale origin s
    let J := Icc a b
    let Qℝ (t : ℝ) := (Q t).restrictScalars ℝ
    let Cℝ (t : ℝ) := (C t).restrictScalars ℝ
    let G (t : ℝ) := periodicCoreSignalFilter O (p₀ t) (p₂ t) (Qℝ t) (Cℝ t)
    let G' (t : ℝ) := periodicCoreSignalFilter O (p₀ t) (p'₂ t) (Qℝ t) (Cℝ t) +
      periodicCoreSignalFilter O (p₀ t) (p₂ t) (Q' t) (Cℝ t) + periodicCoreSignalFilter O (p₀ t) (p₂ t) (Qℝ t) (C' t) +
      periodicCoreSignalFilter O (p'₀ t) (p₂ t) (Qℝ t) (Cℝ t)
    let P (t : ℝ) := periodicCoreModeFilter O (G t)
    let P' (t : ℝ) := periodicCoreModeFilter O (G' t)
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, physicalTime scale origin t))
    let E := periodicCoreEnergyTransport O scale
    let y (t : ℝ) := E (P t (fun k => c t k))
    let f (t : ℝ) := E (periodicCoreQuadraticModes scale (P t) (c t))
    let res (j : Fin 8) (t : ℝ) := E (periodicCoreResidualModes ν scale (P t) (P' t) (c t) j)
    let A := periodicCoreEnergyViscosity O ν scale
    let κ := ν * ρ ^ 2
    let K := Real.sqrt ((R / ρ) ^ 4 * (360 * R))
    (∀ t ∈ J, ∀ k ∈ O, HasDerivWithinAt (fun q => p₀ q k) (p'₀ t k) J t ∧
      HasDerivWithinAt (fun q => p₂ q k) (p'₂ t k) J t) →
    (∀ t ∈ J, HasDerivWithinAt Qℝ (Q' t) J t ∧ HasDerivWithinAt Cℝ (C' t) J t) →
    ContinuousOn P' J → (∀ t ∈ J, ‖periodicCoreComplexFilter O (p₀ t) (p₂ t) (Q t) (C t)‖ ≤ 1) →
    (∀ t ∈ J, ‖y t‖ ≤ cap) → frontier ≤ |⟪y b, φ⟫_ℝ| →
    ∃ z : ℝ → PeriodicCoreEnergySpace O, z b = φ ∧
      (∀ t ∈ J, HasDerivWithinAt z (A.adjoint (z t)) J t) ∧
      (∀ t ∈ J, ‖z t‖ ≤ Real.exp (-κ * (b - t))) ∧ (∫ t in a..b, ‖z t‖ ^ 2) ≤ 1 / (2 * κ) ∧
      (frontier / 2 ≤ |⟪y a, z a⟫_ℝ| ∨ ∃ q ∈ Ioo a b, |⟪y q, z q⟫_ℝ| = frontier / 2 ∧
        (∀ t ∈ Ioc q b, frontier / 2 < |⟪y t, z t⟫_ℝ|) ∧ b - q ≤ Real.log (2 * cap / frontier) / κ ∧
        ((frontier / 4 ≤ |∫ t in q..b, ⟪f t, z t⟫_ℝ| ∧ (ν * (frontier / 4) / K) * scale⁻¹ ≤
          (dissipationMeasure T ν base u (Ioc (physicalTime scale origin q) s)).toReal ∧
          frontier / 4 ≤ |∫ t in Ioc (physicalTime scale origin q) s,
            (⟪periodicCorePhysicalSourceTest O scale origin p₀ p₂ Q C z t,
              normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re| ∧
          (∀ t ∈ Icc (physicalTime scale origin q) s,
            ‖periodicCorePhysicalSourceTest O scale origin p₀ p₂ Q C z t‖ ≤ scale * K)) ∨
          ∃ j, frontier / 32 ≤ |∫ t in q..b, ⟪res j t, z t⟫_ℝ|)) := by
  intro a b J Qℝ Cℝ G G' P P' c E y f res A κ K hp hQC hP' hfilter hsize hhit
  obtain ⟨z, hterm, hder, hdec, hsq, hcross⟩ :=
    hu.exists_periodic_core_backward_crossing_with_payment hν hscale hr hrs hs hρ hR hfrontier hcap
      O hO hlo hhi p₀ p₂ p'₀ p'₂ Q C Q' C' φ hφ base hp hQC hP' hfilter hsize hhit
  refine ⟨z, hterm, hder, hdec, hsq, hcross.imp_right ?_⟩
  rintro ⟨q, hq, hhalf, hafter, hlength, hbranch⟩
  refine ⟨q, hq, hhalf, hafter, hlength, hbranch.imp_left ?_⟩
  rintro ⟨hcharge, hpay⟩
  let start := physicalTime scale origin q
  have hstart : 0 ≤ start := hr.trans ((physicalTime_normalizedTime hscale.ne' origin r).symm.trans_le
    (physicalTime_monotone scale origin hq.1.le))
  have hstarts : start ≤ s := (physicalTime_monotone scale origin hq.2.le).trans_eq
    (physicalTime_normalizedTime hscale.ne' origin s)
  have hclock : normalizedTime scale origin start = q := by
    dsimp only [start, normalizedTime, physicalTime]
    field_simp [hscale.ne']
    <;> ring
  have hquad := hu.integral_periodicCorePhysicalSourceTest_eq_quadratic (origin := origin) hscale hstart hstarts hs
    O hO p₀ p₂ Q C z
  have hphysicalCharge : frontier / 4 ≤ |∫ t in Ioc start s,
      (⟪periodicCorePhysicalSourceTest O scale origin p₀ p₂ Q C z t,
        normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re| := by
    rw [hquad]
    change frontier / 4 ≤ |∫ t in Ioc (normalizedTime scale origin start) b, ⟪f t, z t⟫_ℝ|
    rw [hclock, ← intervalIntegral.integral_of_le hq.2.le]
    exact hcharge
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hnorm : ∀ t ∈ Icc start s,
      ‖periodicCorePhysicalSourceTest O scale origin p₀ p₂ Q C z t‖ ≤ scale * K := by
    intro t ht
    have hτ : normalizedTime scale origin t ∈ J := by
      refine ⟨hq.1.le.trans ?_, normalizedTime_monotone scale origin ht.2⟩
      exact hclock.symm.trans_le (normalizedTime_monotone scale origin ht.1)
    have hdecay : ‖z (normalizedTime scale origin t)‖ ≤ 1 :=
      (hdec _ hτ).trans (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity : 0 ≤ κ)) (sub_nonneg.mpr hτ.2)))
    have hbound := norm_periodicCorePhysicalSourceTest_le (origin := origin) hscale hρ hR O hO hlo hhi p₀ p₂ Q C z t
      (hfilter _ hτ)
    exact hbound.trans (mul_le_of_le_one_right (mul_nonneg hscale.le hK) hdecay)
  exact ⟨hcharge, hpay, hphysicalCharge, hnorm⟩

end NavierStokes
