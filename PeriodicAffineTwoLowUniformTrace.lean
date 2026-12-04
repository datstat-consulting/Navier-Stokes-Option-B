import PeriodicAffineTwoLowTracePairing

open MeasureTheory Set

namespace NavierStokes

set_option maxHeartbeats 6000000 in
/-- A sufficiently large root makes the two-low moving Fourier trace
    uniformly small throughout a fixed normalized time interval. -/
theorem SolvesOn.exists_uniform_affineTwoLow_fourierTrace_small
    {T ν duration E R L budget δ : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν)
    (hduration : 0 ≤ duration) (hE : 1 ≤ E) (hR : 0 ≤ R)
    (hbudget : 0 ≤ budget) (hδ : 0 < δ) :
    ∃ Λ ≥ (1 : ℝ), ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) →
      let M := 4 * RecurrentBlockBandExit.heatInputFloor (scale : ℝ)
      ∀ (S : Finset WaveVector), (0 : WaveVector) ∉ S →
        (∀ k ∈ S, frequencyMagnitude k ≤ M) →
      ∀ (origin : ℝ) (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : ℝ → Space → Space),
        0 ≤ origin →
        MapsTo (physicalTime scale origin) (Icc 0 duration) (Ico 0 T) →
        ContinuousOn center (Icc 0 duration) →
        ContinuousOn (fun q => (e q).toContinuousLinearMap) (Icc 0 duration) →
        (∀ t ∈ Icc 0 duration, ‖(e t).toContinuousLinearMap‖ ≤ E ∧
          ‖(e t).symm.toContinuousLinearMap‖ ≤ E) →
        (∀ t ∈ Icc 0 duration, LinearMap.det (e t).toLinearEquiv.toLinearMap = 1) →
        MovingAffineTestGeometry duration R L e Ψ →
        MovingAffineIntegratedEnergy duration E R budget Ψ →
      ∀ t ∈ Icc 0 duration,
        |∫ τ in (0 : ℝ)..t, parabolicAffineMovingLowFourierTrace S scale origin M u center e Ψ τ| < δ := by
  obtain ⟨Λ, hΛ, hsmall⟩ := hu.exists_uniform_affineTwoLow_physicalPairing_small
    (L := L) hν hduration hE hR hbudget hδ
  let Λ' := max Λ 4096
  have hΛ' : 1 ≤ Λ' := hΛ.trans (le_max_left _ _)
  refine ⟨Λ', hΛ', ?_⟩
  intro scale hscale M S hS hSupper origin center e Ψ horigin hclock hc he hframe hdet geom energy t ht
  let a : ℝ := scale
  have ha : 0 < a := zero_lt_one.trans_le (hΛ'.trans hscale)
  have h4096 : 4096 ≤ a := (le_max_right Λ 4096).trans hscale
  have hM : 1 ≤ M := by
    have hsqrt0 := Real.sqrt_nonneg a
    have hsqrt := Real.sq_sqrt ha.le
    dsimp only [M, RecurrentBlockBandExit.heatInputFloor]
    nlinarith
  have hnorm0 : normalizedTime scale origin origin = 0 := by simp [normalizedTime]
  have hnormt : normalizedTime scale origin (physicalTime scale origin t) = t := by
    dsimp only [normalizedTime, physicalTime]
    field_simp [ha.ne']; ring
  have hmap : MapsTo (normalizedTime scale origin) (Icc origin (physicalTime scale origin t)) (Icc 0 duration) := by
    intro q hq
    constructor
    · exact hnorm0.symm.trans_le (normalizedTime_monotone scale origin hq.1)
    · exact ((normalizedTime_monotone scale origin hq.2).trans_eq hnormt).trans ht.2
  obtain ⟨K, hK, _, hsupp, hΨ, hDΨ⟩ := geom.support
  let g (q : ℝ) := (((scale : ℝ) : ℂ) ^ 2) • affineMovingResidualPhysicalTest scale origin M S center e Ψ q
  have hg : MemLp g 2 (ownershipTimeMeasure origin (physicalTime scale origin t)) := by
    exact (affineMovingResidualPhysicalTest_memLp (M := M) scale S center e hc he hmap Ψ K hK hsupp hΨ hDΨ).const_smul
      (((scale : ℝ) : ℂ) ^ 2)
  have hpair := hsmall scale ((le_max_left Λ 4096).trans hscale) S hS hSupper origin center e Ψ
    horigin hframe hdet geom energy t ht (hclock ht).2 hg
  have htrace := hu.abs_integral_affineMovingFourierTrace_le_physicalPairing hν hM horigin hduration
    scale ha S hS center e Ψ hclock hc he geom ht
  exact htrace.trans_lt hpair

end NavierStokes
