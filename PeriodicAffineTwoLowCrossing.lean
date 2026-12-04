import PeriodicAffineTwoLowUniformTrace
import PeriodicAffineTwoLowPacketSplit

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

set_option maxHeartbeats 4000000 in
/-- Removing a small source-test component leaves at least the original
    pairing charge minus the charge of the removed component. -/
theorem SolvesOn.norm_integral_inner_sub_ge
    {T ν r s : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hr : 0 ≤ r) (hs : s < T)
    (g low : ℝ → PhysicalPeriodicSource)
    (hg : MemLp g 2 (ownershipTimeMeasure r s))
    (hlow : MemLp low 2 (ownershipTimeMeasure r s)) :
    ‖∫ q in Ioc r s, ⟪g q, normalizedFourierSourceAt hu zero_lt_one 0 q⟫_ℂ‖ -
        ‖∫ q in Ioc r s, ⟪low q, normalizedFourierSourceAt hu zero_lt_one 0 q⟫_ℂ‖ ≤
      ‖∫ q in Ioc r s, ⟪g q - low q, normalizedFourierSourceAt hu zero_lt_one 0 q⟫_ℂ‖ := by
  let μ := ownershipTimeMeasure r s
  let F := normalizedFourierSourceAt hu zero_lt_one 0
  have hF : MemLp F 2 μ := hu.memLp_physicalPeriodicSource hr hs
  have hint (v : ℝ → PhysicalPeriodicSource) (hv : MemLp v 2 μ) :
      Integrable (fun q => ⟪v q, F q⟫_ℂ) μ := by
    refine (L2.integrable_inner (𝕜 := ℂ) (hv.toLp v) (hF.toLp F)).congr ?_
    filter_upwards [hv.coeFn_toLp, hF.coeFn_toLp] with q hqv hqF
    rw [hqv, hqF]
  have heq : (∫ q in Ioc r s, ⟪g q - low q, F q⟫_ℂ) =
      (∫ q in Ioc r s, ⟪g q, F q⟫_ℂ) - (∫ q in Ioc r s, ⟪low q, F q⟫_ℂ) := by
    simp only [inner_sub_left]
    exact integral_sub (hint g hg) (hint low hlow)
  rw [heq]
  exact norm_sub_norm_le _ _

set_option maxHeartbeats 8000000 in
/-- A full affine Fourier crossing leaves a charged high-input test after
    the uniformly small two-low test is removed. -/
theorem SolvesOn.exists_uniform_affineHighInput_charge
    {T ν duration E R L budget δ : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν)
    (hduration : 0 ≤ duration) (hE : 1 ≤ E) (hR : 0 ≤ R)
    (hbudget : 0 ≤ budget) (hδ : 0 < δ) :
    ∃ Λ ≥ (1 : ℝ), ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) →
      let low := 4 * RecurrentBlockBandExit.heatInputFloor (scale : ℝ)
      ∀ (M : ℝ), 1 ≤ M → low ≤ M →
      ∀ (S : Finset WaveVector), (0 : WaveVector) ∉ S →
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
        2 * δ < |∫ τ in (0 : ℝ)..t, parabolicAffineMovingLowFourierTrace S scale origin M u center e Ψ τ| →
        δ < ‖∫ q in Ioc origin (physicalTime scale origin t),
          ⟪(((scale : ℝ) : ℂ) ^ 2) •
            (affineMovingResidualPhysicalTest scale origin M S center e Ψ q -
             affineMovingResidualPhysicalTest scale origin low (S ∩ annularCutoffModes low) center e Ψ q),
            normalizedFourierSourceAt hu zero_lt_one 0 q⟫_ℂ‖ := by
  obtain ⟨Λ, hΛ, hsmall⟩ := hu.exists_uniform_affineTwoLow_physicalPairing_small
    (L := L) hν hduration hE hR hbudget hδ
  refine ⟨Λ, hΛ, ?_⟩
  intro scale hscale low M hM hcut S hS origin center e Ψ horigin hclock hc he hframe hdet geom energy t ht hcross
  have ha : 0 < (scale : ℝ) := zero_lt_one.trans_le (hΛ.trans hscale)
  have hnorm0 : normalizedTime scale origin origin = 0 := by simp [normalizedTime]
  have hnormt : normalizedTime scale origin (physicalTime scale origin t) = t := by
    dsimp only [normalizedTime, physicalTime]
    field_simp [ha.ne']; ring
  have hmap : MapsTo (normalizedTime scale origin) (Icc origin (physicalTime scale origin t)) (Icc 0 duration) := by
    intro q hq
    exact ⟨hnorm0.symm.trans_le (normalizedTime_monotone scale origin hq.1),
      ((normalizedTime_monotone scale origin hq.2).trans_eq hnormt).trans ht.2⟩
  obtain ⟨K, hK, _, hsupp, hΨ, hDΨ⟩ := geom.support
  let slow := S ∩ annularCutoffModes low
  have hslow : (0 : WaveVector) ∉ slow := fun h => hS (Finset.mem_inter.mp h).1
  have hslowUpper : ∀ k ∈ slow, frequencyMagnitude k ≤ low := fun _ hk =>
    (mem_annularCutoffModes.mp (Finset.mem_inter.mp hk).2).2
  let c : ℂ := ((scale : ℝ) : ℂ) ^ 2
  let g (q : ℝ) := c • affineMovingResidualPhysicalTest scale origin M S center e Ψ q
  let gl (q : ℝ) := c • affineMovingResidualPhysicalTest scale origin low slow center e Ψ q
  have hg : MemLp g 2 (ownershipTimeMeasure origin (physicalTime scale origin t)) := by
    exact (affineMovingResidualPhysicalTest_memLp (M := M) scale S center e hc he hmap Ψ K hK hsupp hΨ hDΨ).const_smul c
  have hgl : MemLp gl 2 (ownershipTimeMeasure origin (physicalTime scale origin t)) := by
    exact (affineMovingResidualPhysicalTest_memLp (M := low) scale slow center e hc he hmap Ψ K hK hsupp hΨ hDΨ).const_smul c
  have hsmall' := hsmall scale hscale slow hslow hslowUpper origin center e Ψ horigin hframe hdet geom energy t ht (hclock ht).2 hgl
  have htrace := hu.abs_integral_affineMovingFourierTrace_le_physicalPairing hν hM horigin hduration
    scale ha S hS center e Ψ hclock hc he geom ht
  have hsub := hu.norm_integral_inner_sub_ge horigin (hclock ht).2 g gl hg hgl
  have hcharge : δ < ‖∫ q in Ioc origin (physicalTime scale origin t),
      ⟪g q - gl q, normalizedFourierSourceAt hu zero_lt_one 0 q⟫_ℂ‖ := by
    change ‖∫ q in Ioc origin (physicalTime scale origin t),
      ⟪g q, normalizedFourierSourceAt hu zero_lt_one 0 q⟫_ℂ‖ -
      ‖∫ q in Ioc origin (physicalTime scale origin t),
        ⟪gl q, normalizedFourierSourceAt hu zero_lt_one 0 q⟫_ℂ‖ ≤ _ at hsub
    change ‖∫ q in Ioc origin (physicalTime scale origin t),
      ⟪gl q, normalizedFourierSourceAt hu zero_lt_one 0 q⟫_ℂ‖ < δ at hsmall'
    change |∫ τ in (0 : ℝ)..t, parabolicAffineMovingLowFourierTrace S scale origin M u center e Ψ τ| ≤
      ‖∫ q in Ioc origin (physicalTime scale origin t), ⟪g q, normalizedFourierSourceAt hu zero_lt_one 0 q⟫_ℂ‖ at htrace
    linarith
  simpa only [g, gl, c, slow, smul_sub] using hcharge

end NavierStokes
