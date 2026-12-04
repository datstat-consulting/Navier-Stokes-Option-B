import PeriodicAffineUniformHighInputBundle
import PeriodicAffineHighInputUniformRegistry

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

set_option maxHeartbeats 9000000 in
/-- A preassigned finite packet registry records every moving Fourier
    crossing using only packets with an above-floor input. -/
theorem SolvesOn.exists_uniform_affineHighInput_recordedBundle
    {T ν duration E R L budget δ : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν)
    (hduration : 0 ≤ duration) (hE : 1 ≤ E) (hR : 0 ≤ R)
    (hbudget : 0 ≤ budget) (hδ : 0 < δ) :
    ∃ Λ ≥ (1 : ℝ), ∀ horizon < T, ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) →
      let floor := RecurrentBlockBandExit.heatInputFloor (scale : ℝ)
      let bound := 1 + 2 * Real.sqrt budget
      ∀ (M : ℝ), 1 ≤ M → M ≤ (scale : ℝ) → 4 * floor ≤ M →
      ∀ (S : Finset WaveVector), (0 : WaveVector) ∉ S →
      ∃ J : Finset OwnershipSpatialSourceIndex,
      ∀ (origin : ℝ) (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : ℝ → Space → Space),
        0 ≤ origin →
        MapsTo (physicalTime scale origin) (Icc 0 duration) (Icc 0 horizon) →
        ContinuousOn center (Icc 0 duration) →
        ContinuousOn (fun q => (e q).toContinuousLinearMap) (Icc 0 duration) →
        (∀ t ∈ Icc 0 duration, ‖(e t).toContinuousLinearMap‖ ≤ E ∧
          ‖(e t).symm.toContinuousLinearMap‖ ≤ E) →
        (∀ t ∈ Icc 0 duration, LinearMap.det (e t).toLinearEquiv.toLinearMap = 1) →
        MovingAffineTestGeometry duration R L e Ψ →
        MovingAffineIntegratedEnergy duration E R budget Ψ →
      ∀ t ∈ Icc 0 duration,
        2 * δ < |∫ τ in (0 : ℝ)..t, parabolicAffineMovingLowFourierTrace S scale origin M u center e Ψ τ| →
      ∃ P : Finset OwnershipInteractionPacketIndex,
        (∀ z ∈ P, z.2 ∈ J ∧
          (ownershipInputPacketModes z.2.1 ∩ annularCutoffModes M).Nonempty ∧
          (ownershipInputPacketModes z.2.2 ∩ S).Nonempty ∧
          (ownershipInputPacketAboveFloor floor z.2.1 ∨ ownershipInputPacketAboveFloor floor z.2.2)) ∧
        (δ / (2 * bound)) ^ 2 ≤ affineBundleChargeSq hu origin (physicalTime scale origin t) P := by
  obtain ⟨Λ, hΛ, hcrossing⟩ := hu.exists_uniform_affineHighInput_charge
    (L := L) hν hduration hE hR hbudget hδ
  let Λ' := max (max Λ 4096) (2 * R + 1)
  have hΛ' : 1 ≤ Λ' := hΛ.trans ((le_max_left Λ 4096).trans (le_max_left _ _))
  refine ⟨Λ', hΛ', ?_⟩
  intro horizon hh scale hscale floor bound M hM hMscale hcut S hS
  have hbound : 0 < bound := by dsimp only [bound]; positivity
  obtain ⟨J, hJ⟩ := hu.exists_affineHighInput_uniform_packetRegistry (M := M) hh hδ hbound S hS
  refine ⟨J, ?_⟩
  intro origin center e Ψ horigin hclock hc he hframe hdet geom energy t ht hcross
  let a : ℝ := scale
  have ha : 1 ≤ a := hΛ'.trans hscale
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have haΛ : Λ ≤ a := ((le_max_left Λ 4096).trans (le_max_left _ _)).trans hscale
  have ha4096 : 4096 ≤ a := ((le_max_right Λ 4096).trans (le_max_left _ _)).trans hscale
  have hlarge : 2 * R < a := by
    have h := (le_max_right (max Λ 4096) (2 * R + 1)).trans hscale
    linarith
  have hfloor : 0 < floor := by dsimp [floor, RecurrentBlockBandExit.heatInputFloor]; positivity
  have hlow : 1 ≤ 4 * floor := by
    have hsqrt0 := Real.sqrt_nonneg a
    have hsqrt := Real.sq_sqrt ha0.le
    dsimp only [floor, RecurrentBlockBandExit.heatInputFloor]
    nlinarith
  have ht0 : 0 < t := by
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst t
      simp only [intervalIntegral.integral_same, abs_zero] at hcross
      linarith
    · exact h
  have hhit : origin < physicalTime scale origin t := by
    dsimp only [physicalTime]
    have h := mul_pos (sq_pos_of_pos (inv_pos.mpr ha0)) ht0
    linarith
  have hclockT : MapsTo (physicalTime scale origin) (Icc 0 duration) (Ico 0 T) := by
    intro q hq
    exact ⟨(hclock hq).1, (hclock hq).2.trans_lt hh⟩
  have hnorm0 : normalizedTime scale origin origin = 0 := by simp [normalizedTime]
  have hnormt : normalizedTime scale origin (physicalTime scale origin t) = t := by
    dsimp only [normalizedTime, physicalTime]
    field_simp [ha0.ne']; ring
  have hmap : MapsTo (normalizedTime scale origin) (Icc origin (physicalTime scale origin t)) (Icc 0 duration) := by
    intro q hq
    exact ⟨hnorm0.symm.trans_le (normalizedTime_monotone scale origin hq.1),
      ((normalizedTime_monotone scale origin hq.2).trans_eq hnormt).trans ht.2⟩
  obtain ⟨K, hK, _, hsupp, hΨ, hDΨ⟩ := geom.support
  let slow := S ∩ annularCutoffModes (4 * floor)
  let c : ℂ := ((scale : ℝ) : ℂ) ^ 2
  let g (q : ℝ) := c • affineMovingResidualPhysicalTest scale origin M S center e Ψ q
  let gl (q : ℝ) := c • affineMovingResidualPhysicalTest scale origin (4 * floor) slow center e Ψ q
  have hg : MemLp g 2 (ownershipTimeMeasure origin (physicalTime scale origin t)) := by
    exact (affineMovingResidualPhysicalTest_memLp (M := M) scale S center e hc he hmap Ψ K hK hsupp hΨ hDΨ).const_smul c
  have hgl : MemLp gl 2 (ownershipTimeMeasure origin (physicalTime scale origin t)) := by
    exact (affineMovingResidualPhysicalTest_memLp (M := 4 * floor) scale slow center e hc he hmap Ψ K hK hsupp hΨ hDΨ).const_smul c
  have hnorm := norm_affineHighInputPhysicalTest_le_energy scale ha hM hMscale hlow hcut hE hR hlarge hduration hbudget
    S hS center e Ψ hframe hdet geom energy ht hg hgl
  have hcharged := hcrossing scale haΛ M hM hcut S hS origin center e Ψ horigin hclockT hc he hframe hdet geom energy t ht hcross
  have hmem : MemLp (fun q => c • (affineMovingResidualPhysicalTest scale origin M S center e Ψ q -
      affineMovingResidualPhysicalTest scale origin (4 * floor) slow center e Ψ q)) 2
      (ownershipTimeMeasure origin (physicalTime scale origin t)) := by
    simpa only [smul_sub] using hg.sub hgl
  have hnorm' : ‖hmem.toLp _‖ ≤ bound := by
    have hnorm'' : ‖hmem.toLp _‖ ≤ 2 * Real.sqrt budget := by
      simpa only [smul_sub, g, gl, c, slow] using hnorm
    dsimp only [bound]
    linarith
  exact hJ horigin hhit (hclock ht).2 hfloor hcut scale center e Ψ c hmem hnorm' hcharged.le

end NavierStokes
