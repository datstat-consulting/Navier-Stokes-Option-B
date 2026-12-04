import PeriodicAffineOwnedHighInputCharge
import PeriodicAffineHighInputUniformRegistry
import PeriodicAffineHighInputEnergy

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

set_option maxHeartbeats 12000000 in
/-- A registry chosen on the regular prefix records each charged
    subinterval, with the bundle charge measured on that same interval. -/
theorem SolvesOn.exists_uniform_affineOwnedHighInput_recordedBundle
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
      ∀ t₀ ∈ Icc 0 duration, ∀ t₁ ∈ Icc 0 duration, t₀ < t₁ →
        2 * δ < |∫ τ in t₀..t₁, parabolicAffineMovingLowFourierTrace S scale origin M u center e Ψ τ| →
      ∃ P : Finset OwnershipInteractionPacketIndex,
        (∀ z ∈ P, z.2 ∈ J ∧
          (ownershipInputPacketModes z.2.1 ∩ annularCutoffModes M).Nonempty ∧
          (ownershipInputPacketModes z.2.2 ∩ S).Nonempty ∧
          (ownershipInputPacketAboveFloor floor z.2.1 ∨ ownershipInputPacketAboveFloor floor z.2.2)) ∧
        (δ / (2 * bound)) ^ 2 ≤ affineBundleChargeSq hu (physicalTime scale origin t₀) (physicalTime scale origin t₁) P := by
  obtain ⟨Λ, hΛ, hcrossing⟩ := hu.exists_uniform_affineOwnedHighInput_charge
    (L := L) hν hduration hE hR hbudget hδ
  let Λ' := max (max Λ 4096) (2 * R + 1)
  have hΛ' : 1 ≤ Λ' := hΛ.trans ((le_max_left Λ 4096).trans (le_max_left _ _))
  refine ⟨Λ', hΛ', ?_⟩
  intro horizon hh scale hscale floor bound M hM hMscale hcut S hS
  have hbound : 0 < bound := by dsimp only [bound]; positivity
  obtain ⟨J, hJ⟩ := hu.exists_affineHighInput_uniform_packetRegistry (M := M) hh hδ hbound S hS
  refine ⟨J, ?_⟩
  intro origin center e Ψ horigin hclock hc he hframe hdet geom energy t₀ ht₀ t₁ ht₁ htt hcross
  let a : ℝ := scale
  let start := physicalTime scale origin t₀
  let finish := physicalTime scale origin t₁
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
  have hstart : origin ≤ start := by
    dsimp only [start, physicalTime]
    linarith only [mul_nonneg (sq_nonneg (a⁻¹)) ht₀.1]
  have hhit : start < finish := by
    dsimp only [start, finish, physicalTime]
    linarith only [mul_lt_mul_of_pos_left htt (sq_pos_of_pos (inv_pos.mpr ha0))]
  have hclockT : MapsTo (physicalTime scale origin) (Icc 0 duration) (Ico 0 T) := by
    intro q hq
    exact ⟨(hclock hq).1, (hclock hq).2.trans_lt hh⟩
  have hnorm0 : normalizedTime scale origin origin = 0 := by simp [normalizedTime]
  have hnormt : normalizedTime scale origin finish = t₁ := by
    dsimp only [finish, normalizedTime, physicalTime]
    field_simp [ha0.ne']; ring
  have hmap : MapsTo (normalizedTime scale origin) (Icc origin finish) (Icc 0 duration) := by
    intro q hq
    exact ⟨hnorm0.symm.trans_le (normalizedTime_monotone scale origin hq.1),
      ((normalizedTime_monotone scale origin hq.2).trans_eq hnormt).trans ht₁.2⟩
  obtain ⟨K, hK, _, hsupp, hΨ, hDΨ⟩ := geom.support
  let slow := S ∩ annularCutoffModes (4 * floor)
  let c : ℂ := ((scale : ℝ) : ℂ) ^ 2
  let g (q : ℝ) := c • affineMovingResidualPhysicalTest scale origin M S center e Ψ q
  let gl (q : ℝ) := c • affineMovingResidualPhysicalTest scale origin (4 * floor) slow center e Ψ q
  have hg : MemLp g 2 (ownershipTimeMeasure origin finish) := by
    exact (affineMovingResidualPhysicalTest_memLp (M := M) scale S center e hc he hmap Ψ K hK hsupp hΨ hDΨ).const_smul c
  have hgl : MemLp gl 2 (ownershipTimeMeasure origin finish) := by
    exact (affineMovingResidualPhysicalTest_memLp (M := 4 * floor) scale slow center e hc he hmap Ψ K hK hsupp hΨ hDΨ).const_smul c
  have hnorm := norm_affineHighInputPhysicalTest_le_energy scale ha hM hMscale hlow hcut hE hR hlarge hduration hbudget
    S hS center e Ψ hframe hdet geom energy ht₁ hg hgl
  have hcharged := hcrossing scale haΛ M hM hcut S hS origin center e Ψ horigin hclockT hc he hframe hdet geom energy
    t₀ ht₀ t₁ ht₁ htt hcross
  let v (q : ℝ) := c • (affineMovingResidualPhysicalTest scale origin M S center e Ψ q -
      affineMovingResidualPhysicalTest scale origin (4 * floor) slow center e Ψ q)
  have hmemPrefix : MemLp v 2 (ownershipTimeMeasure origin finish) := by
    simpa only [v, smul_sub] using hg.sub hgl
  have hnormPrefix : ‖hmemPrefix.toLp v‖ ≤ 2 * Real.sqrt budget := by
    simpa only [v, smul_sub, g, gl, c, slow] using hnorm
  have hμ : ownershipTimeMeasure start finish ≤ ownershipTimeMeasure origin finish :=
    Measure.restrict_mono (Ioc_subset_Ioc_left hstart) le_rfl
  have hmem : MemLp v 2 (ownershipTimeMeasure start finish) := hmemPrefix.mono_measure hμ
  have hnormLocal : ‖hmem.toLp v‖ ≤ ‖hmemPrefix.toLp v‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp]
    exact ENNReal.toReal_mono hmemPrefix.eLpNorm_lt_top.ne (eLpNorm_mono_measure v hμ)
  have hnorm' : ‖hmem.toLp v‖ ≤ bound := by
    dsimp only [bound]
    linarith [hnormLocal, hnormPrefix]
  exact hJ (hclock ht₀).1 hhit (hclock ht₁).2 hfloor hcut scale center e Ψ c hmem hnorm' hcharged.le

end NavierStokes
