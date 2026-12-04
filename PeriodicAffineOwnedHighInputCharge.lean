import PeriodicAffineOwnedTracePairing
import PeriodicAffineTwoLowCrossing

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

set_option maxHeartbeats 10000000 in
/-- The uniformly small two-low contribution can be removed from a
    charged trace on any subinterval of the moving chart. -/
theorem SolvesOn.exists_uniform_affineOwnedHighInput_charge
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
      ∀ t₀ ∈ Icc 0 duration, ∀ t₁ ∈ Icc 0 duration, t₀ < t₁ →
        2 * δ < |∫ τ in t₀..t₁, parabolicAffineMovingLowFourierTrace S scale origin M u center e Ψ τ| →
        δ < ‖∫ q in Ioc (physicalTime scale origin t₀) (physicalTime scale origin t₁),
          ⟪(((scale : ℝ) : ℂ) ^ 2) •
            (affineMovingResidualPhysicalTest scale origin M S center e Ψ q -
             affineMovingResidualPhysicalTest scale origin low (S ∩ annularCutoffModes low) center e Ψ q),
            normalizedFourierSourceAt hu zero_lt_one 0 q⟫_ℂ‖ := by
  obtain ⟨Λ, hΛ, hsmall⟩ := hu.exists_uniform_affineTwoLow_physicalPairing_small
    (L := L) hν hduration hE hR hbudget (show 0 < δ / 2 by linarith)
  refine ⟨Λ, hΛ, ?_⟩
  intro scale hscale low M hM hcut S hS origin center e Ψ horigin hclock hc he hframe hdet geom energy
    t₀ ht₀ t₁ ht₁ htt hcross
  let a := physicalTime scale origin t₀
  let b := physicalTime scale origin t₁
  let slow := S ∩ annularCutoffModes low
  let c : ℂ := ((scale : ℝ) : ℂ) ^ 2
  let g (q : ℝ) := c • affineMovingResidualPhysicalTest scale origin M S center e Ψ q
  let gl (q : ℝ) := c • affineMovingResidualPhysicalTest scale origin low slow center e Ψ q
  let F := normalizedFourierSourceAt hu zero_lt_one 0
  have ha : 0 < (scale : ℝ) := zero_lt_one.trans_le (hΛ.trans hscale)
  have hnorm (t : ℝ) : normalizedTime scale origin (physicalTime scale origin t) = t := by
    dsimp only [normalizedTime, physicalTime]
    field_simp [ha.ne']
    <;> ring
  have horiga : origin ≤ a := by
    dsimp only [a, physicalTime]
    linarith only [mul_nonneg (sq_nonneg ((scale : ℝ)⁻¹)) ht₀.1]
  have hab : a < b := by
    dsimp only [a, b, physicalTime]
    linarith only [mul_lt_mul_of_pos_left htt (sq_pos_of_pos (inv_pos.mpr ha))]
  have hmap : MapsTo (normalizedTime scale origin) (Icc origin b) (Icc 0 duration) := by
    intro q hq
    have hz : normalizedTime scale origin origin = 0 := by simp [normalizedTime]
    exact ⟨hz.symm.trans_le (normalizedTime_monotone scale origin hq.1),
      ((normalizedTime_monotone scale origin hq.2).trans_eq (hnorm t₁)).trans ht₁.2⟩
  obtain ⟨K, hK, _, hsupp, hΨ, hDΨ⟩ := geom.support
  have hglPrefix : MemLp gl 2 (ownershipTimeMeasure origin b) := by
    exact (affineMovingResidualPhysicalTest_memLp (M := low) scale slow center e hc he hmap Ψ K hK hsupp hΨ hDΨ).const_smul c
  have hμ₀ : ownershipTimeMeasure origin a ≤ ownershipTimeMeasure origin b :=
    Measure.restrict_mono (Ioc_subset_Ioc_right hab.le) le_rfl
  have hμ₁ : ownershipTimeMeasure a b ≤ ownershipTimeMeasure origin b :=
    Measure.restrict_mono (Ioc_subset_Ioc_left horiga) le_rfl
  have hgl₀ : MemLp gl 2 (ownershipTimeMeasure origin a) := hglPrefix.mono_measure hμ₀
  have hgl₁ : MemLp gl 2 (ownershipTimeMeasure a b) := hglPrefix.mono_measure hμ₁
  have hslow : (0 : WaveVector) ∉ slow := fun h => hS (Finset.mem_inter.mp h).1
  have hslowUpper : ∀ k ∈ slow, frequencyMagnitude k ≤ low := fun _ hk =>
    (mem_annularCutoffModes.mp (Finset.mem_inter.mp hk).2).2
  have hsmall₀ := hsmall scale hscale slow hslow hslowUpper origin center e Ψ horigin hframe hdet geom energy
    t₀ ht₀ (hclock ht₀).2 hgl₀
  have hsmall₁ := hsmall scale hscale slow hslow hslowUpper origin center e Ψ horigin hframe hdet geom energy
    t₁ ht₁ (hclock ht₁).2 hglPrefix
  have hF := hu.memLp_physicalPeriodicSource horigin (hclock ht₁).2
  have hint : IntegrableOn (fun q => ⟪gl q, F q⟫_ℂ) (Ioc origin b) := by
    refine (L2.integrable_inner (𝕜 := ℂ) (hglPrefix.toLp gl) (hF.toLp F)).congr ?_
    filter_upwards [hglPrefix.coeFn_toLp, hF.coeFn_toLp] with q hqg hqf
    rw [hqg, hqf]
  have hleft : IntervalIntegrable (fun q => ⟪gl q, F q⟫_ℂ) volume origin a :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le horiga).mpr (hint.mono_set (Ioc_subset_Ioc_right hab.le))
  have hright : IntervalIntegrable (fun q => ⟪gl q, F q⟫_ℂ) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr (hint.mono_set (Ioc_subset_Ioc_left horiga))
  have hsplit : (∫ q in Ioc origin a, ⟪gl q, F q⟫_ℂ) + (∫ q in Ioc a b, ⟪gl q, F q⟫_ℂ) =
      ∫ q in Ioc origin b, ⟪gl q, F q⟫_ℂ := by
    simpa only [intervalIntegral.integral_of_le horiga, intervalIntegral.integral_of_le hab.le,
      intervalIntegral.integral_of_le (horiga.trans hab.le)] using intervalIntegral.integral_add_adjacent_intervals hleft hright
  have hlow : ‖∫ q in Ioc a b, ⟪gl q, F q⟫_ℂ‖ < δ := by
    have heq : (∫ q in Ioc a b, ⟪gl q, F q⟫_ℂ) =
        (∫ q in Ioc origin b, ⟪gl q, F q⟫_ℂ) - (∫ q in Ioc origin a, ⟪gl q, F q⟫_ℂ) := by
      apply (eq_sub_iff_add_eq).2
      simpa only [add_comm] using hsplit
    rw [heq]
    have h := norm_sub_le (∫ q in Ioc origin b, ⟪gl q, F q⟫_ℂ) (∫ q in Ioc origin a, ⟪gl q, F q⟫_ℂ)
    change ‖∫ q in Ioc origin a, ⟪gl q, F q⟫_ℂ‖ < δ / 2 at hsmall₀
    change ‖∫ q in Ioc origin b, ⟪gl q, F q⟫_ℂ‖ < δ / 2 at hsmall₁
    linarith
  obtain ⟨hg₁, hpair⟩ := hu.affineMovingFourierTrace_owned_physicalPairing hν hM hduration scale ha S hS
    center e Ψ hclock hc he geom ht₀ ht₁ htt (le_refl _)
  have hsub := hu.norm_integral_inner_sub_ge (hclock ht₀).1 (hclock ht₁).2 g gl hg₁ hgl₁
  have hcharge : δ < ‖∫ q in Ioc a b, ⟪g q - gl q, F q⟫_ℂ‖ := by
    change 2 * δ < |∫ τ in t₀..t₁, parabolicAffineMovingLowFourierTrace S scale origin M u center e Ψ τ| at hcross
    change |∫ τ in t₀..t₁, parabolicAffineMovingLowFourierTrace S scale origin M u center e Ψ τ| ≤
      ‖∫ q in Ioc a b, ⟪g q, F q⟫_ℂ‖ at hpair
    linarith
  simpa only [g, gl, c, slow, smul_sub] using hcharge

end NavierStokes
