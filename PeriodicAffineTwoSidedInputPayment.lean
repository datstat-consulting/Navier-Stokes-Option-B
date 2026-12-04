import PeriodicAffineCutoffAdjointSmallInput
import PeriodicAffinePhysicalLargeInputPayment

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

local instance : IsScalarTower ℝ ℂ PhysicalPeriodicSource := IsScalarTower.restrictScalars ℝ ℂ _

set_option maxHeartbeats 7000000 in
/-- On the original owned prefix, either the source with both inputs in
    the retained annulus carries a quarter of the original charge or one
    of the two discarded input parts pays physical dissipation. -/
theorem SolvesOn.annularInput_source_work_or_dissipation
    {T ν r s origin A M C₁ C₂ amp k d : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T)
    (scale : ℝˣ) (hscale : 1 ≤ (scale : ℝ)) (hA : 1 ≤ A) (hM : 1 ≤ M)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hamp : 0 ≤ amp) (hk : 1 ≤ k)
    {W : Type*} [NormedAddCommGroup W] (w : ℝ → W) (g : ℝ → PhysicalPeriodicSource)
    (hcap : ∀ t ∈ Icc (normalizedTime scale origin r) (normalizedTime scale origin s), ‖w t‖ ≤ amp)
    (hLarge : ∀ t ∈ Icc (normalizedTime scale origin r) (normalizedTime scale origin s),
      (scale : ℝ) ^ 2 * ‖cutoffL2 (measurableSet_physicalLargeInputSet (A * (scale : ℝ))) (g t)‖ ^ 2 ≤
        (C₁ / A) * ‖w t‖ ^ 2)
    (hSmall : ∀ t ∈ Icc (normalizedTime scale origin r) (normalizedTime scale origin s),
      (scale : ℝ) ^ 2 * ‖cutoffL2 (measurableSet_physicalSmallInputSet M) (g t)‖ ^ 2 ≤
        (M / (scale : ℝ) * C₂) * ‖w t‖ ^ 2) (cell : Space) :
    let F := normalizedFourierSourceAt hu zero_lt_one 0
    let G (t : ℝ) := k • ((((scale : ℝ) : ℂ) ^ 2) • g (normalizedTime scale origin t))
    let G₁ (t : ℝ) := G t - cutoffL2 (measurableSet_physicalLargeInputSet (A * (scale : ℝ))) (G t)
    let G₂ (t : ℝ) := G₁ t - cutoffL2 (measurableSet_physicalSmallInputSet M) (G₁ t)
    let dissipation := (dissipationMeasure T ν cell u (Ioc r s)).toReal
    ∀ hG : MemLp G 2 (ownershipTimeMeasure r s),
    k * d ≤ |∫ t in Ioc r s, (⟪G t, F t⟫_ℂ).re| →
    ((∃ hG₂ : MemLp G₂ 2 (ownershipTimeMeasure r s), ‖hG₂.toLp G₂‖ ≤ ‖hG.toLp G‖) ∧
      k * (d / 4) ≤ |∫ t in Ioc r s, (⟪G₂ t, F t⟫_ℂ).re|) ∨
      ν * (d / 2) ≤ ((scale : ℝ) * amp * Real.sqrt (C₁ / A)) * dissipation ∨
      ν * (d / 4) ≤ ((scale : ℝ) * amp * Real.sqrt (M / (scale : ℝ) * C₂)) * dissipation := by
  intro F G G₁ G₂ dissipation hG hCharge
  let S₁ := measurableSet_physicalLargeInputSet (A * (scale : ℝ))
  let S₂ := measurableSet_physicalSmallInputSet M
  rcases hu.scaled_largeInput_source_work_or_dissipation hν hr hrs hs scale hscale hA hC₁ hamp hk
    w g hcap hLarge cell hG hCharge with hCharge₁ | hPaid₁
  · let μ := ownershipTimeMeasure r s
    let tail₁ (t : ℝ) := cutoffL2 S₁ (G t)
    have hTailMeas : AEStronglyMeasurable tail₁ μ :=
      (continuous_cutoffL2 S₁).comp_aestronglyMeasurable hG.aestronglyMeasurable
    have hTailLp : MemLp tail₁ 2 μ :=
      hG.norm.mono' hTailMeas (Eventually.of_forall fun t => norm_cutoffL2_le S₁ (G t))
    have hGLp₁ : MemLp G₁ 2 μ := hG.sub hTailLp
    let g₁ (t : ℝ) := g t - cutoffL2 S₁ (g t)
    have hG₁ (t : ℝ) : k • ((((scale : ℝ) : ℂ) ^ 2) • g₁ (normalizedTime scale origin t)) = G₁ t := by
      simp only [g₁, G₁, G, RCLike.real_smul_eq_coe_smul (K := ℂ), cutoffL2_smul_physicalSource, smul_sub, S₁]
    have hMem₁ : MemLp (fun t => k • ((((scale : ℝ) : ℂ) ^ 2) • g₁ (normalizedTime scale origin t))) 2 μ :=
      hGLp₁.ae_eq (Eventually.of_forall fun t => (hG₁ t).symm)
    have hSmall₁ (t : ℝ) (ht : t ∈ Icc (normalizedTime scale origin r) (normalizedTime scale origin s)) :
        (scale : ℝ) ^ 2 * ‖cutoffL2 S₂ (g₁ t)‖ ^ 2 ≤ (M / (scale : ℝ) * C₂) * ‖w t‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_cutoffL2_sub_other_cutoff_le S₂ S₁ (g t)) 2)
        (sq_nonneg _)).trans (hSmall t ht)
    have hCharge' : k * (d / 2) ≤ |∫ t in Ioc r s,
       (⟪k • ((((scale : ℝ) : ℂ) ^ 2) • g₁ (normalizedTime scale origin t)), F t⟫_ℂ).re| := by
      simpa only [hG₁] using hCharge₁
    have hCoeff : 0 ≤ M / (scale : ℝ) * C₂ := by positivity
    rcases hu.scaled_cutoff_source_work_or_dissipation hν hr hrs hs scale hscale hCoeff hamp hk S₂
      w g₁ hcap hSmall₁ cell hMem₁ hCharge' with hCharge₂ | hPaid₂
    · left
      have hquarter : d / 2 / 2 = d / 4 := by ring
      refine ⟨?_, ?_⟩
      · have hnorm (t : ℝ) : ‖G₂ t‖ ≤ ‖G t‖ :=
          (norm_sub_cutoffL2_physicalSource_le S₂ (G₁ t)).trans
            (norm_sub_cutoffL2_physicalSource_le S₁ (G t))
        have hG₂meas : AEStronglyMeasurable G₂ μ := hGLp₁.aestronglyMeasurable.sub
          ((continuous_cutoffL2 S₂).comp_aestronglyMeasurable hGLp₁.aestronglyMeasurable)
        have hG₂ : MemLp G₂ 2 μ := hG.norm.mono' hG₂meas (Eventually.of_forall hnorm)
        refine ⟨hG₂, ?_⟩
        rw [Lp.norm_toLp, Lp.norm_toLp]
        exact ENNReal.toReal_mono hG.eLpNorm_lt_top.ne (eLpNorm_mono_ae (Eventually.of_forall hnorm))
      · simpa only [hquarter, hG₁, G₂, S₂] using hCharge₂
    · right
      right
      have hquarter : d / 2 / 2 = d / 4 := by ring
      simpa only [hquarter, dissipation] using hPaid₂
  · exact Or.inr (Or.inl hPaid₁)

#print axioms SolvesOn.annularInput_source_work_or_dissipation

end NavierStokes
