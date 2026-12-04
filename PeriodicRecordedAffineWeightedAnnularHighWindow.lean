import PeriodicRecordedAffineWeightedAnnularHighWork
import PeriodicRecordedAffineAnnularOwnedHighSource
import PeriodicAffinePhysicalWorkIntervalTimeChange
import PeriodicAffineHighSourceWindowMemLp

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5800000 in
/-- The weighted high-convection work on a chart interval is the
    physical-time pairing against the same source test. The moving
    output weights preserve the physical square budget. -/
theorem SolvesOn.weightedAnnularCutoffHigh_owned_window
    {T ν M origin a b C E : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hab : a ≤ b) (hC : 0 ≤ C)
    (O : Finset WaveVector) (v : ℝ → WaveVector → ℝ) (hv : ∀ t k, v t k ∈ Icc (0 : ℝ) 1)
    (hO : ∀ t ∈ Icc a b, ∀ k ∉ O, v t k = 0)
    (hV : ∀ k ∈ O, ContinuousOn (fun t => v t k) (Icc a b))
    (scale : ℝˣ) (hScale : 1 ≤ (scale : ℝ))
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hTime : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hmean : ∀ t ∈ Icc a b, velocityFourierCoeff (fun x => u (x, physicalTime scale origin t)) 0 = 0)
    (χ : V → ℝ) (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ)
    (Ψ : ℝ → V → C³) (hΨ : ∀ t ∈ Icc a b, ContDiff ℝ 1 (Ψ t))
    (g : ℝ → PhysicalPeriodicSource) (hg : ContinuousOn g (Icc a b))
    (hSource : ∀ t ∈ Icc a b, AffineHighDerivativeSourceBundle scale (F t) (center t)
      (fun x => χ (chart.symm x) • complexPacketRealVelocity (Ψ t (chart.symm x)))
      {n | M < frequencyMagnitude n} (g t))
    {Z : Type*} [NormedAddCommGroup Z] (z : ℝ → Z)
    (hBudget : ∀ t ∈ Icc a b, (scale : ℝ) ^ 2 * ‖g t‖ ^ 2 ≤ C * ‖z t‖ ^ 2)
    (hz : IntervalIntegrable (fun t => ‖z t‖ ^ 2) volume a b)
    (hE : (∫ t in Ioc a b, ‖z t‖ ^ 2) ≤ E) :
    let clock := physicalTime scale origin
    let B := parabolicFrame (fun _ => scale) F
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, clock t))
    let cLow (t : ℝ) := velocityFourierCoeff (periodicLowFrequencyVelocity M (fun x => u (x, clock t)))
    let high (t : ℝ) (y : V) := periodicTerminalWeightedSectionRead O (v t)
      (fullConvection (c t) (c t) - fullConvection (cLow t) (c t)) (B t (chart y) + center t)
    let work (t : ℝ) := ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ t y))
      (-(χ y • spatialTranspose (B t).toContinuousLinearMap ((scale : ℝ)⁻¹ ^ 2 • high t y)))
    let gWeighted (t : ℝ) := physicalSourceOutputRealMultiplier (v t) (hv t) (g t)
    let G (q : ℝ) := (((scale : ℝ) : ℂ) ^ 2) • gWeighted (normalizedTime scale origin q)
    let H := normalizedFourierSourceAt hu zero_lt_one 0
    (∃ hG : MemLp G 2 (ownershipTimeMeasure (clock a) (clock b)), ‖hG.toLp G‖ ^ 2 ≤ C * E) ∧
      (∫ q in Ioc (clock a) (clock b), (⟪G q, H q⟫_ℂ).re) = ∫ t in Ioc a b, work t := by
  intro clock B c cLow high work gWeighted G H
  let J := Icc a b
  let μ := ownershipTimeMeasure (clock a) (clock b)
  have hA : a ∈ J := ⟨le_rfl, hab⟩
  have hB : b ∈ J := ⟨hab, le_rfl⟩
  have hWork (t : ℝ) (ht : t ∈ J) : work t = (⟪gWeighted t, H (clock t)⟫_ℂ).re :=
    hu.weightedAnnularCutoffHigh_work_eq_gatedSource O (v t) (hv t) (hO t ht)
      scale F center (hTime ht) (hmean t ht) χ hχ hχc (Ψ t) (hΨ t ht) (g t) (hSource t ht)
  have hWeightedC : ContinuousOn gWeighted J :=
    continuousOn_physicalSourceOutputRealMultiplier_of_finset J O v hv hO hV g hg
  have hWeighted (t : ℝ) (ht : t ∈ J) : (scale : ℝ) ^ 2 * ‖gWeighted t‖ ^ 2 ≤ C * ‖z t‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_physicalSourceOutputRealMultiplier_le (v t) (hv t) (g t)) 2)
      (sq_nonneg (scale : ℝ))).trans (hBudget t ht)
  let inv := normalizedTime scale origin
  have hInvC : Continuous inv := continuous_const.mul (continuous_id.sub continuous_const)
  have hLeft : inv (clock a) = a := by
    dsimp only [inv, clock, normalizedTime, physicalTime]
    field_simp [scale.ne_zero]
    ring
  have hRight : inv (clock b) = b := by
    dsimp only [inv, clock, normalizedTime, physicalTime]
    field_simp [scale.ne_zero]
    ring
  let clip (q : ℝ) : J := projIcc a b hab (inv q)
  have hClip : Continuous clip := continuous_projIcc.comp hInvC
  let Gext (q : ℝ) := (((scale : ℝ) : ℂ) ^ 2) • gWeighted (clip q)
  have hExt : Continuous Gext := (hWeightedC.restrict.comp hClip).const_smul _
  have hGae : Gext =ᵐ[μ] G := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with q hq
    have hqJ : inv q ∈ J :=
      ⟨hLeft.symm.trans_le (normalizedTime_monotone scale origin hq.1.le),
        (normalizedTime_monotone scale origin hq.2).trans_eq hRight⟩
    have hqClip : (clip q : ℝ) = inv q :=
      congrArg Subtype.val (projIcc_of_mem hab hqJ)
    change (((scale : ℝ) : ℂ) ^ 2) • gWeighted (clip q) =
      (((scale : ℝ) : ℂ) ^ 2) • gWeighted (inv q)
    rw [hqClip]
  have hm : AEStronglyMeasurable G μ := hExt.aestronglyMeasurable.congr hGae
  have hG : MemLp G 2 μ :=
    memLp_physicalTime_source_window_of_square_budget scale hScale hA hB hab hC z gWeighted hWeighted hz hm
  refine ⟨⟨hG, ?_⟩, ?_⟩
  · exact norm_sq_physicalTime_source_window_le_square_budget scale hScale hA hB hab hC z gWeighted
      hWeighted hz hE hG
  · exact integral_physicalTime_source_eq_work_on_interval scale hScale hA hB hab work gWeighted H hWork

#print axioms SolvesOn.weightedAnnularCutoffHigh_owned_window

end NavierStokes
