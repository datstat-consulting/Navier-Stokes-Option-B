import PeriodicAffineMovingRetained
import PeriodicAffinePhysicalOwnership

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

private theorem continuousOn_movingPhysicalLift {I : Set ℝ} {X : Type*} [TopologicalSpace X]
    {f : ℝ → X} (hf : ContinuousOn f I) :
    ContinuousOn (fun z : ℝ × Space => f z.1) (I ×ˢ (univ : Set Space)) :=
  hf.comp continuous_fst.continuousOn (fun _ hz => hz.1)

/-- The two-input source kernel remains continuous when the compact
    spatial test moves jointly with the affine chart. -/
theorem continuousOn_affineMovingResidualSourceKernel {I : Set ℝ}
    (a : ℝ) (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space)
    (hc : ContinuousOn center I) (he : ContinuousOn (fun t => (e t).toContinuousLinearMap) I)
    (Ψ : ℝ → Space → Space) (K : Set Space) (hK : IsCompact K)
    (hΨsupport : ∀ t ∈ I, tsupport (Ψ t) ⊆ K)
    (hΨ : ContinuousOn (fun z : ℝ × Space => Ψ z.1 z.2) (I ×ˢ (univ : Set Space)))
    (hDΨ : ContinuousOn (fun z : ℝ × Space => fderiv ℝ (Ψ z.1) z.2) (I ×ˢ (univ : Set Space)))
    (z : PeriodicSourceIndex) :
    ContinuousOn (fun t => affineResidualSourceKernel a (e t) (center t) (Ψ t) z) I := by
  let J := I ×ˢ (univ : Set Space)
  let B (t : ℝ) : Space →L[ℝ] Space := a⁻¹ • (e t).toContinuousLinearMap
  let X (v : ℝ × Space) := center v.1 + B v.1 v.2
  have hE : ContinuousOn (fun v : ℝ × Space => (e v.1).toContinuousLinearMap) J := continuousOn_movingPhysicalLift he
  have hEi : ContinuousOn (fun v : ℝ × Space => (e v.1).symm.toContinuousLinearMap) J :=
    continuousOn_movingPhysicalLift (continuousOn_affineFrame_inverse he)
  have hB : ContinuousOn (fun v : ℝ × Space => B v.1) J := continuousOn_movingPhysicalLift (he.const_smul _)
  have hC : ContinuousOn (fun v : ℝ × Space => center v.1) J := continuousOn_movingPhysicalLift hc
  have hX : ContinuousOn X J := hC.add (hB.clm_apply continuous_snd.continuousOn)
  have hP : ContinuousOn (fun v : ℝ × Space => B v.1 ((e v.1).symm (basis z.1.2))) J :=
    hB.clm_apply (hEi.clm_apply continuousOn_const)
  have hQ : ContinuousOn (fun v : ℝ × Space => B v.1 ((fderiv ℝ (Ψ v.1) v.2) ((e v.1).symm (basis z.1.2)))) J :=
    hB.clm_apply (hDΨ.clm_apply (hEi.clm_apply continuousOn_const))
  have hphase : ContinuousOn (fun v : ℝ × Space => modePhase z.1.1 (e v.1 (Ψ v.1 v.2))) J :=
    (modePhase z.1.1).continuous.comp_continuousOn (hE.clm_apply hΨ)
  have hcharC : ContinuousOn (fun v : ℝ × Space => modeCharacter z.1.1 (center v.1)) J :=
    (smooth_modeCharacter z.1.1).continuous.comp_continuousOn hC
  have hcharX : ContinuousOn (fun v : ℝ × Space => modeCharacter z.1.1 (X v)) J :=
    (smooth_modeCharacter z.1.1).continuous.comp_continuousOn hX
  have hrem : ContinuousOn (fun v : ℝ × Space => modeCharacterTaylorRemainder z.1.1 (center v.1) (X v)) J := by
    unfold modeCharacterTaylorRemainder
    exact (hcharX.sub hcharC).sub (hcharC.mul ((modePhase z.1.1).continuous.comp_continuousOn (hX.sub hC)))
  have hsecond : ContinuousOn (fun v : ℝ × Space => modeCharacter z.2.1 (B v.1 v.2 + center v.1)) J :=
    (smooth_modeCharacter z.2.1).continuous.comp_continuousOn ((hB.clm_apply continuous_snd.continuousOn).add hC)
  let f (t : ℝ) (y : Space) := affineResidualReceiverKernel a (e t) (center t) (Ψ t) z.1.1 z.1.2 y z.2.2 *
    modeCharacter z.2.1 (B t y + center t)
  have hf : ContinuousOn f.uncurry J := by
    dsimp only [f, affineResidualReceiverKernel, B, X] at *
    exact (((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
      ((continuous_apply _).comp_continuousOn hP))).mul (hcharC.mul hphase)).add
      ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        ((continuous_apply _).comp_continuousOn hQ))).mul hrem)).mul hsecond
  have hzero (t : ℝ) (y : Space) (ht : t ∈ I) (hy : y ∉ K) : f t y = 0 := by
    have hy' : y ∉ tsupport (Ψ t) := fun h => hy (hΨsupport t ht h)
    simp [f, affineResidualReceiverKernel, image_eq_zero_of_notMem_tsupport hy', fderiv_of_notMem_tsupport ℝ hy']
  exact continuousOn_integral_of_compact_support hK hf hzero

/-- The finite two-input test for a moving chart receiver, at physical time. -/
noncomputable def affineMovingResidualPhysicalTest (scale : ℝˣ) (origin M : ℝ) (S : Finset WaveVector)
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : ℝ → Space → Space) (t : ℝ) : PhysicalPeriodicSource :=
  let τ := normalizedTime scale origin t
  finitePeriodicSourceTest 1 (affineResidualInputPairs M S)
    (affineResidualSourceKernel scale (e τ) (center τ) (Ψ τ))

theorem continuousOn_affineMovingResidualPhysicalTest {I J : Set ℝ}
    (scale : ℝˣ) (origin M : ℝ) (S : Finset WaveVector)
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space)
    (hc : ContinuousOn center I) (he : ContinuousOn (fun t => (e t).toContinuousLinearMap) I)
    (hclock : MapsTo (normalizedTime scale origin) J I)
    (Ψ : ℝ → Space → Space) (K : Set Space) (hK : IsCompact K)
    (hΨsupport : ∀ t ∈ I, tsupport (Ψ t) ⊆ K)
    (hΨ : ContinuousOn (fun z : ℝ × Space => Ψ z.1 z.2) (I ×ˢ (univ : Set Space)))
    (hDΨ : ContinuousOn (fun z : ℝ × Space => fderiv ℝ (Ψ z.1) z.2) (I ×ˢ (univ : Set Space))) :
    ContinuousOn (affineMovingResidualPhysicalTest scale origin M S center e Ψ) J := by
  have hkernel : ContinuousOn (fun t => finitePeriodicSourceTest 1 (affineResidualInputPairs M S)
      (affineResidualSourceKernel scale (e t) (center t) (Ψ t))) I :=
    continuousOn_finitePeriodicSourceTest_one _ _ fun z _ =>
      continuousOn_affineMovingResidualSourceKernel scale center e hc he Ψ K hK hΨsupport hΨ hDΨ z
  have htime : Continuous (normalizedTime scale origin) := by unfold normalizedTime; fun_prop
  exact hkernel.comp htime.continuousOn hclock

/-- A moving affine source test is square-integrable on a finite
    physical ownership interval. -/
theorem affineMovingResidualPhysicalTest_memLp {I : Set ℝ} {a b origin M : ℝ}
    (scale : ℝˣ) (S : Finset WaveVector) (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space)
    (hc : ContinuousOn center I) (he : ContinuousOn (fun t => (e t).toContinuousLinearMap) I)
    (hclock : MapsTo (normalizedTime scale origin) (Icc a b) I)
    (Ψ : ℝ → Space → Space) (K : Set Space) (hK : IsCompact K)
    (hΨsupport : ∀ t ∈ I, tsupport (Ψ t) ⊆ K)
    (hΨ : ContinuousOn (fun z : ℝ × Space => Ψ z.1 z.2) (I ×ˢ (univ : Set Space)))
    (hDΨ : ContinuousOn (fun z : ℝ × Space => fderiv ℝ (Ψ z.1) z.2) (I ×ˢ (univ : Set Space))) :
    MemLp (affineMovingResidualPhysicalTest scale origin M S center e Ψ) 2 (ownershipTimeMeasure a b) := by
  let g := affineMovingResidualPhysicalTest scale origin M S center e Ψ
  let μ := ownershipTimeMeasure a b
  have hcont : ContinuousOn g (Icc a b) :=
    continuousOn_affineMovingResidualPhysicalTest scale origin M S center e hc he hclock Ψ K hK hΨsupport hΨ hDΨ
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  haveI : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr ((measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne
  have hbound : ∀ᵐ t ∂μ, ‖g t‖ ≤ C := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (Ioc a b) from measurableSet_Ioc)] with t ht
    exact hC t (Ioc_subset_Icc_self ht)
  exact MemLp.of_bound ((hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) C hbound

/-- Pointwise exact transposition of a moving affine Fourier trace. -/
theorem SolvesOn.affineMovingResidualPhysicalTest_pairing
    {T ν origin M t : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (S : Finset WaveVector) (hS : (0 : WaveVector) ∉ S)
    (scale : ℝˣ) (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : ℝ → Space → Space)
    (ht : t ∈ Ico 0 T) (hΨ : ContDiff ℝ 1 (Ψ (normalizedTime scale origin t)))
    (hΨc : HasCompactSupport (Ψ (normalizedTime scale origin t))) :
    parabolicAffineMovingLowFourierTrace S scale origin M u center e Ψ (normalizedTime scale origin t) =
      (⟪affineMovingResidualPhysicalTest scale origin M S center e Ψ t,
        normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re := by
  have htime : physicalTime scale origin (normalizedTime scale origin t) = t :=
    physicalTime_normalizedTime scale.ne_zero origin t
  have ht' : physicalTime scale origin (normalizedTime scale origin t) ∈ Ico 0 T := by simpa only [htime] using ht
  have h := hu.affineLowFourierTrace_eq_bilinearSource (M := M) S hS scale center e
    (Ψ (normalizedTime scale origin t)) ht' hΨ hΨc
  simpa only [parabolicAffineMovingLowFourierTrace, affineMovingResidualPhysicalTest, htime] using h

/-- A moving test has the same two-input packet support as its finite
    physical source kernel. -/
theorem affineMovingResidualPhysicalTest_packet_eq_zero_of_disjoint
    (scale : ℝˣ) (origin M : ℝ) (S : Finset WaveVector)
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : ℝ → Space → Space) (t : ℝ)
    (z : OwnershipSpatialSourceIndex)
    (hdis : ¬((ownershipInputPacketModes z.1 ∩ annularCutoffModes M).Nonempty ∧
      (ownershipInputPacketModes z.2 ∩ S).Nonempty)) :
    ⟪physicalSourcePacketAtom z, affineMovingResidualPhysicalTest scale origin M S center e Ψ t⟫_ℂ = 0 := by
  exact affineResidualPhysicalTest_packet_eq_zero_of_disjoint scale origin M S center e
    (Ψ (normalizedTime scale origin t)) t z hdis

end NavierStokes
