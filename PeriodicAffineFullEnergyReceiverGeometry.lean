import PeriodicAffineTaylorRootScaledC1
import PeriodicAffineTaylorReceiverRegular
import PeriodicDynamicAffineAutomaticSource
import PeriodicSmoothFloorTaylorChart
import PeriodicRecurrentBandExit

open MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

set_option maxHeartbeats 3400000 in
/-- At the fixed root scale, the full velocity energy bounds the normalized
    affine receiver geometry uniformly over Fourier cutoffs, selectors and
    regenerated masks. The bound can be chosen before the receiver hull. -/
theorem SolvesOn.exists_affineTaylorReceiver_geometry_of_fullEnergy
    {T ν M E₀ : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν)
    (scale : ℝˣ) (hscale : 1 ≤ (scale : ℝ)) (hM : 1 ≤ M)
    (hMscale : M ≤ (scale : ℝ) ^ (5 / 9 : ℝ)) (hE₀ : 1 ≤ E₀) :
    ∃ L ≥ (0 : ℝ),
      ∀ {r s origin duration : ℝ} {N : ℕ} {K : Finset ℤ} {E : Finset WaveVector} {A : ℝ},
      0 ≤ r → s < T → ∀ (center : ℝ → Space) (hc : ContinuousOn center (Icc r s))
        (frame : ℝ → Space ≃L[ℝ] Space),
      let clock := physicalTime scale origin
      MapsTo clock (Icc 0 duration) (Icc r s) →
      ContinuousOn (fun t => (frame t).toContinuousLinearMap) (Icc 0 duration) →
      (∀ t ∈ Icc 0 duration, ‖(frame t).toContinuousLinearMap‖ ≤ E₀ ∧
        ‖(frame t).symm.toContinuousLinearMap‖ ≤ E₀) →
      ∀ (test : PeriodicRetainedTransitionTest K N E A),
      let chart := FloorTaylorChart.of_smooth_center
        (inv_pos.mpr (zero_lt_one.trans_le hscale)) center hc
      let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
      let Ψ (t : ℝ) (y : Space) := (scale : ℝ)⁻¹ ^ 3 •
        affinePullbackMovingTest scale origin (center ∘ clock) frame
          (test.movingTaylorReceiverAt chart M c) t y
      MovingAffineTestGeometry duration 1 L frame Ψ := by
  obtain ⟨Q, hQ, hcut⟩ := FloorTaylorChart.exists_smooth_center_fderiv_bound
  obtain ⟨C, hC, hcap⟩ := hu.exists_rootScaled_affineTaylorReceiver_C1 hν
  obtain ⟨Cᵥ, hCᵥ, hloc⟩ := exists_norm_periodicLerayLocalizedSectionSignal_le
  let V := Cᵥ * Real.sqrt (cellEnergy 0 u₀)
  let terminal := (scale : ℝ) * V ^ 2
  let L := (2 * E₀) ^ 3 * ‖spatialTranspose‖ * (E₀ + E₀ ^ 2 * (Q + 3)) *
    (C * Real.sqrt (cellEnergy 0 u₀) * Real.sqrt terminal)
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hterminal : 0 ≤ terminal := by dsimp only [terminal]; positivity
  have hVroot : Real.sqrt (terminal / (scale : ℝ)) = V := by
    have heq : terminal / (scale : ℝ) = V ^ 2 := by
      dsimp only [terminal]
      field_simp [scale.ne_zero]
    rw [heq, Real.sqrt_sq hV]
  refine ⟨L, by dsimp only [L]; positivity, ?_⟩
  intro r s origin duration N K E A hr hs center hc frame clock hclock hframeContinuous hframe test chart c Ψ
  have hRadius := inv_pos.mpr (zero_lt_one.trans_le hscale)
  have hχsmooth := FloorTaylorChart.contDiff_of_smooth_center_cutoff hRadius center hc
  have hDχ := FloorTaylorChart.continuousOn_of_smooth_center_fderiv hRadius center hc
  have hcc : ∀ k, ContinuousOn (fun t => c t k) (Icc r s) := fun k =>
    (hu.continuousOn_velocityFourierCoeff hs k).mono (Icc_subset_Icc_left hr)
  have hclockC : ContinuousOn clock (Icc 0 duration) := fun t _ =>
    (physicalTime_hasDerivAt scale origin t).continuousAt.continuousWithinAt
  let raw := affinePullbackMovingTest scale origin (center ∘ clock) frame
    (test.movingTaylorReceiverAt chart M c)
  obtain ⟨_, _, hraw, _, hΨ, hDΨ⟩ := test.affinePullbackTaylorReceiver_regular (M := M) chart hχsmooth hDχ c hcc
    scale (center ∘ clock) frame (hc.comp hclockC hclock) hframeContinuous hclock
  have hsmooth (t : ℝ) (ht : t ∈ Icc 0 duration) : ContDiff ℝ 1 (Ψ t) := (hraw t ht).const_smul _
  have hΨC : ContinuousOn (fun z : ℝ × Space => Ψ z.1 z.2) (Icc 0 duration ×ˢ univ) := hΨ.const_smul _
  have hDΨC : ContinuousOn (fun z : ℝ × Space => fderiv ℝ (Ψ z.1) z.2) (Icc 0 duration ×ˢ univ) := by
    refine (hDΨ.const_smul ((scale : ℝ)⁻¹ ^ 3)).congr fun z hz => ?_
    change fderiv ℝ (fun y => (scale : ℝ)⁻¹ ^ 3 • raw z.1 y) z.2 = _
    exact fderiv_const_smul ((hraw z.1 hz.1).differentiable one_ne_zero z.2) ((scale : ℝ)⁻¹ ^ 3)
  let box : Set Space := Icc (fun _ => -E₀) (fun _ => E₀)
  have htest (t : ℝ) (ht : t ∈ Icc 0 duration) :
      tsupport (Ψ t) ⊆ box ∧ (∀ y ∈ tsupport (Ψ t), ‖frame t y‖ ≤ 1) ∧
        (∫ y, (‖Ψ t y‖ + ‖fderiv ℝ (Ψ t) y‖)) ≤ L := by
    let p := clock t
    let D := retainedRegistryInputModes N E
    let input (k : WaveVector) := if k ∈ D then c p k else 0
    have hp : p ∈ Ico 0 T := ⟨hr.trans (hclock ht).1, (hclock ht).2.trans_lt hs⟩
    have hv (j : Fin 3) :
        ‖periodicLerayLocalizedSectionSignal E test.zeroNotMem test.mask test.maskMeasurable test.maskBound input j‖ ≤
          Real.sqrt (terminal / (scale : ℝ)) := by
      rw [hVroot]
      exact hloc K E test.zeroNotMem test.sectionCovered test.mask test.maskMeasurable test.maskBound test.maskSupported
        input _ (Real.sqrt_nonneg _) (hu.norm_cutSolenoidalSection_le_initial hν hp D E test.zeroNotMem
          (Finset.filter_subset _ _)) j
    have hD (x : Space) : ‖fderiv ℝ (fun y => chart.cutoff (p, y)) x‖ ≤ Q * (scale : ℝ) := by
      simpa only [inv_inv] using hcut hRadius center hc p x
    have hχ := FloorTaylorChart.abs_smooth_center_cutoff_le_one hRadius center hc p
    have hsupp := FloorTaylorChart.norm_sub_center_le_of_smooth_cutoff_ne_zero hRadius center hc p
    obtain ⟨_, _, hbox, hcore, _, hL⟩ := hcap hscale hM hMscale hp hterminal hE₀ hQ test
      (frame t) (hframe t ht).1 (hframe t ht).2 (center p) (fun y => chart.cutoff (p, y))
      ((hχsmooth p).of_le (by simp)) hχ hD hsupp hv
    simpa only [Ψ, affinePullbackMovingTest, Function.comp_apply,
      PeriodicRetainedTransitionTest.movingTaylorReceiverAt, p, clock, box, L] using And.intro hbox (And.intro hcore hL)
  exact ⟨⟨box, isCompact_Icc, hsmooth, fun t ht => (htest t ht).1, hΨC, hDΨC⟩,
    fun t ht => (htest t ht).2.1, fun t ht => (htest t ht).2.2⟩

end NavierStokes
