import PeriodicAffineSmoothGradientAnchor
import PeriodicAffineRetainedSignalContinuity
import PeriodicAffineLowOutputDebitTime
import PeriodicAffineUniformSmoothHighSamples
import PeriodicDiscreteWeightedConvectionSupport
import TerminalFourier

open MeasureTheory Set

namespace NavierStokes

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

private theorem periodicDiscreteGradientSectionSignal_eq_solenoidal
    (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) {u : Space → Space} (hu : SmoothPeriodicSolenoidal u) :
    periodicDiscreteGradientSectionSignal E hE₀ u =
      periodicSolenoidalSectionSignal E hE₀ (fun n => (frequencyMagnitude n : ℂ) • velocityFourierCoeff u n) := by
  funext i
  apply Subtype.ext
  change periodicModeSynthesis E (fun n => gradientAmplitude u (n, i)) =
    periodicModeSynthesis E (fun n => lerayMode n ((frequencyMagnitude n : ℂ) • velocityFourierCoeff u n) i)
  congr 1
  funext n
  have hSol : waveDot n ((frequencyMagnitude n : ℂ) • velocityFourierCoeff u n) = 0 := by
    rw [waveDot_smul, velocityFourierCoeff_solenoidal hu n, mul_zero]
  rw [lerayMode_of_solenoidal hSol]
  rfl

set_option maxHeartbeats 5000000 in
/-- Preassign one sampled list before choosing a receiver on the compact
    regular block. Each owned subprefix uses the same list in its exact smooth high work. The two debit terms and the localized powers use the same
    active lists, padded Fourier section, and cutoff-adjoint receiver. -/
theorem exists_uniform_owned_smoothHigh_sampledCollarBound_preassigned
    (χ : V → ℝ) (hχ : Continuous χ) (hcχ : HasCompactSupport χ) (m : ℕ) :
    ∃ B ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ {T ν left right scale origin : ℝ} {u₀ : Space → Space} {u : Velocity} {π : Pressure},
      ∀ (hu : SolvesOn (before T) ν u₀ u π), 0 < scale → left ≤ right →
      (∀ τ ∈ Icc left right, physicalTime scale origin τ ∈ Ico 0 T) →
      ∀ (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (J : Fin 3 → Finset ℤ),
      (∀ i n, n ∉ E → periodicDyadicOutputMultiplier (J i) n = 0) →
      ∀ {c D M r Lanchor Lphase ε ε₀ amp : ℝ}, 0 < c → 0 ≤ D → 0 ≤ M → 0 < Lanchor →
        0 ≤ Lphase → 0 ≤ ε → 0 < ε₀ → 0 ≤ amp → ((1 + Lphase) ^ m)⁻¹ ≤ ε →
        Real.sqrt (B * D ^ 3) / (c * Lanchor) ^ m ≤ ε →
      ∃ S₀ : Finset GridPhase, ∀ S : Finset GridPhase, S₀ ⊆ S →
      ∀ {a b : ℝ}, left ≤ a → a ≤ b → b ≤ right →
      ∀ (cell : Space) (e : ℝ → Space ≃L[ℝ] Space) (center corner : ℝ → Space),
        ContinuousOn (fun τ => (e τ).toContinuousLinearMap) (Icc a b) →
        ContinuousOn center (Icc a b) →
        (∀ τ ∈ Icc a b, ‖(e τ).toContinuousLinearMap‖ ≤ M ∧ LinearMap.det (e τ).toLinearEquiv.toLinearMap = 1) →
        (∀ y ∈ tsupport (fun x : Space => χ (chart.symm x)), ‖y‖ ≤ r) →
        (∀ τ ∈ Icc a b, tsupport (fun x : Space => χ (chart.symm x)) ⊆
          affinePosition scale (center τ) (e τ) ⁻¹' {x : Space | ∀ j, x j ∈ Ioc (corner τ j) (corner τ j + 1)}) →
      ∀ (Φ : V × ℝ → C³), ContinuousOn Φ (univ ×ˢ Icc a b) →
      let p := periodicSmoothConvectionMultipliers J
      let θ (τ : ℝ) (y : Space) := χ (chart.symm y) • complexPacketRealVelocity (Φ (chart.symm y, τ))
      (∀ τ ∈ Icc a b, Real.sqrt (6 * D) * Real.sqrt (∑ i : Fin 3, ∫ y, |e τ (θ τ y) i| ^ 2) ≤ amp) →
      (∀ i k, (∃ n ∈ periodicDyadicBandModes k, p i n ≠ 0) → 0 ≤ k ∧ periodicDyadicBandModes k ⊆ E) →
      (∀ k, (∃ n ∈ periodicDyadicBandModes k, p 2 n ≠ 0) →
        c * scale ≤ periodicDyadicScale k ∧ periodicDyadicScale k ≤ D * scale) →
        let A (i : Fin 3) := periodicConvectionActiveGridLabels (p i) S
        let Z (τ : ℝ) := A 2 \ periodicReceiverRootFarLabels scale (M * r) Lanchor (center τ) (A 2)
        let H (j : Bool) (τ : ℝ) := (Z τ).biUnion (fun z => periodicDiscreteConvectionInputCollar Lphase z (if j then A 1 else A 0))
        let U (τ : ℝ) (n : WaveVector) := velocityFourierCoeff (fun x => u (x, physicalTime scale origin τ)) n
        let g (τ : ℝ) := periodicSolenoidalSectionSignal E hE₀ (fun n => (frequencyMagnitude n : ℂ) • U τ n)
        let out (τ : ℝ) := affineHighOutputReceiver scale (e τ) (center τ) (θ τ)
        let v (τ : ℝ) (i : Fin 3) (n : WaveVector) := periodicDyadicOutputMultiplier (J i) n • U τ n
        let work (τ : ℝ) := (periodicConvectionWork E (v τ 0) (v τ 1)
          (fun n => periodicDyadicOutputMultiplier (J 2) n • lerayMode n (out τ n))).re
        IntegrableOn work (Ioc a b) ∧
        (∀ τ ∈ Icc a b, H false τ ⊆ A 0 ∧ H true τ ⊆ A 1) ∧
        ∀ τ ∈ Icc a b, |work τ| ≤
          (ε₀ + (scale⁻¹ * (ε * (C * amp))) * cellIntegral cell
            (gradientSquared (fun x => u (x, physicalTime scale origin τ)))) +
          (scale⁻¹ * (C * amp)) * (Real.sqrt (periodicDiscreteConvectionInputPower (H false τ) (g τ)) *
            Real.sqrt (periodicDiscreteConvectionInputPower (H true τ) (g τ))) := by
  classical
  obtain ⟨B, hB, C, hC, hPoint⟩ := exists_periodicAffineCutoffAdjoint_smoothGradientAnchor_error_and_near_le m χ hχ hcχ
  refine ⟨B, hB, C, hC, ?_⟩
  intro T ν left right scale origin u₀ u π hu hScale hOrder hTimeBlock E hE₀ J hPad
    c D M r Lanchor Lphase ε ε₀ amp hc hD hM hLa hLp hε hε₀ hAmp hPhase hRatio
  let cap := (amp / Real.sqrt (6 * D)) ^ 2
  obtain ⟨S₀, hApprox⟩ := hu.exists_uniform_owned_smoothHigh_reconstruction_samples
    (B := cap) hScale hOrder hTimeBlock E hE₀ J hPad (sq_nonneg _) hε₀
  refine ⟨S₀, ?_⟩
  intro S hS a b hLeft hab hRight cell e center corner he hcenter hdet hRad hCell Φ hΦ p θ hCap hBands hWindow
  let I := Icc a b
  let clock := physicalTime scale origin
  have hSub : I ⊆ Icc left right := fun _ hτ => ⟨hLeft.trans hτ.1, hτ.2.trans hRight⟩
  have hTime (τ : ℝ) (hτ : τ ∈ I) : clock τ ∈ Ico 0 T := hTimeBlock τ (hSub hτ)
  let U (τ : ℝ) (n : WaveVector) := velocityFourierCoeff (fun x => u (x, clock τ)) n
  let out (τ : ℝ) := affineHighOutputReceiver scale (e τ) (center τ) (θ τ)
  have hClockC : Continuous clock :=
    continuous_iff_continuousAt.mpr fun τ => (physicalTime_hasDerivAt scale origin τ).continuousAt
  have hClockEnd : clock b < T := (hTime b ⟨hab, le_rfl⟩).2
  have hU (n : WaveVector) : ContinuousOn (fun τ => U τ n) I :=
    (hu.continuousOn_velocityFourierCoeff hClockEnd n).comp hClockC.continuousOn
      (fun τ hτ => ⟨(hTime τ hτ).1, physicalTime_monotone scale origin hτ.2⟩)
  have hθC : ContinuousOn (fun p : ℝ × Space => θ p.1 p.2) (I ×ˢ univ) := by
    have hΦ' := hΦ.comp ((chart.symm.continuous.comp continuous_snd).prodMk continuous_fst).continuousOn
      (fun q (hq : q ∈ I ×ˢ (univ : Set Space)) => ⟨mem_univ _, hq.1⟩)
    exact (((hχ.comp chart.symm.continuous).comp continuous_snd).continuousOn).smul
      (complexPacketRealVelocity.continuous.comp_continuousOn hΦ')
  let K := tsupport (fun y : Space => χ (chart.symm y))
  have hK : IsCompact K := hcχ.comp_homeomorph chart.symm.toHomeomorph
  have hθzero (τ : ℝ) (_ : τ ∈ I) (y : Space) (hy : y ∉ K) : θ τ y = 0 := by
    have h := image_eq_zero_of_notMem_tsupport (f := fun x : Space => χ (chart.symm x)) hy
    change χ (chart.symm y) = 0 at h
    simp only [θ, h, zero_smul]
  have hOut (n : WaveVector) : ContinuousOn (fun τ => out τ n) I :=
    continuousOn_affineHighOutputReceiver_of_compact_support scale e he center hcenter θ K hK hθC hθzero n
  intro A Z H _ g _ v work
  let f (τ : ℝ) : Fin 3 → Fin 3 → PeriodicMeanZeroL2 :=
    ![g τ, g τ, periodicSolenoidalSectionSignal E hE₀ (out τ)]
  let w (τ : ℝ) := periodicConvectionWork E (v τ 0) (v τ 1)
    (fun n => periodicDyadicOutputMultiplier (J 2) n • lerayMode n (out τ n))
  have hWork : ContinuousOn w I := by
    apply continuousOn_retainedConvectionWork E E
    · intro τ q hq
      simp only [v, hPad 0 q hq, zero_smul]
    · intro τ q _
      simp only [waveDot_smul, waveDot_lerayMode, mul_zero]
    · intro q
      exact continuousOn_const.smul (hU q)
    · intro q
      exact continuousOn_const.smul (hU q)
    · intro q
      exact continuousOn_const.smul ((smooth_lerayMode q).continuous.comp_continuousOn (hOut q))
  refine ⟨((Complex.continuous_re.comp_continuousOn hWork).integrableOn_compact isCompact_Icc).mono_set
    Ioc_subset_Icc_self, ?_, ?_⟩
  · intro τ _
    constructor
    · intro x hx
      obtain ⟨z, _, hx⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_filter.mp hx).1
    · intro x hx
      obtain ⟨z, _, hx⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_filter.mp hx).1
  intro τ hτ
  let full := periodicDiscreteWeightedConvectionSelected E p (A 0) (A 1) (A 2) (f τ) (fun _ _ _ => 1)
  let near := periodicDiscreteWeightedConvectionSelected E p (A 0) (A 1) (Z τ) (f τ)
    (fun x y z => if periodicDiscreteConvectionPhaseDistance x y z < Lphase then 1 else 0)
  let ampAt := Real.sqrt (6 * D) * Real.sqrt (∑ i : Fin 3, ∫ y, |e τ (θ τ y) i| ^ 2)
  let G := cellIntegral cell (gradientSquared (fun x => u (x, clock τ)))
  let Q := Real.sqrt (periodicDiscreteConvectionInputPower (H false τ) (g τ)) *
    Real.sqrt (periodicDiscreteConvectionInputPower (H true τ) (g τ))
  have hApproxFull : ‖full - w τ‖ ≤ ε₀ := by
    by_cases hDpos : 0 < D
    · have hθτ : Continuous (θ τ) := continuousOn_univ.mp
        (hθC.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun y _ => ⟨hτ, mem_univ y⟩))
      have hSupp : Function.support (θ τ) ⊆ Function.support (fun x : Space => χ (chart.symm x)) := by
        intro y hy
        change χ (chart.symm y) ≠ 0
        intro hz
        apply hy
        simp only [θ, hz, zero_smul]
      have hChartCell := (closure_mono hSupp).trans (hCell τ hτ)
      have hRoot : 0 < Real.sqrt (6 * D) := Real.sqrt_pos.2 (by positivity)
      let energy := ∑ i : Fin 3, ∫ y, |e τ (θ τ y) i| ^ 2
      have hEnergy : 0 ≤ energy := Finset.sum_nonneg fun i _ => integral_nonneg fun y => sq_nonneg _
      have hSqrt : Real.sqrt energy ≤ amp / Real.sqrt (6 * D) :=
        (le_div_iff₀ hRoot).mpr (by simpa only [mul_comm] using hCap τ hτ)
      have hChartCap : energy ≤ cap := by
        rw [← Real.sq_sqrt hEnergy]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hSqrt 2
      have h := (hApprox S hS τ (hSub hτ) (e τ) (hdet τ hτ).2 (center τ) (corner τ) (θ τ)
        hθτ hChartCell hChartCap).le
      rw [periodicDiscreteWeightedConvectionSelected_eq_activeLabels] at h
      exact h
    · have hZeroD : D = 0 := le_antisymm (le_of_not_gt hDpos) hD
      have hInactive (k : ℤ) : ¬ ∃ n ∈ periodicDyadicBandModes k, p 2 n ≠ 0 := by
        intro hk
        have hHigh := (hWindow k hk).2
        rw [hZeroD, zero_mul] at hHigh
        exact (periodicDyadicScale_pos k).not_ge hHigh
      have hEmpty : A 2 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz =>
        hInactive z.1 ((mem_periodicConvectionActiveGridLabels (p 2) S z).mp hz).2
      have hZeroGate (n : WaveVector) : periodicDyadicOutputMultiplier (J 2) n = 0 := by
        by_contra hn
        have hBand (k : ℤ) : n ∉ periodicDyadicBandModes k := fun hk => hInactive k ⟨n, hk, hn⟩
        apply hn
        unfold periodicDyadicOutputMultiplier
        simp [periodicDyadicBand_eq_zero_of_notMem (hBand _)]
      simp only [full, hEmpty, periodicDiscreteWeightedConvectionSelected, Finset.sum_empty,
        Finset.sum_const_zero, w, periodicConvectionWork, hZeroGate, zero_smul, Pi.zero_apply,
        periodicModeSynthesis, inner_zero_left, zero_sub, neg_zero, norm_zero]
      exact hε₀.le
  have hActive (i : Fin 3) (z : GridPhase) (hz : z ∈ A i) : ∃ n ∈ periodicDyadicBandModes z.1, p i n ≠ 0 :=
    (mem_periodicConvectionActiveGridLabels (p i) S z).mp hz |>.2
  have hNonneg (i : Fin 3) (z : GridPhase) (hz : z ∈ A i) : 0 ≤ z.1 := (hBands i z.1 (hActive i z hz)).1
  have hOutput (z : GridPhase) (hz : z ∈ A 2) : 0 ≤ z.1 ∧
      c * scale ≤ periodicDyadicScale z.1 ∧ periodicDyadicScale z.1 ≤ D * scale ∧ periodicDyadicBandModes z.1 ⊆ E := by
    have hB := hBands 2 z.1 (hActive 2 z hz)
    have hW := hWindow z.1 (hActive 2 z hz)
    exact ⟨hB.1, hW.1, hW.2, hB.2⟩
  have hH₀ : H false τ ⊆ A 0 := fun _ hx => by
    obtain ⟨z, _, hz⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hz).1
  have hH₁ : H true τ ⊆ A 1 := fun _ hx => by
    obtain ⟨z, _, hz⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hz).1
  let cut τ := periodicSolenoidalSectionSignal E hE₀ (out τ)
  have hSignals : periodicDiscreteSmoothGradientConvectionSignals E hE₀
      (fun x => u (x, clock τ)) (cut τ) = f τ := by
    have hGrad : periodicDiscreteGradientSectionSignal E hE₀ (fun x => u (x, clock τ)) = g τ :=
      periodicDiscreteGradientSectionSignal_eq_solenoidal E hE₀
        (hu.smoothPeriodicSolenoidal_slice (hTime τ hτ))
    change ![periodicDiscreteGradientSectionSignal E hE₀ (fun x => u (x, clock τ)),
      periodicDiscreteGradientSectionSignal E hE₀ (fun x => u (x, clock τ)), cut τ] = ![g τ, g τ, cut τ]
    rw [hGrad]
  have hLocal := hPoint hScale hc hD hM hLa hLp hε hPhase hRatio (center τ) (corner τ) (e τ)
    (hdet τ hτ).1 (hdet τ hτ).2 hRad (hCell τ hτ) Φ hΦ τ hτ E hE₀ J hPad
    (A 0) (A 1) (A 2) (H false τ) (H true τ) (hNonneg 0) (hNonneg 1) hOutput hH₀ hH₁
    (smooth_space_slice hu.velocitySmooth (hTime τ hτ)) (hu.smoothPeriodicSolenoidal_slice (hTime τ hτ)).2.1 cell
    (fun z hz x hx => Finset.mem_biUnion.mpr ⟨z, hz, hx⟩)
    (fun z hz x hx => Finset.mem_biUnion.mpr ⟨z, hz, hx⟩)
  change ‖periodicDiscreteWeightedConvectionSelected E p (A 0) (A 1) (A 2)
        (periodicDiscreteSmoothGradientConvectionSignals E hE₀ (fun x => u (x, clock τ)) (cut τ)) (fun _ _ _ => 1) -
      periodicDiscreteWeightedConvectionSelected E p (A 0) (A 1) (Z τ)
        (periodicDiscreteSmoothGradientConvectionSignals E hE₀ (fun x => u (x, clock τ)) (cut τ))
        (fun x y z => if periodicDiscreteConvectionPhaseDistance x y z < Lphase then 1 else 0)‖ ≤
      C * (ε * (ampAt / scale)) * G ∧ _ at hLocal
  rw [hSignals] at hLocal
  change ‖full - near‖ ≤ C * (ε * (ampAt / scale)) * G ∧ ‖near‖ ≤ C * (ampAt / scale) * Q at hLocal
  have hG : 0 ≤ G := integral_nonneg fun _ => gradientSquared_nonneg _ _
  have hQ : 0 ≤ Q := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hAmpAt : ampAt / scale ≤ amp / scale := div_le_div_of_nonneg_right (hCap τ hτ) hScale.le
  have hError : ‖full - near‖ ≤ (scale⁻¹ * (ε * (C * amp))) * G := by
    refine hLocal.1.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAmpAt hε) hC) hG).trans_eq ?_)
    ring
  have hNear : ‖near‖ ≤ (scale⁻¹ * (C * amp)) * Q := by
    refine hLocal.2.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAmpAt hC) hQ).trans_eq ?_)
    ring
  change |(w τ).re| ≤ (ε₀ + (scale⁻¹ * (ε * (C * amp))) * G) + (scale⁻¹ * (C * amp)) * Q
  calc
    _ ≤ ‖w τ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖full - w τ‖ + (‖full - near‖ + ‖near‖) := by
      calc
        _ = ‖(w τ - full) + ((full - near) + near)‖ := congrArg norm (by ring)
        _ ≤ ‖w τ - full‖ + (‖full - near‖ + ‖near‖) :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
        _ = _ := by rw [norm_sub_rev (w τ) full]
    _ ≤ ε₀ + (((scale⁻¹ * (ε * (C * amp))) * G) + (scale⁻¹ * (C * amp)) * Q) :=
      add_le_add hApproxFull (add_le_add hError hNear)
    _ = _ := by ring

/-- Specialize the common collar bound to one receiver. -/
theorem exists_uniform_owned_smoothHigh_sampledCollarBound
    (χ : V → ℝ) (hχ : Continuous χ) (hcχ : HasCompactSupport χ) (m : ℕ) :
    ∃ B ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ {T ν a b scale origin : ℝ} {u₀ : Space → Space} {u : Velocity} {π : Pressure},
      ∀ (hu : SolvesOn (before T) ν u₀ u π), 0 < scale → a ≤ b →
      (∀ τ ∈ Icc a b, physicalTime scale origin τ ∈ Ico 0 T) →
      ∀ (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (J : Fin 3 → Finset ℤ),
      (∀ i n, n ∉ E → periodicDyadicOutputMultiplier (J i) n = 0) →
      ∀ {c D M r Lanchor Lphase ε ε₀ amp : ℝ}, 0 < c → 0 ≤ D → 0 ≤ M → 0 < Lanchor →
        0 ≤ Lphase → 0 ≤ ε → 0 < ε₀ → 0 ≤ amp → ((1 + Lphase) ^ m)⁻¹ ≤ ε →
        Real.sqrt (B * D ^ 3) / (c * Lanchor) ^ m ≤ ε →
      ∀ (cell : Space) (e : ℝ → Space ≃L[ℝ] Space) (center corner : ℝ → Space),
        ContinuousOn (fun τ => (e τ).toContinuousLinearMap) (Icc a b) →
        ContinuousOn center (Icc a b) →
        (∀ τ ∈ Icc a b, ‖(e τ).toContinuousLinearMap‖ ≤ M ∧ LinearMap.det (e τ).toLinearEquiv.toLinearMap = 1) →
        (∀ y ∈ tsupport (fun x : Space => χ (chart.symm x)), ‖y‖ ≤ r) →
        (∀ τ ∈ Icc a b, tsupport (fun x : Space => χ (chart.symm x)) ⊆
          affinePosition scale (center τ) (e τ) ⁻¹' {x : Space | ∀ j, x j ∈ Ioc (corner τ j) (corner τ j + 1)}) →
      ∀ (Φ : V × ℝ → C³), ContinuousOn Φ (univ ×ˢ Icc a b) →
      let p := periodicSmoothConvectionMultipliers J
      let θ (τ : ℝ) (y : Space) := χ (chart.symm y) • complexPacketRealVelocity (Φ (chart.symm y, τ))
      (∀ τ ∈ Icc a b, Real.sqrt (6 * D) * Real.sqrt (∑ i : Fin 3, ∫ y, |e τ (θ τ y) i| ^ 2) ≤ amp) →
      (∀ i k, (∃ n ∈ periodicDyadicBandModes k, p i n ≠ 0) → 0 ≤ k ∧ periodicDyadicBandModes k ⊆ E) →
      (∀ k, (∃ n ∈ periodicDyadicBandModes k, p 2 n ≠ 0) →
        c * scale ≤ periodicDyadicScale k ∧ periodicDyadicScale k ≤ D * scale) →
      ∃ S₀ : Finset GridPhase, ∀ S : Finset GridPhase, S₀ ⊆ S →
        let A (i : Fin 3) := periodicConvectionActiveGridLabels (p i) S
        let Z (τ : ℝ) := A 2 \ periodicReceiverRootFarLabels scale (M * r) Lanchor (center τ) (A 2)
        let H (j : Bool) (τ : ℝ) := (Z τ).biUnion (fun z => periodicDiscreteConvectionInputCollar Lphase z (if j then A 1 else A 0))
        let U (τ : ℝ) (n : WaveVector) := velocityFourierCoeff (fun x => u (x, physicalTime scale origin τ)) n
        let g (τ : ℝ) := periodicSolenoidalSectionSignal E hE₀ (fun n => (frequencyMagnitude n : ℂ) • U τ n)
        let out (τ : ℝ) := affineHighOutputReceiver scale (e τ) (center τ) (θ τ)
        let v (τ : ℝ) (i : Fin 3) (n : WaveVector) := periodicDyadicOutputMultiplier (J i) n • U τ n
        let work (τ : ℝ) := (periodicConvectionWork E (v τ 0) (v τ 1)
          (fun n => periodicDyadicOutputMultiplier (J 2) n • lerayMode n (out τ n))).re
        IntegrableOn work (Ioc a b) ∧
        (∀ τ ∈ Icc a b, H false τ ⊆ A 0 ∧ H true τ ⊆ A 1) ∧
        ∀ τ ∈ Icc a b, |work τ| ≤
          (ε₀ + (scale⁻¹ * (ε * (C * amp))) * cellIntegral cell
            (gradientSquared (fun x => u (x, physicalTime scale origin τ)))) +
          (scale⁻¹ * (C * amp)) * (Real.sqrt (periodicDiscreteConvectionInputPower (H false τ) (g τ)) *
            Real.sqrt (periodicDiscreteConvectionInputPower (H true τ) (g τ))) := by
  obtain ⟨B, hB, C, hC, hPreassigned⟩ :=
    exists_uniform_owned_smoothHigh_sampledCollarBound_preassigned χ hχ hcχ m
  refine ⟨B, hB, C, hC, ?_⟩
  intro T ν a b scale origin u₀ u π hu hScale hab hTime E hE₀ J hPad
    c D M r Lanchor Lphase ε ε₀ amp hc hD hM hLa hLp hε hε₀ hAmp hPhase hRatio
    cell e center corner he hcenter hdet hRad hCell Φ hΦ p θ hCap hBands hWindow
  obtain ⟨S₀, h⟩ := hPreassigned hu hScale hab hTime E hE₀ J hPad hc hD hM hLa hLp hε hε₀ hAmp hPhase hRatio
  exact ⟨S₀, fun S hS => h S hS le_rfl hab le_rfl cell e center corner
    he hcenter hdet hRad hCell Φ hΦ hCap hBands hWindow⟩

/-- Specialize the common collar constants to the given compact prefix. -/
theorem SolvesOn.exists_uniform_owned_smoothHigh_sampledCollarBound
    {T ν a b scale origin : ℝ} {u₀ : Space → Space} {u : Velocity} {π : Pressure}
    (hu : SolvesOn (before T) ν u₀ u π) (hScale : 0 < scale) (hab : a ≤ b)
    (hTime : ∀ τ ∈ Icc a b, physicalTime scale origin τ ∈ Ico 0 T)
    (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (J : Fin 3 → Finset ℤ)
    (hPad : ∀ i n, n ∉ E → periodicDyadicOutputMultiplier (J i) n = 0)
    (χ : V → ℝ) (hχ : Continuous χ) (hcχ : HasCompactSupport χ) (m : ℕ) :
    ∃ B ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ {c D M r Lanchor Lphase ε ε₀ amp : ℝ}, 0 < c → 0 ≤ D → 0 ≤ M → 0 < Lanchor →
        0 ≤ Lphase → 0 ≤ ε → 0 < ε₀ → 0 ≤ amp → ((1 + Lphase) ^ m)⁻¹ ≤ ε →
        Real.sqrt (B * D ^ 3) / (c * Lanchor) ^ m ≤ ε →
      ∀ (cell : Space) (e : ℝ → Space ≃L[ℝ] Space) (center corner : ℝ → Space),
        ContinuousOn (fun τ => (e τ).toContinuousLinearMap) (Icc a b) → ContinuousOn center (Icc a b) →
        (∀ τ ∈ Icc a b, ‖(e τ).toContinuousLinearMap‖ ≤ M ∧ LinearMap.det (e τ).toLinearEquiv.toLinearMap = 1) →
        (∀ y ∈ tsupport (fun x : Space => χ (chart.symm x)), ‖y‖ ≤ r) →
        (∀ τ ∈ Icc a b, tsupport (fun x : Space => χ (chart.symm x)) ⊆
          affinePosition scale (center τ) (e τ) ⁻¹' {x : Space | ∀ j, x j ∈ Ioc (corner τ j) (corner τ j + 1)}) →
      ∀ (Φ : V × ℝ → C³), ContinuousOn Φ (univ ×ˢ Icc a b) →
      let p := periodicSmoothConvectionMultipliers J
      let θ (τ : ℝ) (y : Space) := χ (chart.symm y) • complexPacketRealVelocity (Φ (chart.symm y, τ))
      (∀ τ ∈ Icc a b, Real.sqrt (6 * D) * Real.sqrt (∑ i : Fin 3, ∫ y, |e τ (θ τ y) i| ^ 2) ≤ amp) →
      (∀ i k, (∃ n ∈ periodicDyadicBandModes k, p i n ≠ 0) → 0 ≤ k ∧ periodicDyadicBandModes k ⊆ E) →
      (∀ k, (∃ n ∈ periodicDyadicBandModes k, p 2 n ≠ 0) →
        c * scale ≤ periodicDyadicScale k ∧ periodicDyadicScale k ≤ D * scale) →
      ∃ S₀ : Finset GridPhase, ∀ S : Finset GridPhase, S₀ ⊆ S →
        let A (i : Fin 3) := periodicConvectionActiveGridLabels (p i) S
        let Z (τ : ℝ) := A 2 \ periodicReceiverRootFarLabels scale (M * r) Lanchor (center τ) (A 2)
        let H (j : Bool) (τ : ℝ) := (Z τ).biUnion (fun z => periodicDiscreteConvectionInputCollar Lphase z (if j then A 1 else A 0))
        let U (τ : ℝ) (n : WaveVector) := velocityFourierCoeff (fun x => u (x, physicalTime scale origin τ)) n
        let g (τ : ℝ) := periodicSolenoidalSectionSignal E hE₀ (fun n => (frequencyMagnitude n : ℂ) • U τ n)
        let out (τ : ℝ) := affineHighOutputReceiver scale (e τ) (center τ) (θ τ)
        let v (τ : ℝ) (i : Fin 3) (n : WaveVector) := periodicDyadicOutputMultiplier (J i) n • U τ n
        let work (τ : ℝ) := (periodicConvectionWork E (v τ 0) (v τ 1)
          (fun n => periodicDyadicOutputMultiplier (J 2) n • lerayMode n (out τ n))).re
        IntegrableOn work (Ioc a b) ∧
        (∀ τ ∈ Icc a b, H false τ ⊆ A 0 ∧ H true τ ⊆ A 1) ∧
        ∀ τ ∈ Icc a b, |work τ| ≤
          (ε₀ + (scale⁻¹ * (ε * (C * amp))) * cellIntegral cell
            (gradientSquared (fun x => u (x, physicalTime scale origin τ)))) +
          (scale⁻¹ * (C * amp)) * (Real.sqrt (periodicDiscreteConvectionInputPower (H false τ) (g τ)) *
            Real.sqrt (periodicDiscreteConvectionInputPower (H true τ) (g τ))) := by
  obtain ⟨B, hB, C, hC, hBound⟩ := NavierStokes.exists_uniform_owned_smoothHigh_sampledCollarBound χ hχ hcχ m
  exact ⟨B, hB, C, hC, hBound hu hScale hab hTime E hE₀ J hPad⟩

end NavierStokes
