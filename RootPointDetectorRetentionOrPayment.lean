import RootPointDetectorGuardDebit

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
local notation "Field" => 𝓢(V, C³)
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxHeartbeats 3800000 in
/-- The exact point-section read survives the root cutoff or the added
    modes of its preassigned guard give a comparable earlier payment.
    The paid interval ends at its own first hit, at or before the point time. -/
theorem SolvesOn.exists_rootPointDetector_retained_or_guard_payment_uniform
    {T ν reset C upper charge : ℝ} {u₀ : Space → Space} {u : Velocity} {π : Pressure}
    (hu : SolvesOn (before T) ν u₀ u π) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hReset : reset ∈ Ico 0 T) (hC : 0 < C)
    (hUpper : 0 < upper) (hCharge : 0 < charge) (base : Space)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (φ : Fin 3 → Field) (hφ : ∀ i y, φ i y = complexAffineVelocity (complexPacketRealVelocity (φ i y))) :
    ∃ r > (0 : ℝ), ∃ R ≥ r, ∃ ψ : Fin 3 → Field,
      let K : Set V := {ξ | r ≤ ‖ξ‖} ∩ Metric.closedBall 0 R
      let B := 1 + ∑ i, ‖(ψ i).toLp 2 vol‖
      IsCompact K ∧ (∀ i, (ψ i).toLp 2 vol ∈ packetFourierBand K) ∧
      ∀ lo hi : ℝ, 0 < lo → lo ≤ hi → ∃ δ > (0 : ℝ), ∃ Λ ≥ (1 : ℝ),
      ∀ {a q : ℝ}, 0 < a → Λ ≤ lo * a → reset ≤ q → q < T →
      ∀ {S O : Finset WaveVector}, S ⊆ O → (∀ k, -k ∈ S ↔ k ∈ S) →
        (∀ k, -k ∈ O ↔ k ∈ O) →
        (∀ k ∈ O, 4 * (lo * a) ≤ frequencyMagnitude k ∧ frequencyMagnitude k ≤ 4 * (hi * a)) →
      ∀ (center corner : Space) (F : Space ≃L[ℝ] Space),
        LinearMap.det F.toLinearEquiv.toLinearMap = 1 → ‖spatialTranspose F.toContinuousLinearMap‖ ≤ C →
      ∀ (η : V → ℝ), Continuous η → (∀ y, |η y| ≤ 1) → (∀ y, χ y ≠ 0 → η y = 1) →
        tsupport (fun y : Space => η (chart.symm y)) ⊆ affinePosition a center F ⁻¹'
          {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)} →
      ∀ (p : V → ℝ) (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1), (∀ ξ ∈ K, p ξ = 1) →
      ∀ (U UO US small : Packet),
        let w (x : Space) := u (x, q)
        let pull (f : Space → Space) (y : V) := a⁻¹ • spatialTranspose F.toContinuousLinearMap
          (f (affinePosition a center F (chart y)))
        (∀ᵐ y ∂vol, U y = complexAffineVelocity (η y • pull w y)) →
        (∀ᵐ y ∂vol, UO y = complexAffineVelocity (η y • pull (periodicTerminalAnnularVelocity O w) y)) →
        (∀ᵐ y ∂vol, US y = complexAffineVelocity (η y • pull (periodicTerminalAnnularVelocity S w) y)) →
        (∀ᵐ y ∂vol, small y = complexAffineVelocity (χ y • pull (periodicTerminalAnnularVelocity S w) y)) →
        a * ∑ k ∈ O, velocityModeEnergy w k ≤ upper ^ 2 →
        Real.sqrt (∫ ξ : V, ‖(p ξ : ℂ) • (𝓕 (U - UO) : Packet) ξ‖ ^ 2 ∂vol) ≤ charge / (8 * B) →
      ∀ i, charge ≤ |(⟪small, (φ i).toLp 2 vol⟫_ℂ).re| →
        charge / 4 ≤ |(⟪U, (ψ i).toLp 2 vol⟫_ℂ).re| ∨
        ∃ j : ℤ, ∃ v : PaidStoppingInterval (dissipationMeasure T ν base u) T (annularCorePayment ν δ),
          reset < v.left ∧ v.right ≤ q ∧ lo * a ≤ v.scale ∧ v.scale ≤ 4 * (hi * a) ∧
          v.scale = periodicDyadicScale j ∧
          δ ^ 2 = v.scale * ∑ k ∈ periodicDyadicBandModes j, velocityModeEnergy (fun x => u (x, v.right)) k ∧
          v.scale ^ 2 * (v.right - v.left) ≤ Real.log 2 / ν := by
  classical
  let A := Real.sqrt 3 * C
  have hA : 0 < A := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hC
  obtain ⟨r, hr, R, hR, ψ, hK, hψ, hRead⟩ :=
    exists_annularRootDetector_of_rematched_cutoff χ hχ hχc φ hφ hCharge (mul_pos hA hUpper)
  let B := 1 + ∑ i, ‖(ψ i).toLp 2 vol‖
  have hB : 0 < B := by dsimp only [B]; positivity
  let ε := charge / (8 * B)
  have hε : 0 < ε := div_pos hCharge (by positivity)
  refine ⟨r, hr, R, hR, ψ, hK, fun i => (hψ i).2, ?_⟩
  intro lo hi hlo hhi
  let b := ε / A
  let δ := lo * b / Real.sqrt (8 * hi)
  have hhi' := hlo.trans_le hhi
  have hδ : 0 < δ := div_pos (mul_pos hlo (div_pos hε hA)) (Real.sqrt_pos.mpr (by positivity))
  have hBudget : 128 * hi * δ ^ 2 ≤ 16 * lo ^ 2 * b ^ 2 := by
    dsimp only [δ]
    rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ 8 * hi), mul_pow]
    apply le_of_eq
    field_simp [hhi'.ne']
    <;> ring
  obtain ⟨M, hM, hAlternative⟩ :=
    hu.exists_annular_energyCap_or_comparable_paid_interval hν hmean hReset hlo hhi hδ hBudget base
  obtain ⟨N, _, hSmall⟩ := hu.exists_small_band_reset hReset (sq_pos_of_pos hδ)
  refine ⟨δ, hδ, max M N, hM.trans (le_max_left _ _), ?_⟩
  intro a q ha hLarge hRq hq S O hSO hS hO hModes center corner F hdet hF η hη hη₁ hPlateau hCell
    p hp hb hOne U UO US small w pull _hU hUO hUS hsmall hCap hExterior i hPoint
  have hLargeM := (le_max_left M N).trans hLarge
  have hRem (k : WaveVector) (hk : k ∈ O \ S) := hModes k (Finset.mem_sdiff.mp hk).1
  rcases hAlternative hLargeM hRq hq (O \ S) hRem with hIn | ⟨j, v, hvLeft, hvRight, hvLo, hvHi, hvScale, hvHit⟩
  · left
    have hw := hu.smoothPeriodicSolenoidal_slice (show q ∈ Ico 0 T from ⟨hReset.1.trans hRq, hq⟩)
    have hEnergy : a * cellEnergy corner (periodicTerminalAnnularVelocity S w) ≤ upper ^ 2 := by
      rw [cellEnergy_periodicTerminalAnnularVelocity_eq_sum_modeEnergy hw corner S hS]
      exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hSO
        (fun k _ _ => velocityModeEnergy_nonneg w k)) ha.le).trans hCap
    have hCut := norm_sq_recordedAffine_cutoffSlice_le_cellEnergy ha center corner F hdet hF
      (periodicTerminalAnnularVelocity S w) (smooth_periodicTerminalAnnularVelocity _ _).continuous
      η hη hη₁ hCell US hUS
    have hAsq : A ^ 2 = 3 * C ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have hUSnorm : ‖US‖ ≤ A * upper := by
      apply le_of_sq_le_sq _ (mul_nonneg hA.le hUpper.le)
      rw [mul_pow, hAsq]
      exact hCut.trans (mul_le_mul_of_nonneg_left hEnergy (by positivity))
    let vs (y : V) := complexAffineVelocity (pull (periodicTerminalAnnularVelocity S w) y)
    have hs : ∀ᵐ y ∂vol, small y = (χ y : ℂ) • vs y := by
      filter_upwards [hsmall] with y hy
      rw [hy]
      change complexAffineVelocityCLM (χ y • pull (periodicTerminalAnnularVelocity S w) y) = (χ y : ℂ) • vs y
      rw [map_smul]
      apply PiLp.ext
      intro j
      change χ y • vs y j = (χ y : ℂ) * vs y j
      exact Complex.real_smul
    have ht : ∀ᵐ y ∂vol, US y = (η y : ℂ) • vs y := by
      filter_upwards [hUS] with y hy
      rw [hy]
      change complexAffineVelocityCLM (η y • pull (periodicTerminalAnnularVelocity S w) y) = (η y : ℂ) • vs y
      rw [map_smul]
      apply PiLp.ext
      intro j
      change η y • vs y j = (η y : ℂ) * vs y j
      exact Complex.real_smul
    have hWide := hRead η hPlateau vs small US hs ht hUSnorm i hPoint
    have hDebit := abs_re_inner_rootPointDetector_sub_le_guardDebit ha center corner F hdet hF
      η hη hη₁ hCell hw hSO hS hO p hp hb hOne U UO US ((ψ i).toLp 2 vol) (hψ i).2 hUO hUS
    have hRemCap := hIn q ⟨hRq, le_rfl⟩
    have hb₀ : 0 ≤ b := div_nonneg hε.le hA.le
    have hInterior : Real.sqrt (3 * C ^ 2 * (a * ∑ k ∈ O \ S, velocityModeEnergy w k)) ≤ ε := by
      rw [← hAsq]
      calc
        _ ≤ Real.sqrt (A ^ 2 * b ^ 2) := Real.sqrt_le_sqrt
          (mul_le_mul_of_nonneg_left hRemCap (sq_nonneg A))
        _ = A * b := by rw [← mul_pow, Real.sqrt_sq (mul_nonneg hA.le hb₀)]
        _ = ε := by dsimp only [b]; field_simp [hA.ne']
    have hNorm : ‖(ψ i).toLp 2 vol‖ ≤ B :=
      (Finset.single_le_sum (fun j _ => norm_nonneg ((ψ j).toLp 2 vol)) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left zero_le_one)
    have hError : |(⟪U, (ψ i).toLp 2 vol⟫_ℂ).re - (⟪US, (ψ i).toLp 2 vol⟫_ℂ).re| ≤ charge / 4 := by
      refine hDebit.trans ((mul_le_mul (add_le_add hExterior hInterior) hNorm (norm_nonneg _) (by positivity)).trans_eq ?_)
      change (ε + ε) * B = charge / 4
      dsimp only [ε]
      field_simp [hB.ne']
      norm_num
    have hDiff := (le_abs_self _).trans (abs_abs_sub_abs_le_abs_sub
      (⟪US, (ψ i).toLp 2 vol⟫_ℂ).re (⟪U, (ψ i).toLp 2 vol⟫_ℂ).re)
    rw [abs_sub_comm (⟪US, (ψ i).toLp 2 vol⟫_ℂ).re] at hDiff
    linarith only [hWide, hError, hDiff]
  · right
    have hjPos := periodicDyadicScale_pos j
    have hjLo : lo * a ≤ periodicDyadicScale j := hvLo.trans_eq hvScale
    have hjHi : periodicDyadicScale j ≤ 4 * (hi * a) := hvScale.symm.trans_le hvHi
    have hjLarge : N ≤ periodicDyadicScale j := ((le_max_right M N).trans hLarge).trans hjLo
    have hjOne : 1 ≤ periodicDyadicScale j := (hM.trans hLargeM).trans hjLo
    have hjReset := (hSmall (periodicDyadicScale j) (periodicDyadicBandModes j) hjLarge
      (fun k hk => (mem_periodicDyadicBandModes.mp hk).1.le)).trans_le (div_le_self (sq_nonneg δ) hjOne)
    have hjHit : δ ^ 2 ≤ periodicDyadicScale j *
        ∑ k ∈ periodicDyadicBandModes j, velocityModeEnergy (fun x => u (x, v.right)) k :=
      le_of_eq (by simpa only [hvScale] using hvHit)
    obtain ⟨v', hvLeft', hvRight', hvScale', hvHit', _, hvWidth'⟩ :=
      hu.exists_paid_annular_core_interval_of_small_reset_with_prefix hmean hν hjPos hδ hReset.1
        (hvLeft.trans v.leftLtRight).le (hvRight.trans_lt hq) (periodicDyadicBandModes j)
        (periodicDyadicBandModes_zero_notMem j) (fun k hk => (mem_periodicDyadicBandModes.mp hk).1.le)
        (fun k hk => (mem_periodicDyadicBandModes.mp hk).2.le) base hjReset hjHit
    refine ⟨j, v', hvLeft', hvRight'.trans hvRight, hjLo.trans_eq hvScale'.symm,
      hvScale'.trans_le hjHi, hvScale', ?_, ?_⟩
    · simpa only [hvScale'] using hvHit'
    · simpa only [hvScale'] using hvWidth'


/-- Specialization to a guard with fixed lower and upper frequency ratios. -/
theorem SolvesOn.exists_rootPointDetector_retained_or_guard_payment
    {T ν reset lo hi C upper charge : ℝ} {u₀ : Space → Space} {u : Velocity} {π : Pressure}
    (hu : SolvesOn (before T) ν u₀ u π) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hReset : reset ∈ Ico 0 T) (hlo : 0 < lo) (hhi : lo ≤ hi) (hC : 0 < C)
    (hUpper : 0 < upper) (hCharge : 0 < charge) (base : Space)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (φ : Fin 3 → Field) (hφ : ∀ i y, φ i y = complexAffineVelocity (complexPacketRealVelocity (φ i y))) :
    ∃ r > (0 : ℝ), ∃ R ≥ r, ∃ ψ : Fin 3 → Field, ∃ δ > (0 : ℝ), ∃ Λ ≥ (1 : ℝ),
      let K : Set V := {ξ | r ≤ ‖ξ‖} ∩ Metric.closedBall 0 R
      let B := 1 + ∑ i, ‖(ψ i).toLp 2 vol‖
      IsCompact K ∧ (∀ i, (ψ i).toLp 2 vol ∈ packetFourierBand K) ∧
      ∀ {a q : ℝ}, 0 < a → Λ ≤ lo * a → reset ≤ q → q < T →
      ∀ {S O : Finset WaveVector}, S ⊆ O → (∀ k, -k ∈ S ↔ k ∈ S) →
        (∀ k, -k ∈ O ↔ k ∈ O) →
        (∀ k ∈ O, 4 * (lo * a) ≤ frequencyMagnitude k ∧ frequencyMagnitude k ≤ 4 * (hi * a)) →
      ∀ (center corner : Space) (F : Space ≃L[ℝ] Space),
        LinearMap.det F.toLinearEquiv.toLinearMap = 1 → ‖spatialTranspose F.toContinuousLinearMap‖ ≤ C →
      ∀ (η : V → ℝ), Continuous η → (∀ y, |η y| ≤ 1) → (∀ y, χ y ≠ 0 → η y = 1) →
        tsupport (fun y : Space => η (chart.symm y)) ⊆ affinePosition a center F ⁻¹'
          {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)} →
      ∀ (p : V → ℝ) (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1), (∀ ξ ∈ K, p ξ = 1) →
      ∀ (U UO US small : Packet),
        let w (x : Space) := u (x, q)
        let pull (f : Space → Space) (y : V) := a⁻¹ • spatialTranspose F.toContinuousLinearMap
          (f (affinePosition a center F (chart y)))
        (∀ᵐ y ∂vol, U y = complexAffineVelocity (η y • pull w y)) →
        (∀ᵐ y ∂vol, UO y = complexAffineVelocity (η y • pull (periodicTerminalAnnularVelocity O w) y)) →
        (∀ᵐ y ∂vol, US y = complexAffineVelocity (η y • pull (periodicTerminalAnnularVelocity S w) y)) →
        (∀ᵐ y ∂vol, small y = complexAffineVelocity (χ y • pull (periodicTerminalAnnularVelocity S w) y)) →
        a * ∑ k ∈ O, velocityModeEnergy w k ≤ upper ^ 2 →
        Real.sqrt (∫ ξ : V, ‖(p ξ : ℂ) • (𝓕 (U - UO) : Packet) ξ‖ ^ 2 ∂vol) ≤ charge / (8 * B) →
      ∀ i, charge ≤ |(⟪small, (φ i).toLp 2 vol⟫_ℂ).re| →
        charge / 4 ≤ |(⟪U, (ψ i).toLp 2 vol⟫_ℂ).re| ∨
        ∃ j : ℤ, ∃ v : PaidStoppingInterval (dissipationMeasure T ν base u) T (annularCorePayment ν δ),
          reset < v.left ∧ v.right ≤ q ∧ lo * a ≤ v.scale ∧ v.scale ≤ 4 * (hi * a) ∧
          v.scale = periodicDyadicScale j ∧
          δ ^ 2 = v.scale * ∑ k ∈ periodicDyadicBandModes j, velocityModeEnergy (fun x => u (x, v.right)) k ∧
          v.scale ^ 2 * (v.right - v.left) ≤ Real.log 2 / ν := by
  obtain ⟨r, hr, R, hR, ψ, hK, hψ, hNext⟩ :=
    hu.exists_rootPointDetector_retained_or_guard_payment_uniform hν hmean hReset hC hUpper hCharge base χ hχ hχc φ hφ
  obtain ⟨δ, hδ, Λ, hΛ, hRead⟩ := hNext lo hi hlo hhi
  exact ⟨r, hr, R, hR, ψ, δ, hδ, Λ, hΛ, hK, hψ, hRead⟩

#print axioms SolvesOn.exists_rootPointDetector_retained_or_guard_payment
#print axioms SolvesOn.exists_rootPointDetector_retained_or_guard_payment_uniform

end NavierStokes
