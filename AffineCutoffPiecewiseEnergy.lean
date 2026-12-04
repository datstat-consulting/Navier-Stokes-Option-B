import AffineCutoffEnergyBalance

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace NavierStokes

/-- Signed cutoff balances on a finite partition telescope with the
    actual residual and boundary work. The time integrals only use the
    almost-everywhere values, so no common force value at a switch is needed. -/
theorem affineCutoffEnergy_balance_of_finite_time_partition
    {χ : Space → ℝ} {F : ℝ → Space ≃L[ℝ] Space} {W v R : Velocity}
    {p : Pressure} {ν γ : ℝ} (τ : ℕ → ℝ) (hτ : Monotone τ) (N : ℕ) :
    let diss (t : ℝ) := ∫ x, χ x ^ 2 * affineOneFormDissipation (F t) W (x, t)
    let work (t : ℝ) := ∫ x, χ x ^ 2 * dotVelocity (affineSharp (F t) (W (x, t))) (R (x, t))
    let flux (t : ℝ) := ∫ x, affineCutoffBoundaryWork χ F W v p ν γ (x, t)
    IntervalIntegrable diss volume (τ 0) (τ N) →
    IntervalIntegrable work volume (τ 0) (τ N) →
    IntervalIntegrable flux volume (τ 0) (τ N) →
    (∀ j < N, affineCutoffEnergy χ F W (τ (j + 1)) + ν * (∫ t in τ j..τ (j + 1), diss t) =
      affineCutoffEnergy χ F W (τ j) + (∫ t in τ j..τ (j + 1), work t) +
        (∫ t in τ j..τ (j + 1), flux t)) →
    affineCutoffEnergy χ F W (τ N) + ν * (∫ t in τ 0..τ N, diss t) =
      affineCutoffEnergy χ F W (τ 0) + (∫ t in τ 0..τ N, work t) +
        (∫ t in τ 0..τ N, flux t) := by
  intro diss work flux hD hR hB hPiece
  have hSub {f : ℝ → ℝ} (hf : IntervalIntegrable f volume (τ 0) (τ N))
      {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) : IntervalIntegrable f volume (τ i) (τ j) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (hτ hij)).mpr
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hτ (Nat.zero_le N))).mp hf).mono_set
      (fun _ h => ⟨(hτ (Nat.zero_le i)).trans_lt h.1, h.2.trans (hτ hj)⟩)
  have hPrefix (k : ℕ) (hk : k ≤ N) :
      affineCutoffEnergy χ F W (τ k) + ν * (∫ t in τ 0..τ k, diss t) =
        affineCutoffEnergy χ F W (τ 0) + (∫ t in τ 0..τ k, work t) +
          (∫ t in τ 0..τ k, flux t) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hprev : k ≤ N := (Nat.le_succ k).trans hk
      have hj : k < N := lt_of_lt_of_le (Nat.lt_succ_self k) hk
      have hAdd {f : ℝ → ℝ} (hf : IntervalIntegrable f volume (τ 0) (τ N)) :
          (∫ t in τ 0..τ (k + 1), f t) =
            (∫ t in τ 0..τ k, f t) + (∫ t in τ k..τ (k + 1), f t) :=
        (intervalIntegral.integral_add_adjacent_intervals (hSub hf (Nat.zero_le k) hprev)
          (hSub hf (Nat.le_succ k) hk)).symm
      rw [hAdd hD, hAdd hR, hAdd hB, mul_add]
      linarith only [ih hprev, hPiece k hj]
  exact hPrefix N le_rfl

set_option maxHeartbeats 1200000 in
/-- Glue physical balances whose pressure and residual are represented
    separately on each time interval. Agreement on almost every slice
    identifies their work with the signed work of the full trajectory. -/
theorem affineCutoffEnergy_balance_of_piecewise_work
    {χ : Space → ℝ} {F : ℝ → Space ≃L[ℝ] Space} {W v R : Velocity} {p : Pressure}
    {ν γ : ℝ} (τ : ℕ → ℝ) (hτ : Monotone τ) (N : ℕ)
    (Rpiece : ℕ → Velocity) (ppiece : ℕ → Pressure) :
    let diss (t : ℝ) := ∫ x, χ x ^ 2 * affineOneFormDissipation (F t) W (x, t)
    let work (R₀ : Velocity) (t : ℝ) := ∫ x, χ x ^ 2 * dotVelocity (affineSharp (F t) (W (x, t))) (R₀ (x, t))
    let flux (p₀ : Pressure) (t : ℝ) := ∫ x, affineCutoffBoundaryWork χ F W v p₀ ν γ (x, t)
    (∀ j < N, ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioc (τ j) (τ (j + 1)))),
      ∀ᵐ x ∂(volume : Measure Space),
        (χ x ≠ 0 → Rpiece j (x, t) = R (x, t)) ∧ ppiece j (x, t) = p (x, t)) →
    IntervalIntegrable diss volume (τ 0) (τ N) →
    IntervalIntegrable (work R) volume (τ 0) (τ N) →
    IntervalIntegrable (flux p) volume (τ 0) (τ N) →
    (∀ j < N, affineCutoffEnergy χ F W (τ (j + 1)) + ν * (∫ t in τ j..τ (j + 1), diss t) =
      affineCutoffEnergy χ F W (τ j) + (∫ t in τ j..τ (j + 1), work (Rpiece j) t) +
        (∫ t in τ j..τ (j + 1), flux (ppiece j) t)) →
    affineCutoffEnergy χ F W (τ N) + ν * (∫ t in τ 0..τ N, diss t) =
      affineCutoffEnergy χ F W (τ 0) + (∫ t in τ 0..τ N, work R t) + (∫ t in τ 0..τ N, flux p t) := by
  intro diss work flux hMatch hD hWork hFlux hLocal
  refine affineCutoffEnergy_balance_of_finite_time_partition τ hτ N hD hWork hFlux ?_
  intro j hj
  have hjτ : τ j ≤ τ (j + 1) := hτ (Nat.le_succ j)
  have hWorkEq : (∫ t in τ j..τ (j + 1), work (Rpiece j) t) = ∫ t in τ j..τ (j + 1), work R t := by
    simp only [intervalIntegral.integral_of_le hjτ]
    apply integral_congr_ae
    filter_upwards [hMatch j hj] with t ht
    apply integral_congr_ae
    filter_upwards [ht] with x hx
    by_cases h : χ x = 0
    · simp [h]
    · rw [hx.1 h]
  have hFluxEq : (∫ t in τ j..τ (j + 1), flux (ppiece j) t) = ∫ t in τ j..τ (j + 1), flux p t := by
    simp only [intervalIntegral.integral_of_le hjτ]
    apply integral_congr_ae
    filter_upwards [hMatch j hj] with t ht
    apply integral_congr_ae
    exact ht.mono fun _ hx => affineCutoffBoundaryWork_congr_pressure χ F W v ν γ hx.2
  rw [← hWorkEq, ← hFluxEq]
  exact hLocal j hj

set_option maxHeartbeats 1600000 in
/-- Apply the physical energy identity on each piece of a finite
    momentum partition. The pressure and force need only match their
    global representatives almost everywhere on that piece. -/
theorem affineCutoffEnergy_balance_of_piecewise_momentum
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {F : ℝ → Space ≃L[ℝ] Space} {W v R : Velocity} {p : Pressure}
    {ν γ : ℝ} (τ : ℕ → ℝ) (hτ : Monotone τ) (N : ℕ)
    (hW : ContDiff ℝ ∞ W) (hv : ContDiff ℝ ∞ v)
    (F' : ℕ → ℝ → Space →L[ℝ] Space)
    (Rpiece : ℕ → Velocity) (ppiece : ℕ → Pressure) :
    let J (j : ℕ) := Icc (τ j) (τ (j + 1))
    let μ (j : ℕ) := (volume : Measure ℝ).restrict (Ioc (τ j) (τ (j + 1)))
    let diss (t : ℝ) := ∫ x, χ x ^ 2 * affineOneFormDissipation (F t) W (x, t)
    let work (t : ℝ) := ∫ x, χ x ^ 2 * dotVelocity (affineSharp (F t) (W (x, t))) (R (x, t))
    let flux (t : ℝ) := ∫ x, affineCutoffBoundaryWork χ F W v p ν γ (x, t)
    (∀ j < N, ContinuousOn (Rpiece j) (univ ×ˢ J j)) →
    (∀ j < N, ContinuousOn (ppiece j) (univ ×ˢ J j) ∧
      ContinuousOn (spatialPressureGradient (ppiece j)) (univ ×ˢ J j) ∧
      ∀ t ∈ J j, ContDiff ℝ ∞ (fun x => ppiece j (x, t))) →
    (∀ j < N, ∀ᵐ t ∂μ j, ∀ᵐ x ∂(volume : Measure Space),
      (χ x ≠ 0 → Rpiece j (x, t) = R (x, t)) ∧ ppiece j (x, t) = p (x, t)) →
    (∀ j < N, ∀ t ∈ J j,
      HasDerivWithinAt (fun r => (F r).toContinuousLinearMap) (F' j t) (J j) t) →
    (∀ t ∈ Icc (τ 0) (τ N), ∀ x, spatialDivergence (fun y => v (y, t)) x = 0) →
    (∀ t ∈ Icc (τ 0) (τ N), ∀ x,
      spatialDivergence (fun y => affineSharp (F t) (W (y, t))) x = 0) →
    (∀ j < N, ∀ t ∈ J j, ∀ x, HasDerivWithinAt (fun r => W (x, r))
      (spatialTranspose (F' j t) (spatialTranspose (F t).symm.toContinuousLinearMap (W (x, t))) +
        (ν • affineDiffusion (F t) W (x, t) - spatialFDeriv W (x, t) (v (x, t)) -
          γ • spatialPressureGradient (ppiece j) (x, t) + Rpiece j (x, t))) (J j) t) →
    IntervalIntegrable diss volume (τ 0) (τ N) →
    IntervalIntegrable work volume (τ 0) (τ N) →
    IntervalIntegrable flux volume (τ 0) (τ N) →
    affineCutoffEnergy χ F W (τ N) + ν * (∫ t in τ 0..τ N, diss t) =
      affineCutoffEnergy χ F W (τ 0) + (∫ t in τ 0..τ N, work t) +
        (∫ t in τ 0..τ N, flux t) := by
  intro J μ diss work flux hR hp hMatch hF hdiv hsharp hEq hD hWork hFlux
  refine affineCutoffEnergy_balance_of_piecewise_work τ hτ N Rpiece ppiece hMatch hD hWork hFlux ?_
  intro j hj
  have hjτ : τ j ≤ τ (j + 1) := hτ (Nat.le_succ j)
  have hSubset : J j ⊆ Icc (τ 0) (τ N) := fun _ ht =>
    ⟨(hτ (Nat.zero_le j)).trans ht.1, ht.2.trans (hτ hj)⟩
  obtain ⟨hpJ, hpGrad, hpSlice⟩ := hp j hj
  exact affineCutoffEnergy_balance_of_spatiallySmoothPressure hjτ hχ hχc hW hv
    (hR j hj) hpJ hpGrad hpSlice (hF j hj) (fun t ht => hdiv t (hSubset ht))
    (fun t ht => hsharp t (hSubset ht)) (hEq j hj)

end NavierStokes
