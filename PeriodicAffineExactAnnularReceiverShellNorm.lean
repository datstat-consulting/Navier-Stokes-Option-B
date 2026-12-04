import PeriodicAffineExactAnnularReceiverAnchor
import PeriodicAffineReceiverWeightedAnchorCharge

open MeasureTheory Set

namespace NavierStokes

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize

private theorem periodicSolenoidalSectionSignal_hardGate_eq_inter
    (E O : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (v : WaveVector → ComplexVelocity) (i : Fin 3) :
    periodicSolenoidalSectionSignal E hE₀ (fun n => (if n ∈ O then (1 : ℂ) else 0) • v n) i =
      periodicSolenoidalSectionSignal (E ∩ O) (fun h => hE₀ (Finset.mem_inter.mp h).1) v i := by
  apply Subtype.ext
  change periodicModeSynthesis E (fun n => lerayMode n ((if n ∈ O then (1 : ℂ) else 0) • v n) i) =
    periodicModeSynthesis (E ∩ O) (fun n => lerayMode n (v n) i)
  have hFilter : E ∩ O = E.filter (· ∈ O) := by ext n; simp
  rw [hFilter]
  unfold periodicModeSynthesis
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hn : n ∈ O
  · simp [hn]
  · simp [hn, lerayMode]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2600000 in
/-- The exact hard-annular output supplies the two weights used by the signed
    sampled work: an unrestricted receiver cap and an arbitrarily small far
    cap in a fixed spatial collar. -/
theorem exists_periodicAffineReceiver_exactAnnular_shellNorm_le
    {lo hi c D η : ℝ} (hlo : 0 < lo) (hhi : lo < hi) (hc : 0 < c) (hD : 0 ≤ D) (hη : 0 < η) :
    ∃ L > (0 : ℝ), ∃ scale₀ ≥ (1 : ℝ), ∀ scale ≥ scale₀, ∀ {ρ : ℝ},
      ∀ (O : Finset WaveVector),
        (∀ n ≠ 0, n ∈ O ↔ lo * scale ≤ frequencyMagnitude n ∧ frequencyMagnitude n ≤ hi * scale) →
      ∀ (center corner : Space) (e : Space ≃L[ℝ] Space), LinearMap.det e.toLinearEquiv.toLinearMap = 1 →
      ∀ {Ψ : Space → Space}, Continuous Ψ → HasCompactSupport Ψ →
        tsupport Ψ ⊆ affinePosition scale center e ⁻¹' {x : Space | ∀ j, x j ∈ Ioc (corner j) (corner j + 1)} →
        (∀ y ∈ tsupport Ψ, ‖e y‖ ≤ ρ) →
        ∀ (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (A : Finset GridPhase),
          (∀ z ∈ A, 0 ≤ z.1 ∧ c * scale ≤ periodicDyadicScale z.1 ∧ periodicDyadicScale z.1 ≤ D * scale ∧
            periodicDyadicBandModes z.1 ⊆ E) →
          let far := periodicReceiverRootFarLabels scale ρ L center A
          let f (i : Fin 3) := periodicSolenoidalSectionSignal E hE₀
            (fun n => (if n ∈ O then (1 : ℂ) else 0) • affineHighOutputReceiver scale e center Ψ n) i
          periodicDiscreteSmoothConvectionReceiverShellNorm far f ≤
            η * (Real.sqrt (6 * D) * (∫ y, ∑ j : Fin 3, |e (Ψ y) j|)) / scale ∧
          periodicDiscreteSmoothConvectionReceiverShellNorm A f ≤
            (Real.sqrt (6 * D) * Real.sqrt (∑ i : Fin 3, ∫ y, |e (Ψ y) i| ^ 2)) / scale := by
  obtain ⟨L, hL, scale₀, hscale₀, hFar⟩ :=
    exists_periodicAffineReceiver_exactAnnular_rootFarMass_le_tol hlo hhi hc hD (sq_pos_of_pos hη)
  refine ⟨L, hL, scale₀, hscale₀, ?_⟩
  intro scale hs ρ O hO center corner e hdet Ψ hΨ hΨC hcore hRadius E hE₀ A hA far f
  have hscale : 0 < scale := (zero_lt_one.trans_le hscale₀).trans_le hs
  have hfarSub : far ⊆ A := Finset.filter_subset _ _
  have hWeight (B : Finset GridPhase) (hB : B ⊆ A) : periodicDiscreteSmoothConvectionReceiverShellNorm B f ≤
      Real.sqrt (6 * (D * scale)) * Real.sqrt (periodicDiscreteConvectionInputPower B f) :=
    periodicDiscreteSmoothConvectionReceiverShellNorm_le_of_shell_upper B f (mul_nonneg hD hscale.le)
      (fun z hz => ⟨(hA z (hB hz)).1, (hA z (hB hz)).2.2.1⟩)
  let Q := ∫ y, ∑ j : Fin 3, |e (Ψ y) j|
  let uEnergy := ∑ i : Fin 3, ∫ y, |e (Ψ y) i| ^ 2
  have hQ : 0 ≤ Q := integral_nonneg (fun _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  have hFarPower : periodicDiscreteConvectionInputPower far f ≤ η ^ 2 * scale⁻¹ ^ 3 * Q ^ 2 :=
    hFar scale hs O hO center corner e hdet hΨ hΨC hcore hRadius E hE₀ A hA
  have hTotalPower : periodicDiscreteConvectionInputPower A f ≤ scale⁻¹ ^ 3 * uEnergy := by
    let v := affineHighOutputReceiver scale e center Ψ
    have hEq (i : Fin 3) : f i =
        periodicSolenoidalSectionSignal (E ∩ O) (fun h => hE₀ (Finset.mem_inter.mp h).1) v i :=
      periodicSolenoidalSectionSignal_hardGate_eq_inter E O hE₀ v i
    have h := sum_sq_norm_periodicDyadicDiscreteGaussianIsometry_affineOutputSignal_le
      (E ∩ O) (fun hn => hE₀ (Finset.mem_inter.mp hn).1) hscale e hdet center corner hΨ hcore A
    unfold periodicDiscreteConvectionInputPower
    simpa only [hEq] using h
  have hInv : 0 ≤ scale⁻¹ := inv_nonneg.mpr hscale.le
  have hScaleSqrt : Real.sqrt scale * Real.sqrt (scale⁻¹ ^ 3) = scale⁻¹ := by
    rw [← Real.sqrt_mul hscale.le, show scale * scale⁻¹ ^ 3 = scale⁻¹ ^ 2 by
      field_simp [hscale.ne'], Real.sqrt_sq hInv]
  have hScaleWeight : Real.sqrt (6 * (D * scale)) * Real.sqrt (scale⁻¹ ^ 3) = Real.sqrt (6 * D) * scale⁻¹ := by
    rw [← mul_assoc (6 : ℝ) D scale, Real.sqrt_mul (mul_nonneg (by norm_num) hD), mul_assoc, hScaleSqrt]
  constructor
  · calc
      _ ≤ Real.sqrt (6 * (D * scale)) * Real.sqrt (η ^ 2 * scale⁻¹ ^ 3 * Q ^ 2) :=
        (hWeight far hfarSub).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hFarPower) (Real.sqrt_nonneg _))
      _ = η * ((Real.sqrt (6 * (D * scale)) * Real.sqrt (scale⁻¹ ^ 3)) * Q) := by
        rw [Real.sqrt_mul (mul_nonneg (sq_nonneg η) (pow_nonneg hInv 3)), Real.sqrt_mul (sq_nonneg η),
          Real.sqrt_sq hη.le, Real.sqrt_sq hQ]
        ring
      _ = _ := by rw [hScaleWeight, div_eq_mul_inv]; ring
  · calc
      _ ≤ Real.sqrt (6 * (D * scale)) * Real.sqrt (scale⁻¹ ^ 3 * uEnergy) :=
        (hWeight A (fun _ hz => hz)).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hTotalPower) (Real.sqrt_nonneg _))
      _ = _ := by rw [Real.sqrt_mul (pow_nonneg hInv 3), ← mul_assoc, hScaleWeight, div_eq_mul_inv]; ring

#print axioms exists_periodicAffineReceiver_exactAnnular_shellNorm_le

end NavierStokes
