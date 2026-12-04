import PeriodicAffineReceiverAnchorCharge
import PeriodicDiscreteSmoothConvectionCollarBound

open MeasureTheory Set

namespace NavierStokes

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- The actual receiver coefficients gain a single square-root scale
    factor when summed over the retained shells. -/
theorem periodicDiscreteSmoothConvectionReceiverShellNorm_le_of_shell_upper
    (A : Finset GridPhase) (f : Fin 3 → PeriodicMeanZeroL2) {U : ℝ} (hU : 0 ≤ U)
    (hA : ∀ z ∈ A, 0 ≤ z.1 ∧ periodicDyadicScale z.1 ≤ U) :
    periodicDiscreteSmoothConvectionReceiverShellNorm A f ≤
      Real.sqrt (6 * U) * Real.sqrt (periodicDiscreteConvectionInputPower A f) := by
  let K := A.image Sigma.fst
  let S (q : Fin 3 × ℤ) := Real.sqrt (periodicDyadicScale q.2)
  let N (q : Fin 3 × ℤ) := periodicDiscreteConvectionShellCoefficientNorm A q.2 (f q.1)
  have hK (k : ℤ) (hk : k ∈ K) : 0 ≤ k ∧ periodicDyadicScale k ≤ U := by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hk
    exact hA z hz
  have hScale := sum_periodicDyadicScale_le_two_mul_of_le K hU (fun k hk => (hK k hk).1)
    (fun k hk => (hK k hk).2)
  have hCS := Real.sum_mul_le_sqrt_mul_sqrt ((Finset.univ : Finset (Fin 3)) ×ˢ K) S N
  simp only [Finset.sum_product] at hCS
  have hS (k : ℤ) : (Real.sqrt (periodicDyadicScale k)) ^ 2 = periodicDyadicScale k :=
    Real.sq_sqrt (periodicDyadicScale_pos k).le
  have hSums : (∑ _i : Fin 3, ∑ k ∈ K, (Real.sqrt (periodicDyadicScale k)) ^ 2) =
      3 * (∑ k ∈ K, periodicDyadicScale k) := by
    simp only [hS, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  change periodicDiscreteSmoothConvectionReceiverShellNorm A f ≤
    Real.sqrt (∑ _i : Fin 3, ∑ k ∈ K, (Real.sqrt (periodicDyadicScale k)) ^ 2) *
      Real.sqrt (∑ i : Fin 3, ∑ k ∈ K, periodicDiscreteConvectionShellCoefficientNorm A k (f i) ^ 2) at hCS
  rw [hSums, sum_sq_periodicDiscreteConvectionShellCoefficientNorm_eq_receiverMass] at hCS
  have hWeight : 3 * (∑ k ∈ K, periodicDyadicScale k) ≤ 6 * U :=
    (mul_le_mul_of_nonneg_left hScale (by norm_num)).trans_eq (by ring)
  exact hCS.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hWeight) (Real.sqrt_nonneg _))

/-- The inverse root scale remains after the receiver shell sum. The
    far receiver has the additional inverse power of root distance. -/
theorem exists_periodicAffineCutoffAdjoint_rootOutputShellNorm_ratio_le (m : ℕ)
    (χ : V → ℝ) (hχ : Continuous χ) (hcχ : HasCompactSupport χ) :
    ∃ B ≥ (0 : ℝ), ∀ {scale c D M r L : ℝ}, 0 < scale → 0 < c → 0 ≤ D → 0 ≤ M → 0 < L →
      ∀ (center corner : Space) (e : Space ≃L[ℝ] Space),
        ‖e.toContinuousLinearMap‖ ≤ M → LinearMap.det e.toLinearEquiv.toLinearMap = 1 →
        (∀ y ∈ tsupport (fun x : Space => χ (chart.symm x)), ‖y‖ ≤ r) →
        tsupport (fun x : Space => χ (chart.symm x)) ⊆ affinePosition scale center e ⁻¹'
          {x : Space | ∀ j, x j ∈ Ioc (corner j) (corner j + 1)} →
      ∀ {I : Set ℝ} (Φ : V × ℝ → C³), ContinuousOn Φ (univ ×ˢ I) → ∀ t ∈ I,
      ∀ (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (A : Finset GridPhase),
        (∀ z ∈ A, 0 ≤ z.1 ∧ c * scale ≤ periodicDyadicScale z.1 ∧ periodicDyadicScale z.1 ≤ D * scale ∧
          periodicDyadicBandModes z.1 ⊆ E) →
      let Ψ (y : Space) := χ (chart.symm y) • complexPacketRealVelocity (Φ (chart.symm y, t))
      let f (i : Fin 3) := periodicSolenoidalSectionSignal E hE₀ (affineHighOutputReceiver scale e center Ψ) i
      let far := periodicReceiverRootFarLabels scale (M * r) L center A
      let amp := Real.sqrt (6 * D) * Real.sqrt (∑ i : Fin 3, ∫ y, |e (Ψ y) i| ^ 2)
      periodicDiscreteSmoothConvectionReceiverShellNorm far f ≤
        (Real.sqrt (B * D ^ 3) / (c * L) ^ m) * (amp / scale) ∧
      periodicDiscreteSmoothConvectionReceiverShellNorm A f ≤ amp / scale := by
  obtain ⟨B, hB, hRoot⟩ := exists_periodicAffineCutoffAdjoint_rootOutput_ratio_le m χ hχ hcχ
  refine ⟨B, hB, ?_⟩
  intro scale c D M r L hScale hc hD hM hL center corner e he hdet hRad hCore I Φ hΦ t ht
    E hE₀ A hA Ψ f far amp
  let energy := ∑ i : Fin 3, ∫ y, |e (Ψ y) i| ^ 2
  let rBound := Real.sqrt (6 * (D * scale))
  let ratio := Real.sqrt (B * D ^ 3) / (c * L) ^ m
  obtain ⟨hFar, hAenergy⟩ := hRoot hScale hc hD hM hL center corner e he hdet hRad hCore Φ hΦ t ht E hE₀ A hA
  change Real.sqrt (periodicDiscreteConvectionInputPower far f) ≤ ratio * Real.sqrt (scale⁻¹ ^ 3 * energy) at hFar
  change Real.sqrt (periodicDiscreteConvectionInputPower A f) ≤ Real.sqrt (scale⁻¹ ^ 3 * energy) at hAenergy
  have hSub : far ⊆ A := Finset.filter_subset _ _
  have hU : 0 ≤ D * scale := mul_nonneg hD hScale.le
  have hWin (K : Finset GridPhase) (hK : K ⊆ A) (z : GridPhase) (hz : z ∈ K) :
      0 ≤ z.1 ∧ periodicDyadicScale z.1 ≤ D * scale :=
    ⟨(hA z (hK hz)).1, (hA z (hK hz)).2.2.1⟩
  have hShell (K : Finset GridPhase) (hK : K ⊆ A) :
      periodicDiscreteSmoothConvectionReceiverShellNorm K f ≤
        rBound * Real.sqrt (periodicDiscreteConvectionInputPower K f) :=
    periodicDiscreteSmoothConvectionReceiverShellNorm_le_of_shell_upper K f hU (hWin K hK)
  have hInv : 0 ≤ scale⁻¹ := inv_nonneg.mpr hScale.le
  have hScaleSqrt : Real.sqrt scale * Real.sqrt (scale⁻¹ ^ 3) = scale⁻¹ := by
    rw [← Real.sqrt_mul hScale.le, show scale * scale⁻¹ ^ 3 = scale⁻¹ ^ 2 by
      field_simp [hScale.ne'], Real.sqrt_sq hInv]
  have hAmp : rBound * Real.sqrt (scale⁻¹ ^ 3 * energy) = amp / scale := by
    change Real.sqrt (6 * (D * scale)) * Real.sqrt (scale⁻¹ ^ 3 * energy) = _
    rw [← mul_assoc (6 : ℝ) D scale, Real.sqrt_mul (mul_nonneg (by norm_num) hD),
      Real.sqrt_mul (pow_nonneg hInv _)]
    calc
      _ = Real.sqrt (6 * D) * (Real.sqrt scale * Real.sqrt (scale⁻¹ ^ 3)) * Real.sqrt energy := by ring
      _ = _ := by
        rw [hScaleSqrt]
        change _ = (Real.sqrt (6 * D) * Real.sqrt energy) / scale
        rw [div_eq_mul_inv]
        ring
  constructor
  · calc
      _ ≤ rBound * (ratio * Real.sqrt (scale⁻¹ ^ 3 * energy)) :=
        (hShell far hSub).trans (mul_le_mul_of_nonneg_left hFar (Real.sqrt_nonneg _))
      _ = ratio * (rBound * Real.sqrt (scale⁻¹ ^ 3 * energy)) := by ring
      _ = _ := by rw [hAmp]
  · exact ((hShell A (fun _ hz => hz)).trans
      (mul_le_mul_of_nonneg_left hAenergy (Real.sqrt_nonneg _))).trans_eq hAmp

end NavierStokes
