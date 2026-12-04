import PeriodicDiscreteSmoothGradientAnchor
import PeriodicAffineReceiverWeightedAnchorCharge

open MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

private theorem sdiff_sdiff_of_subset {A B : Finset GridPhase} (hBA : B ⊆ A) : A \ (A \ B) = B := by
  ext z
  simp only [Finset.mem_sdiff]
  constructor
  · rintro ⟨hz, h⟩
    by_contra hzB
    exact h ⟨hz, hzB⟩
  · intro hz
    exact ⟨hBA hz, fun h => h.2 hz⟩

/-- The actual cutoff-adjoint receiver supplies both output charges of
    the signed smooth-gated work on the same padded Fourier canvas. -/
theorem exists_periodicAffineCutoffAdjoint_smoothGradientAnchor_error_and_near_le (m : ℕ)
    (χ : V → ℝ) (hχ : Continuous χ) (hcχ : HasCompactSupport χ) :
    ∃ B ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ {scale c D M r Lanchor Lphase ε : ℝ}, 0 < scale → 0 < c → 0 ≤ D → 0 ≤ M → 0 < Lanchor →
        0 ≤ Lphase → 0 ≤ ε → ((1 + Lphase) ^ m)⁻¹ ≤ ε →
        Real.sqrt (B * D ^ 3) / (c * Lanchor) ^ m ≤ ε →
      ∀ (center corner : Space) (e : Space ≃L[ℝ] Space),
        ‖e.toContinuousLinearMap‖ ≤ M → LinearMap.det e.toLinearEquiv.toLinearMap = 1 →
        (∀ y ∈ tsupport (fun x : Space => χ (chart.symm x)), ‖y‖ ≤ r) →
        tsupport (fun x : Space => χ (chart.symm x)) ⊆ affinePosition scale center e ⁻¹'
          {x : Space | ∀ j, x j ∈ Ioc (corner j) (corner j + 1)} →
      ∀ {I : Set ℝ} (Φ : V × ℝ → C³), ContinuousOn Φ (univ ×ˢ I) → ∀ t ∈ I,
      ∀ (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (J : Fin 3 → Finset ℤ),
        (∀ i n, n ∉ E → periodicDyadicOutputMultiplier (J i) n = 0) →
      ∀ (J₀ J₁ J₂ H₀ H₁ : Finset GridPhase),
        (∀ z ∈ J₀, 0 ≤ z.1) → (∀ z ∈ J₁, 0 ≤ z.1) →
        (∀ z ∈ J₂, 0 ≤ z.1 ∧ c * scale ≤ periodicDyadicScale z.1 ∧ periodicDyadicScale z.1 ≤ D * scale ∧
          periodicDyadicBandModes z.1 ⊆ E) →
        H₀ ⊆ J₀ → H₁ ⊆ J₁ →
      ∀ {u : Space → Space}, ContDiff ℝ ∞ u → PeriodicField u → ∀ cell : Space,
      let Ψ (y : Space) := χ (chart.symm y) • complexPacketRealVelocity (Φ (chart.symm y, t))
      let rcv (i : Fin 3) := periodicSolenoidalSectionSignal E hE₀ (affineHighOutputReceiver scale e center Ψ) i
      let far := periodicReceiverRootFarLabels scale (M * r) Lanchor center J₂
      let A := J₂ \ far
      let amp := Real.sqrt (6 * D) * Real.sqrt (∑ i : Fin 3, ∫ y, |e (Ψ y) i| ^ 2)
      let f := periodicDiscreteSmoothGradientConvectionSignals E hE₀ u rcv
      let p := periodicSmoothConvectionMultipliers J
      let full := periodicDiscreteWeightedConvectionSelected E p J₀ J₁ J₂ f (fun _ _ _ => 1)
      let near := periodicDiscreteWeightedConvectionSelected E p J₀ J₁ A f
        (fun x y z => if periodicDiscreteConvectionPhaseDistance x y z < Lphase then 1 else 0)
      (∀ z ∈ A, periodicDiscreteConvectionInputCollar Lphase z J₀ ⊆ H₀) →
      (∀ z ∈ A, periodicDiscreteConvectionInputCollar Lphase z J₁ ⊆ H₁) →
      ‖full - near‖ ≤ C * (ε * (amp / scale)) * cellIntegral cell (gradientSquared u) ∧
      ‖near‖ ≤ C * (amp / scale) *
        (Real.sqrt (periodicDiscreteConvectionInputPower H₀ (f 0)) *
          Real.sqrt (periodicDiscreteConvectionInputPower H₁ (f 1))) := by
  obtain ⟨B, hB, hRoot⟩ := exists_periodicAffineCutoffAdjoint_rootOutputShellNorm_ratio_le m χ hχ hcχ
  obtain ⟨C, hC, hWork⟩ := exists_periodicDiscreteSmoothGradientAnchor_error_and_near_le m
  refine ⟨B, hB, C, hC, ?_⟩
  intro scale c D M r Lanchor Lphase ε hScale hc hD hM hLa hLp hε hPhase hRatio center corner e he hdet
    hRad hCore I Φ hΦ t ht E hE₀ J hPad J₀ J₁ J₂ H₀ H₁ hJ₀ hJ₁ hJ₂ hH₀ hH₁ u hu hper cell
    Ψ rcv far A amp f p full near hCollar₀ hCollar₁
  have hAmp : 0 ≤ amp := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hFarSub : far ⊆ J₂ := Finset.filter_subset _ _
  have hASub : A ⊆ J₂ := Finset.sdiff_subset
  have hCompl : J₂ \ A = far := sdiff_sdiff_of_subset hFarSub
  obtain ⟨hFar, hFull⟩ := hRoot hScale hc hD hM hLa center corner e he hdet hRad hCore Φ hΦ t ht E hE₀ J₂ hJ₂
  have hFarBound : periodicDiscreteSmoothConvectionReceiverShellNorm (J₂ \ A) rcv ≤ ε * (amp / scale) := by
    rw [hCompl]
    exact hFar.trans (mul_le_mul_of_nonneg_right hRatio (div_nonneg hAmp hScale.le))
  exact hWork E hE₀ J hPad J₀ J₁ J₂ A H₀ H₁ hASub hJ₀ hJ₁ (fun z hz => (hJ₂ z hz).1)
    hH₀ hH₁ hu hper cell rcv hLp hScale hε hAmp hPhase hFull hFarBound hCollar₀ hCollar₁

end NavierStokes
