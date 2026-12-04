import PeriodicAffineSampledReceiverFarMass
import PeriodicConvectionPhysicalSmoothSymbols
import PeriodicAffineHighReceiverEnergy

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal

namespace NavierStokes

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize

/-- Sampled analysis on one shell only uses Fourier coefficients in that
    shell. Moduli and centers outside the shell do not enter the analysis. -/
theorem periodicDyadicDiscreteGaussianIsometry_congr_shell
    {u v : PeriodicMeanZeroL2} (z : GridPhase)
    (h : ∀ n ∈ periodicDyadicBandModes z.1,
      UnitAddTorus.mFourierCoeff (u : PeriodicSignalL2) n = UnitAddTorus.mFourierCoeff (v : PeriodicSignalL2) n) :
    periodicDyadicDiscreteGaussianIsometry u z = periodicDyadicDiscreteGaussianIsometry v z := by
  let k := z.1
  let S := periodicDyadicBandModes k
  let p := periodicDyadicBand k
  let W := periodicGaussianWindow (periodicDyadicScale k)
  have hband : periodicFourierBand S p (u : PeriodicSignalL2) = periodicFourierBand S p (v : PeriodicSignalL2) := by
    unfold periodicFourierBand periodicModeSynthesis
    refine Finset.sum_congr rfl fun n hn => ?_
    dsimp only
    rw [h n hn]
  have hread (a : PeriodicMeanZeroL2) : periodicDyadicDiscreteGaussianIsometry a z =
      periodicDiscreteBandTransform W S p (a : PeriodicSignalL2) z.2 := by
    rw [periodicDyadicDiscreteGaussianIsometry_apply, periodicDiscreteBandTransform_eq_inner]
    rfl
  rw [hread u, hread v, periodicDiscreteBandTransform, periodicDiscreteBandTransform, hband]

private theorem periodicDyadicReceiverSquareGate_neighbors_eq_one_on_shell {k : ℤ} {n : WaveVector}
    (hn : n ∈ periodicDyadicBandModes k) :
    periodicDyadicReceiverSquareGate ({k - 1, k, k + 1} : Finset ℤ) n = 1 := by
  rw [← periodicDyadicOutputMultiplier_eq_receiverSquareGate, periodicDyadicOutputMultiplier]
  have h₀ : n ≠ 0 := fun h => periodicDyadicBandModes_zero_notMem k (h ▸ hn)
  have hcover (l : ℤ) (hl : n ∈ periodicDyadicBandModes l) : l ∈ ({k - 1, k, k + 1} : Finset ℤ) := by
    have h₁ : ¬ l + 2 ≤ k := fun h => Finset.disjoint_left.mp (periodicDyadicBandModes_disjoint_of_gap h) hl hn
    have h₂ : ¬ k + 2 ≤ l := fun h => Finset.disjoint_left.mp (periodicDyadicBandModes_disjoint_of_gap h) hn hl
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  exact_mod_cast sum_sq_periodicDyadicBand_eq_one_of_cover _ h₀ hcover

/-- With the full analysis shell in the actual finite Fourier section, the
    unweighted receiver has the same far mass bound as an exact smooth cover
    on that shell. The receiver used in the coefficient array is unchanged. -/
theorem sum_sq_norm_periodicDyadicDiscreteGaussianIsometry_unweightedReceiver_far_le (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {scale : ℝ}, 0 < scale → ∀ (e : Space ≃L[ℝ] Space),
      LinearMap.det e.toLinearEquiv.toLinearMap = 1 → ∀ (center corner : Space) {Ψ : Space → Space},
      Continuous Ψ →
      tsupport Ψ ⊆ affinePosition scale center e ⁻¹' {x : Space | ∀ j, x j ∈ Ioc (corner j) (corner j + 1)} →
      ∀ {k : ℤ}, 0 ≤ k → ∀ (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E),
        periodicDyadicBandModes k ⊆ E →
        ∀ {L : ℝ}, 0 < L → ∀ (P : Finset (PeriodicPacketGrid (periodicDyadicGridSize k) × WaveVector)),
          let R := periodicDyadicScale k
          (∀ w ∈ P, ∀ y ∈ tsupport Ψ,
            L ≤ R * ‖periodicPacketGridPoint w.1 - torusPoint (affinePosition scale center e y)‖) →
          ∀ i : Fin 3,
            (∑ w ∈ P, ‖periodicDyadicDiscreteGaussianIsometry
              (periodicSolenoidalSectionSignal E hE₀ (affineHighOutputReceiver scale e center Ψ) i)
                (⟨k, w⟩ : GridPhase)‖ ^ 2) ≤
              (C * (R * Real.sqrt R) ^ 2 / L ^ (2 * m)) *
                (∫ x in {x : Space | ∀ j, x j ∈ Ioc (corner j) (corner j + 1)},
                  ∑ j : Fin 3, |e (Ψ (scale • e.symm (x - center))) j|) ^ 2 := by
  obtain ⟨C, hC, hFar⟩ := sum_sq_norm_periodicDyadicDiscreteGaussianIsometry_affineHighOutputReceiver_far_le m
  refine ⟨C, hC, ?_⟩
  intro scale hscale e hdet center corner Ψ hΨ hcore k hk E hE₀ hpad L hL P R hsep i
  let J : Finset ℤ := {k - 1, k, k + 1}
  let g := periodicDyadicReceiverSquareGate J
  let v := affineHighOutputReceiver scale e center Ψ
  let u := periodicSolenoidalSectionSignal E hE₀ v i
  let u' := periodicSolenoidalSectionSignal E hE₀ (fun n => g n • v n) i
  have hs (w : PeriodicPacketGrid (periodicDyadicGridSize k) × WaveVector) :
      periodicDyadicDiscreteGaussianIsometry u ⟨k, w⟩ = periodicDyadicDiscreteGaussianIsometry u' ⟨k, w⟩ := by
    apply periodicDyadicDiscreteGaussianIsometry_congr_shell
    intro n hn
    change UnitAddTorus.mFourierCoeff (periodicModeSynthesis E (fun n => lerayMode n (v n) i)) n =
      UnitAddTorus.mFourierCoeff (periodicModeSynthesis E (fun n => lerayMode n (g n • v n) i)) n
    rw [mFourierCoeff_periodicModeSynthesis, mFourierCoeff_periodicModeSynthesis,
      if_pos (hpad hn), if_pos (hpad hn)]
    rw [show g n = 1 from periodicDyadicReceiverSquareGate_neighbors_eq_one_on_shell hn, one_smul]
  change (∑ w ∈ P, ‖periodicDyadicDiscreteGaussianIsometry u ⟨k, w⟩‖ ^ 2) ≤ _
  simp_rw [hs]
  exact hFar hscale e hdet center corner hΨ hcore hk E hE₀ J
    (fun n hn he => (he (hpad hn)).elim) hL P hsep i

/-- Every finite list of actual sampled receiver labels is bounded by the
    projected physical energy. This also bounds any chosen near sublist. -/
theorem sum_sq_norm_periodicDyadicDiscreteGaussianIsometry_affineOutputSignal_le
    (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    {scale : ℝ} (hscale : 0 < scale) (e : Space ≃L[ℝ] Space)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (center corner : Space) {Ψ : Space → Space} (hΨ : Continuous Ψ)
    (hcore : tsupport Ψ ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ j, x j ∈ Ioc (corner j) (corner j + 1)}) (A : Finset GridPhase) :
    let v := affineHighOutputReceiver scale e center Ψ
    let f (i : Fin 3) := periodicSolenoidalSectionSignal E hE₀ v i
    (∑ i : Fin 3, ∑ z ∈ A, ‖periodicDyadicDiscreteGaussianIsometry (f i) z‖ ^ 2) ≤
      scale⁻¹ ^ 3 * ∑ i : Fin 3, ∫ y, |e (Ψ y) i| ^ 2 := by
  intro v f
  refine le_trans ?_ (sum_sq_norm_periodicSolenoidalSectionSignal_affineHighOutputReceiver_le
    E hE₀ hscale e hdet center corner hΨ hcore)
  apply Finset.sum_le_sum
  intro i _
  let a := periodicDyadicDiscreteGaussianIsometry (f i)
  have hSum : Summable (fun z => ‖a z‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp a)
  have hNorm : ‖a‖ ^ 2 = ∑' z, ‖a z‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.norm_rpow_eq_tsum (by norm_num) a
  change (∑ z ∈ A, ‖a z‖ ^ 2) ≤ ‖f i‖ ^ 2
  rw [← periodicDyadicDiscreteGaussianIsometry.norm_map (f i), hNorm]
  exact hSum.sum_le_tsum _ fun _ _ => sq_nonneg _

end NavierStokes
