import PeriodicAffineSampledReceiverAmplitude

open Filter MeasureTheory Set
open scoped ENNReal

namespace NavierStokes

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize

/-- The actual gated receiver coefficient decays at grid points separated
    from the physical support of its cutoff test. The support condition on
    the finite section lets the smooth gate supply the lattice differences. -/
theorem norm_periodicDyadicDiscreteGaussianIsometry_affineHighOutputReceiver_le_of_separation (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {scale : ℝ}, 0 < scale → ∀ (e : Space ≃L[ℝ] Space),
      LinearMap.det e.toLinearEquiv.toLinearMap = 1 → ∀ (center corner : Space) {Ψ : Space → Space},
      Continuous Ψ →
      tsupport Ψ ⊆ affinePosition scale center e ⁻¹' {x : Space | ∀ j, x j ∈ Ioc (corner j) (corner j + 1)} →
      ∀ (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (gate : WaveVector → ℂ) (z : GridPhase),
        0 ≤ z.1 → ∀ {G L : ℝ}, 0 ≤ G → 0 ≤ L →
        (∀ n ∈ periodicDyadicBandModes z.1, n ∉ E → gate n = 0) →
        let R := periodicDyadicScale z.1
        let x₀ := periodicPacketGridPoint z.2.1
        (∀ r ≤ m, ∀ (l : Fin 3) (n : WaveVector),
          ‖((fwdDiff (Pi.single l (1 : ℤ)))^[r] gate) n‖ ≤ G / R ^ r) →
        (∀ y ∈ tsupport Ψ, L ≤ R * ‖x₀ - torusPoint (affinePosition scale center e y)‖) →
        ∀ i : Fin 3,
          ‖periodicDyadicDiscreteGaussianIsometry (periodicSolenoidalSectionSignal E hE₀
            (fun n => gate n • affineHighOutputReceiver scale e center Ψ n) i) z‖ ≤
          periodicConvectionGridAmplitude z.1 * (C * G * (R * Real.sqrt R) / (1 + L) ^ m) *
            ∫ x in {x : Space | ∀ j, x j ∈ Ioc (corner j) (corner j + 1)},
              ∑ j : Fin 3, |e (Ψ (scale • e.symm (x - center))) j| := by
  obtain ⟨C, hC, hDecay⟩ := norm_periodicAffineReceiverFourierKernel_le_of_gate_differences m
  refine ⟨C, hC, ?_⟩
  intro scale hscale e hdet center corner Ψ hΨ hcore E hE₀ gate z hz G L hG hL hg R x₀ hgate hsep i
  let cell : Set Space := {x | ∀ j, x j ∈ Ioc (corner j) (corner j + 1)}
  let y (x : Space) := scale • e.symm (x - center)
  let v (x : Space) := e (Ψ (y x))
  let H (j : Fin 3) (x : Space) := periodicAffineReceiverFourierKernel z.1 E gate z.2.2 i j (x₀ - torusPoint x)
  let B := C * G * (R * Real.sqrt R) / (1 + L) ^ m
  have hR : 0 < R := periodicDyadicScale_pos _
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hv : Continuous v := e.continuous.comp (hΨ.comp
    (continuous_const.smul (e.symm.continuous.comp (continuous_id.sub continuous_const))))
  have hcell : cell ⊆ periodicCell corner := fun x hx => ⟨fun j => (hx j).1.le, fun j => (hx j).2⟩
  have hI : IntegrableOn (fun x => B * ∑ j : Fin 3, |v x j|) cell := by
    have hV : Continuous (fun x => B * ∑ j : Fin 3, |v x j|) := continuous_const.mul
      (continuous_finset_sum _ fun j _ => ((continuous_apply j).comp hv).abs)
    exact (hV.continuousOn.integrableOn_compact isCompact_Icc).mono_set hcell
  have hx (x : Space) : affinePosition scale center e (y x) = x := by
    simp [y, affinePosition, smul_smul, hscale.ne']
  have hterm (x : Space) (j : Fin 3) : ‖(v x j : ℂ) * H j x‖ ≤ B * |v x j| := by
    by_cases h : y x ∈ tsupport Ψ
    · have hdist : L ≤ R * ‖x₀ - torusPoint x‖ := by simpa only [hx] using hsep (y x) h
      have hkernel : ‖H j x‖ ≤ B :=
        (hDecay hz E gate hG hg hgate z.2.2 i j (x₀ - torusPoint x)).trans
          (div_le_div_of_nonneg_left (by positivity) (pow_pos (by positivity) _)
            (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hdist) _))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm B]
      exact mul_le_mul_of_nonneg_left hkernel (abs_nonneg _)
    · simp [v, image_eq_zero_of_notMem_tsupport h]
  have hInt : ‖∫ x in cell, ∑ j : Fin 3, (v x j : ℂ) * H j x‖ ≤ B * ∫ x in cell, ∑ j : Fin 3, |v x j| := by
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le hI (Eventually.of_forall fun x =>
      (norm_sum_le _ _).trans (by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => hterm x j))
  rw [periodicDyadicDiscreteGaussianIsometry_affineHighOutputReceiver_eq_cellIntegral
    hscale e hdet center corner hΨ hcore E hE₀ gate z i, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (periodicConvectionGridAmplitude_nonneg _), mul_assoc]
  exact mul_le_mul_of_nonneg_left hInt (periodicConvectionGridAmplitude_nonneg _)

end NavierStokes
