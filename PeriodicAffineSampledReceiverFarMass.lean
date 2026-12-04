import PeriodicAffineSampledReceiverPhaseDecay
import PeriodicPacketGridSchur

open Filter MeasureTheory Set
open scoped ENNReal

namespace NavierStokes

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize

private theorem sum_sq_norm_periodicAffineReceiverFourierKernel_far_le_of_phase_bound (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {k : ℤ}, 0 ≤ k → ∀ (E : Finset WaveVector) (gate : WaveVector → ℂ)
      {G : ℝ}, 0 ≤ G →
      (∀ (q : WaveVector) (i j : Fin 3) (x : PacketTorus),
        let R := periodicDyadicScale k
        ‖periodicAffineReceiverFourierKernel k E gate q i j x‖ ≤
          G * (R * Real.sqrt R) / (1 + (R * ‖x‖ + frequencyMagnitude q / R)) ^ (m + 4)) →
      ∀ (x : PacketTorus) {L : ℝ}, 0 < L →
      ∀ (P : Finset (PeriodicPacketGrid (periodicDyadicGridSize k) × WaveVector)),
        let R := periodicDyadicScale k
        (∀ w ∈ P, L ≤ R * ‖periodicPacketGridPoint w.1 - x‖) → ∀ i j : Fin 3,
          (∑ w ∈ P, ‖(periodicConvectionGridAmplitude k : ℂ) *
            periodicAffineReceiverFourierKernel k E gate
              w.2 i j (periodicPacketGridPoint w.1 - x)‖ ^ 2) ≤
            C * G ^ 2 * (R * Real.sqrt R) ^ 2 / L ^ (2 * m) := by
  obtain ⟨A, hA, hSchur⟩ := periodicPacketGrid_mixedInversePow_row_tail_le
  let B := Real.pi / 4
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨(1 + B) ^ (8 : ℕ) * A, by positivity, ?_⟩
  intro k hk E gate G hG hKernel x L hL P R hsep i j
  let N := periodicDyadicGridSize k
  let g := periodicConvectionGridAmplitude k
  let a := R * Real.sqrt R
  let d := periodicPacketGridMixedDistance (N := N) R R (x, 0)
  have hR : 0 < R := periodicDyadicScale_pos _
  have hR₁ : 1 ≤ R := by simpa only [periodicDyadicScale, zpow_zero] using periodicDyadicScale_mono hk
  have hN : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (periodicDyadicGridSize k))
  have hmesh : R / (N : ℝ) ≤ B := by
    apply (div_le_iff₀ hN).2
    calc
      R = B * ((8 / (2 * Real.pi)) * R) := by dsimp only [B]; field_simp [Real.pi_ne_zero]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (periodicDyadicGridSize_bounds k hR₁).1 hB
  have hd (w : PeriodicPacketGrid N × WaveVector) :
      d w = R * ‖periodicPacketGridPoint w.1 - x‖ + frequencyMagnitude w.2 / R := by
    simp only [d, periodicPacketGridMixedDistance, periodicPacketMixedDistance, sub_zero]
  have hfar (w : PeriodicPacketGrid N × WaveVector) (hw : w ∈ P) : L ≤ d w := by
    rw [hd]
    exact (hsep w hw).trans (le_add_of_nonneg_right (div_nonneg (frequencyMagnitude_nonneg _) hR.le))
  have hrow : (N : ℝ)⁻¹ ^ 3 * (∑ w ∈ P, 1 / (1 + d w) ^ (2 * m + 8)) ≤
      (1 + B) ^ (8 : ℕ) * A / L ^ (2 * m) := by
    have h := (hSchur (N := N) hR hR₁ hB hmesh (x, 0)).2 (2 * m) hL P hfar
    simpa only [div_self hR.ne', one_pow, mul_one] using h
  have hg₀ : 0 ≤ g := periodicConvectionGridAmplitude_nonneg k
  have hgsq : g ^ 2 = (N : ℝ)⁻¹ ^ 3 := by rw [periodicConvectionGridAmplitude_sq, inv_pow]
  calc
    _ ≤ ∑ w ∈ P, (g * (G * a / (1 + d w) ^ (m + 4))) ^ 2 := by
      apply Finset.sum_le_sum
      intro w _
      apply pow_le_pow_left₀ (norm_nonneg _)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hg₀]
      apply mul_le_mul_of_nonneg_left _ hg₀
      rw [hd]
      exact hKernel w.2 i j (periodicPacketGridPoint w.1 - x)
    _ = (G * a) ^ 2 * ((N : ℝ)⁻¹ ^ 3 * (∑ w ∈ P, 1 / (1 + d w) ^ (2 * m + 8))) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [mul_pow, hgsq, div_pow, ← pow_mul, show (m + 4) * 2 = 2 * m + 8 by omega]
      ring
    _ ≤ (G * a) ^ 2 * ((1 + B) ^ (8 : ℕ) * A / L ^ (2 * m)) :=
      mul_le_mul_of_nonneg_left hrow (sq_nonneg _)
    _ = _ := by dsimp only [a]; ring

/-- A squared kernel row on the dyadic grid is summable over all modulations
    and has an inverse power of its distance from the fixed spatial point. -/
theorem sum_sq_norm_periodicAffineReceiverFourierKernel_squareGate_far_le (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {k : ℤ}, 0 ≤ k → ∀ (E : Finset WaveVector) (J : Finset ℤ),
      (∀ n ∈ periodicDyadicBandModes k, n ∉ E → periodicDyadicReceiverSquareGate J n = 0) →
      ∀ (x : PacketTorus) {L : ℝ}, 0 < L →
      ∀ (P : Finset (PeriodicPacketGrid (periodicDyadicGridSize k) × WaveVector)),
        let R := periodicDyadicScale k
        (∀ w ∈ P, L ≤ R * ‖periodicPacketGridPoint w.1 - x‖) → ∀ i j : Fin 3,
          (∑ w ∈ P, ‖(periodicConvectionGridAmplitude k : ℂ) *
            periodicAffineReceiverFourierKernel k E (periodicDyadicReceiverSquareGate J)
              w.2 i j (periodicPacketGridPoint w.1 - x)‖ ^ 2) ≤
            C * (R * Real.sqrt R) ^ 2 / L ^ (2 * m) := by
  obtain ⟨C, hC, hKernel⟩ := norm_periodicAffineReceiverFourierKernel_squareGate_le_phase (m + 4)
  obtain ⟨A, hA, hFar⟩ := sum_sq_norm_periodicAffineReceiverFourierKernel_far_le_of_phase_bound m
  refine ⟨A * C ^ 2, by positivity, ?_⟩
  intro k hk E J hg
  exact hFar hk E (periodicDyadicReceiverSquareGate J) hC (hKernel hk E J hg)

/-- Finite-difference estimates for a general gate give the same
    square-summable detector row on the dyadic grid. -/
theorem sum_sq_norm_periodicAffineReceiverFourierKernel_far_le_of_gate_differences (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {k : ℤ}, 0 ≤ k → ∀ (E : Finset WaveVector) (gate : WaveVector → ℂ) {G : ℝ},
      0 ≤ G → (∀ n ∈ periodicDyadicBandModes k, n ∉ E → gate n = 0) →
      (∀ r ≤ m + 4, ∀ (l : Fin 3) (n : WaveVector),
        ‖((fwdDiff (Pi.single l (1 : ℤ)))^[r] gate) n‖ ≤ G / periodicDyadicScale k ^ r) →
      ∀ (x : PacketTorus) {L : ℝ}, 0 < L →
      ∀ (P : Finset (PeriodicPacketGrid (periodicDyadicGridSize k) × WaveVector)),
        let R := periodicDyadicScale k
        (∀ w ∈ P, L ≤ R * ‖periodicPacketGridPoint w.1 - x‖) → ∀ i j : Fin 3,
          (∑ w ∈ P, ‖(periodicConvectionGridAmplitude k : ℂ) *
            periodicAffineReceiverFourierKernel k E gate w.2 i j (periodicPacketGridPoint w.1 - x)‖ ^ 2) ≤
            C * G ^ 2 * (R * Real.sqrt R) ^ 2 / L ^ (2 * m) := by
  obtain ⟨C, hC, hKernel⟩ := norm_periodicAffineReceiverFourierKernel_le_phase_of_gate_differences (m + 4)
  obtain ⟨A, hA, hFar⟩ := sum_sq_norm_periodicAffineReceiverFourierKernel_far_le_of_phase_bound m
  refine ⟨A * C ^ 2, by positivity, ?_⟩
  intro k hk E gate G hG hPad hDif x L hL P R hSep i j
  apply (hFar hk E gate (mul_nonneg hC hG) (hKernel hk E gate hG hPad hDif) x hL P hSep i j).trans_eq
  ring

/-- A squared row bound transfers to the exact affine receiver integrated
    over the original physical cell. -/
theorem sum_sq_norm_periodicDyadicDiscreteGaussianIsometry_affineHighOutputReceiver_of_kernel_row
    {scale : ℝ} (hscale : 0 < scale) (e : Space ≃L[ℝ] Space)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1) (center corner : Space) {Ψ : Space → Space}
    (hΨ : Continuous Ψ)
    (hcore : tsupport Ψ ⊆ affinePosition scale center e ⁻¹' {x : Space | ∀ j, x j ∈ Ioc (corner j) (corner j + 1)})
    (k : ℤ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (gate : WaveVector → ℂ)
    (P : Finset (PeriodicPacketGrid (periodicDyadicGridSize k) × WaveVector)) {B : ℝ} (hB : 0 ≤ B)
    (hRow : ∀ x ∈ tsupport Ψ, ∀ i j : Fin 3,
      (∑ w ∈ P, ‖(periodicConvectionGridAmplitude k : ℂ) * periodicAffineReceiverFourierKernel k E gate w.2 i j
        (periodicPacketGridPoint w.1 - torusPoint (affinePosition scale center e x))‖ ^ 2) ≤ B) (i : Fin 3) :
    (∑ w ∈ P, ‖periodicDyadicDiscreteGaussianIsometry (periodicSolenoidalSectionSignal E hE₀
      (fun n => gate n • affineHighOutputReceiver scale e center Ψ n) i) (⟨k, w⟩ : GridPhase)‖ ^ 2) ≤
      B * (∫ x in {x : Space | ∀ j, x j ∈ Ioc (corner j) (corner j + 1)},
        ∑ j : Fin 3, |e (Ψ (scale • e.symm (x - center))) j|) ^ 2 := by
  classical
  let cell : Set Space := {x | ∀ j, x j ∈ Ioc (corner j) (corner j + 1)}
  let y (x : Space) := scale • e.symm (x - center)
  let v (x : Space) := e (Ψ (y x))
  let A := periodicConvectionGridAmplitude k
  let f := periodicSolenoidalSectionSignal E hE₀ (fun n => gate n • affineHighOutputReceiver scale e center Ψ n) i
  let T := EuclideanSpace ℂ (↥P)
  let F (j : Fin 3) (x : Space) (w : ↥P) : ℂ := (A : ℂ) *
    periodicAffineReceiverFourierKernel k E gate w.val.2 i j (periodicPacketGridPoint w.val.1 - torusPoint x)
  let H (j : Fin 3) (x : Space) : T := WithLp.toLp 2 (F j x)
  let U (x : Space) : T := ∑ j : Fin 3, (v x j : ℂ) • H j x
  have hcell : cell ⊆ periodicCell corner := fun x hx => ⟨fun j => (hx j).1.le, fun j => (hx j).2⟩
  have hv : Continuous v := e.continuous.comp (hΨ.comp
    (continuous_const.smul (e.symm.continuous.comp (continuous_id.sub continuous_const))))
  have hT : Continuous torusPoint :=
    continuous_pi fun j => (AddCircle.continuous_mk' 1).comp (continuous_apply j)
  have hF (j : Fin 3) (w : ↥P) : Continuous (fun x => F j x w) := by
    change Continuous (fun x => (A : ℂ) * periodicAffineReceiverFourierKernel k E gate w.val.2 i j
      (periodicPacketGridPoint w.val.1 - torusPoint x))
    unfold periodicAffineReceiverFourierKernel
    apply continuous_const.mul
    exact continuous_finset_sum _ fun n _ => continuous_const.mul
      ((UnitAddTorus.mFourier n).continuous.comp ((continuous_const (y := periodicPacketGridPoint w.val.1)).sub hT))
  have hH (j : Fin 3) : Continuous (H j) :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ↥P => ℂ)).symm.continuous.comp (continuous_pi (hF j))
  have hU : IntegrableOn U cell := by
    have hUc : Continuous U := continuous_finset_sum _ fun j _ =>
      (Complex.continuous_ofReal.comp ((continuous_apply j).comp hv)).smul (hH j)
    exact (hUc.continuousOn.integrableOn_compact isCompact_Icc).mono_set hcell
  have hMajor : IntegrableOn (fun x => Real.sqrt B * ∑ j : Fin 3, |v x j|) cell := by
    have hC : Continuous (fun x => Real.sqrt B * ∑ j : Fin 3, |v x j|) := continuous_const.mul
      (continuous_finset_sum _ fun j _ => ((continuous_apply j).comp hv).abs)
    exact (hC.continuousOn.integrableOn_compact isCompact_Icc).mono_set hcell
  have hx (x : Space) : affinePosition scale center e (y x) = x := by
    simp [y, affinePosition, smul_smul, hscale.ne']
  have hHbound (x : Space) (ht : y x ∈ tsupport Ψ) (j : Fin 3) : ‖H j x‖ ≤ Real.sqrt B := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq, Real.sq_sqrt hB]
    let F₀ (w : PeriodicPacketGrid (periodicDyadicGridSize k) × WaveVector) : ℝ :=
      ‖(A : ℂ) * periodicAffineReceiverFourierKernel k E gate w.2 i j
        (periodicPacketGridPoint w.1 - torusPoint x)‖ ^ 2
    change (∑ w : ↥P, F₀ w.val) ≤ _
    rw [show (Finset.univ : Finset (↥P)) = P.attach by ext w; simp, Finset.sum_attach P F₀]
    simpa only [hx] using hRow (y x) ht i j
  have hUbound (x : Space) : ‖U x‖ ≤ Real.sqrt B * ∑ j : Fin 3, |v x j| := by
    by_cases ht : y x ∈ tsupport Ψ
    · apply (norm_sum_le _ _).trans
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_comm (Real.sqrt B)]
      exact mul_le_mul_of_nonneg_left (hHbound x ht j) (abs_nonneg _)
    · simp [U, v, image_eq_zero_of_notMem_tsupport ht]
  have hIntegral : ‖∫ x in cell, U x‖ ≤ Real.sqrt B * ∫ x in cell, ∑ j : Fin 3, |v x j| := by
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le hMajor (Eventually.of_forall hUbound)
  have hCoord (w : ↥P) : (∫ x in cell, U x) w = periodicDyadicDiscreteGaussianIsometry f (⟨k, w.val⟩ : GridPhase) := by
    change (EuclideanSpace.proj w) (∫ x in cell, U x) = _
    rw [← (EuclideanSpace.proj w).integral_comp_comm hU]
    change (∫ x in cell, (EuclideanSpace.proj w) (U x)) = _
    change _ = periodicDyadicDiscreteGaussianIsometry
      (periodicSolenoidalSectionSignal E hE₀ (fun n => gate n • affineHighOutputReceiver scale e center Ψ n) i)
      (⟨k, w.val⟩ : GridPhase)
    rw [periodicDyadicDiscreteGaussianIsometry_affineHighOutputReceiver_eq_cellIntegral
      hscale e hdet center corner hΨ hcore E hE₀ gate (⟨k, w.val⟩ : GridPhase) i]
    let Z (x : Space) : ℂ := ∑ j : Fin 3, (v x j : ℂ) * periodicAffineReceiverFourierKernel k E gate
      w.val.2 i j (periodicPacketGridPoint w.val.1 - torusPoint x)
    calc
      _ = ∫ x in cell, (A : ℂ) * Z x := by
        apply integral_congr_ae
        refine Eventually.of_forall fun x => ?_
        simp only [U, Z, map_sum, map_smul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        change (v x j : ℂ) * ((A : ℂ) * _) = _
        ring
      _ = _ := integral_const_mul _ _
  calc
    _ = ‖∫ x in cell, U x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp_rw [hCoord]
      let F₀ (w : PeriodicPacketGrid (periodicDyadicGridSize k) × WaveVector) : ℝ :=
        ‖periodicDyadicDiscreteGaussianIsometry f (⟨k, w⟩ : GridPhase)‖ ^ 2
      change (∑ w ∈ P, F₀ w) = ∑ w : ↥P, F₀ w.val
      rw [show (Finset.univ : Finset (↥P)) = P.attach by ext w; simp, Finset.sum_attach P F₀]
    _ ≤ (Real.sqrt B * ∫ x in cell, ∑ j : Fin 3, |v x j|) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hIntegral _
    _ = _ := by rw [mul_pow, Real.sq_sqrt hB]

/-- The sampled receiver has uniformly small squared coefficient mass
    on labels separated from the physical cutoff support. -/
theorem sum_sq_norm_periodicDyadicDiscreteGaussianIsometry_affineHighOutputReceiver_far_le (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {scale : ℝ}, 0 < scale → ∀ (e : Space ≃L[ℝ] Space),
      LinearMap.det e.toLinearEquiv.toLinearMap = 1 → ∀ (center corner : Space) {Ψ : Space → Space},
      Continuous Ψ →
      tsupport Ψ ⊆ affinePosition scale center e ⁻¹' {x : Space | ∀ j, x j ∈ Ioc (corner j) (corner j + 1)} →
      ∀ {k : ℤ}, 0 ≤ k → ∀ (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (J : Finset ℤ),
        (∀ n ∈ periodicDyadicBandModes k, n ∉ E → periodicDyadicReceiverSquareGate J n = 0) →
        ∀ {L : ℝ}, 0 < L → ∀ (P : Finset (PeriodicPacketGrid (periodicDyadicGridSize k) × WaveVector)),
          let R := periodicDyadicScale k
          (∀ w ∈ P, ∀ y ∈ tsupport Ψ,
            L ≤ R * ‖periodicPacketGridPoint w.1 - torusPoint (affinePosition scale center e y)‖) →
          ∀ i : Fin 3,
            (∑ w ∈ P, ‖periodicDyadicDiscreteGaussianIsometry (periodicSolenoidalSectionSignal E hE₀
              (fun n => periodicDyadicReceiverSquareGate J n • affineHighOutputReceiver scale e center Ψ n) i)
                (⟨k, w⟩ : GridPhase)‖ ^ 2) ≤
              (C * (R * Real.sqrt R) ^ 2 / L ^ (2 * m)) *
                (∫ x in {x : Space | ∀ j, x j ∈ Ioc (corner j) (corner j + 1)},
                  ∑ j : Fin 3, |e (Ψ (scale • e.symm (x - center))) j|) ^ 2 := by
  obtain ⟨C, hC, hRow⟩ := sum_sq_norm_periodicAffineReceiverFourierKernel_squareGate_far_le m
  refine ⟨C, hC, ?_⟩
  intro scale hscale e hdet center corner Ψ hΨ hcore k hk E hE₀ J hg L hL P R hSep i
  exact sum_sq_norm_periodicDyadicDiscreteGaussianIsometry_affineHighOutputReceiver_of_kernel_row hscale e hdet
    center corner hΨ hcore k E hE₀ (periodicDyadicReceiverSquareGate J) P (by positivity)
    (fun y hy => hRow hk E J hg (torusPoint (affinePosition scale center e y)) hL P (fun w hw => hSep w hw y hy)) i

/-- A smooth output multiplier with controlled lattice differences
    gives the spatial tail bound for the same cutoff receiver. -/
theorem sum_sq_norm_periodicDyadicDiscreteGaussianIsometry_affineHighOutputReceiver_far_le_of_gate_differences
    (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {scale : ℝ}, 0 < scale → ∀ (e : Space ≃L[ℝ] Space),
      LinearMap.det e.toLinearEquiv.toLinearMap = 1 → ∀ (center corner : Space) {Ψ : Space → Space},
      Continuous Ψ →
      tsupport Ψ ⊆ affinePosition scale center e ⁻¹' {x : Space | ∀ j, x j ∈ Ioc (corner j) (corner j + 1)} →
      ∀ {k : ℤ}, 0 ≤ k → ∀ (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (gate : WaveVector → ℂ) {G : ℝ},
        0 ≤ G → (∀ n ∈ periodicDyadicBandModes k, n ∉ E → gate n = 0) →
        (∀ r ≤ m + 4, ∀ (l : Fin 3) (n : WaveVector),
          ‖((fwdDiff (Pi.single l (1 : ℤ)))^[r] gate) n‖ ≤ G / periodicDyadicScale k ^ r) →
        ∀ {L : ℝ}, 0 < L → ∀ (P : Finset (PeriodicPacketGrid (periodicDyadicGridSize k) × WaveVector)),
          let R := periodicDyadicScale k
          (∀ w ∈ P, ∀ y ∈ tsupport Ψ,
            L ≤ R * ‖periodicPacketGridPoint w.1 - torusPoint (affinePosition scale center e y)‖) →
          ∀ i : Fin 3,
            (∑ w ∈ P, ‖periodicDyadicDiscreteGaussianIsometry (periodicSolenoidalSectionSignal E hE₀
              (fun n => gate n • affineHighOutputReceiver scale e center Ψ n) i) (⟨k, w⟩ : GridPhase)‖ ^ 2) ≤
              (C * G ^ 2 * (R * Real.sqrt R) ^ 2 / L ^ (2 * m)) *
                (∫ x in {x : Space | ∀ j, x j ∈ Ioc (corner j) (corner j + 1)},
                  ∑ j : Fin 3, |e (Ψ (scale • e.symm (x - center))) j|) ^ 2 := by
  obtain ⟨C, hC, hRow⟩ := sum_sq_norm_periodicAffineReceiverFourierKernel_far_le_of_gate_differences m
  refine ⟨C, hC, ?_⟩
  intro scale hscale e hdet center corner Ψ hΨ hcore k hk E hE₀ gate G hG hg hDif L hL P R hSep i
  exact sum_sq_norm_periodicDyadicDiscreteGaussianIsometry_affineHighOutputReceiver_of_kernel_row hscale e hdet
    center corner hΨ hcore k E hE₀ gate P (by positivity)
    (fun y hy => hRow hk E gate hG hg hDif (torusPoint (affinePosition scale center e y)) hL P
      (fun w hw => hSep w hw y hy)) i

/-- The far part of an actual sampled receiver has a square-summable
    profile over the full discrete modulation lattice. -/
theorem tsum_sq_norm_periodicDyadicDiscreteGaussianIsometry_affineHighOutputReceiver_far_le (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {scale : ℝ}, 0 < scale → ∀ (e : Space ≃L[ℝ] Space),
      LinearMap.det e.toLinearEquiv.toLinearMap = 1 → ∀ (center corner : Space) {Ψ : Space → Space},
      Continuous Ψ →
      tsupport Ψ ⊆ affinePosition scale center e ⁻¹' {x : Space | ∀ j, x j ∈ Ioc (corner j) (corner j + 1)} →
      ∀ {k : ℤ}, 0 ≤ k → ∀ (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (J : Finset ℤ),
        (∀ n ∈ periodicDyadicBandModes k, n ∉ E → periodicDyadicReceiverSquareGate J n = 0) →
        ∀ {L : ℝ}, 0 < L → ∀ i : Fin 3,
          let R := periodicDyadicScale k
          let far : Set (PeriodicPacketGrid (periodicDyadicGridSize k) × WaveVector) :=
            {w | ∀ y ∈ tsupport Ψ,
              L ≤ R * ‖periodicPacketGridPoint w.1 - torusPoint (affinePosition scale center e y)‖}
          let f := periodicSolenoidalSectionSignal E hE₀
            (fun n => periodicDyadicReceiverSquareGate J n • affineHighOutputReceiver scale e center Ψ n) i
          let mass := far.indicator (fun w => ‖periodicDyadicDiscreteGaussianIsometry f (⟨k, w⟩ : GridPhase)‖ ^ 2)
          Summable mass ∧ (∑' w, mass w) ≤
            (C * (R * Real.sqrt R) ^ 2 / L ^ (2 * m)) *
              (∫ x in {x : Space | ∀ j, x j ∈ Ioc (corner j) (corner j + 1)},
                ∑ j : Fin 3, |e (Ψ (scale • e.symm (x - center))) j|) ^ 2 := by
  classical
  obtain ⟨C, hC, hfinite⟩ := sum_sq_norm_periodicDyadicDiscreteGaussianIsometry_affineHighOutputReceiver_far_le m
  refine ⟨C, hC, ?_⟩
  intro scale hscale e hdet center corner Ψ hΨ hcore k hk E hE₀ J hg L hL i R far f mass
  let B := (C * (R * Real.sqrt R) ^ 2 / L ^ (2 * m)) *
    (∫ x in {x : Space | ∀ j, x j ∈ Ioc (corner j) (corner j + 1)},
      ∑ j : Fin 3, |e (Ψ (scale • e.symm (x - center))) j|) ^ 2
  have h₀ (w : PeriodicPacketGrid (periodicDyadicGridSize k) × WaveVector) : 0 ≤ mass w := by
    by_cases hw : w ∈ far <;> simp [mass, hw]
  have hsum (P : Finset (PeriodicPacketGrid (periodicDyadicGridSize k) × WaveVector)) :
      (∑ w ∈ P, mass w) ≤ B := by
    let Q := P.filter (fun w => w ∈ far)
    have hsep (w : PeriodicPacketGrid (periodicDyadicGridSize k) × WaveVector) (hw : w ∈ Q) : w ∈ far :=
      (Finset.mem_filter.mp hw).2
    have h := hfinite hscale e hdet center corner hΨ hcore hk E hE₀ J hg hL Q hsep i
    simpa only [Q, Finset.sum_filter, ← Set.indicator_apply, mass, f, B] using h
  exact ⟨summable_of_sum_le h₀ hsum, Real.tsum_le_of_sum_le h₀ hsum⟩

end NavierStokes
