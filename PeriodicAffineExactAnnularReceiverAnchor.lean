import PeriodicAffineAnnularSmoothReceiverGate
import PeriodicAnnularReceiverDifferences
import PeriodicAffineReceiverRootAnchor
import PeriodicAffineSampledReceiverFarMass
import PeriodicAnnularBoundarySmallness

open MeasureTheory Set

namespace NavierStokes

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize

private theorem norm_sq_le_twice_norm_sq_add_difference {z w : ℂ} :
    ‖z‖ ^ 2 ≤ 2 * ‖w‖ ^ 2 + 2 * ‖z - w‖ ^ 2 := by
  have h := norm_add_le (z - w) w
  rw [sub_add_cancel] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by nlinarith [sq_nonneg (‖z - w‖ - ‖w‖)])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
/-- Bound the far analysis mass of the original hard-annular receiver. The
    smooth estimate and boundary-layer error use the same receiver, section
    and output labels. The boundary error is paid once over all shells. -/
theorem exists_periodicAffineReceiver_exactAnnular_rootFarMass_le (m : ℕ)
    {lo hi ε D : ℝ} (hε : 0 < ε) (hlo : ε < lo) (hInt : lo + ε ≤ hi - ε) (hD : 0 ≤ D) :
    ∃ C ≥ (0 : ℝ), ∀ {scale c ρ L : ℝ}, 0 < scale → 0 < c → 0 < L →
      2 ≤ (lo - ε) * scale / (2 * Real.pi) →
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
          let bandVolume (r : ℝ) := (4 * Real.pi / 3) *
            ((((r + ε) / (2 * Real.pi)) + 2 / scale) ^ 3 - (((r - ε) / (2 * Real.pi)) - 2 / scale) ^ 3)
          (∑ i : Fin 3, ∑ z ∈ far, ‖periodicDyadicDiscreteGaussianIsometry (f i) z‖ ^ 2) ≤
            (C * D ^ 3 / (c * L) ^ (2 * m) + 6 * (bandVolume lo + bandVolume hi)) *
              scale⁻¹ ^ 3 * (∫ y, ∑ j : Fin 3, |e (Ψ y) j|) ^ 2 := by
  obtain ⟨p, hp, hpC, _, hGateError⟩ := exists_smoothAnnularReceiverGate_sameAnalysis_error_le hε hlo hInt
  obtain ⟨G, hG, hDiff⟩ := exists_waveRescaled_shell_difference_bounds hp hpC hD (m + 4)
  obtain ⟨C, hC, hFar⟩ := sum_sq_norm_periodicDyadicDiscreteGaussianIsometry_affineHighOutputReceiver_far_le_of_gate_differences m
  refine ⟨12 * C * G ^ 2, by positivity, ?_⟩
  intro scale c ρ L hscale hc hL hLower O hO center corner e hdet Ψ hΨ hΨC hcore hsupp E hE₀ A hA far f bandVolume
  let K := far.image Sigma.fst
  let Q := ∫ y, ∑ j : Fin 3, |e (Ψ y) j|
  let B := (C * G ^ 2 / (c * L) ^ (2 * m)) * scale⁻¹ ^ 6 * Q ^ 2
  let gate (n : WaveVector) : ℂ := p (scale⁻¹ • euclideanWaveVector n)
  let g (i : Fin 3) := periodicSolenoidalSectionSignal E hE₀
    (fun n => gate n • affineHighOutputReceiver scale e center Ψ n) i
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hsub : far ⊆ A := Finset.filter_subset _ _
  have hwin (k : ℤ) (hk : k ∈ K) :
      0 ≤ k ∧ c * scale ≤ periodicDyadicScale k ∧ periodicDyadicScale k ≤ D * scale ∧ periodicDyadicBandModes k ⊆ E := by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hk
    exact hA z (hsub hz)
  have hrow (i : Fin 3) (k : ℤ) (hk : k ∈ K) :
      (∑ w ∈ periodicDiscreteConvectionShellLabels far k,
        ‖periodicDyadicDiscreteGaussianIsometry (g i) ⟨k, w⟩‖ ^ 2) ≤ B * periodicDyadicScale k ^ 3 := by
    obtain ⟨hk₀, hklo, hkhi, hkE⟩ := hwin k hk
    let P := periodicDiscreteConvectionShellLabels far k
    let R := periodicDyadicScale k
    have hsep (w : PeriodicConvectionGridPacket k) (hw : w ∈ P) (y : Space) (hy : y ∈ tsupport Ψ) :
        c * L ≤ R * ‖periodicPacketGridPoint w.1 - torusPoint (affinePosition scale center e y)‖ :=
      lower_mul_le_shellDistance_of_mem_periodicReceiverRootFarLabels hscale hc.le hklo center e A
        (mem_periodicDiscreteConvectionShellLabels far k w |>.mp hw) (hsupp y hy)
    have h := hFar hscale e hdet center corner hΨ hcore hk₀ E hE₀ gate hG
      (fun n hn hne => (hne (hkE hn)).elim) (hDiff hscale hkhi) (mul_pos hc hL) P hsep i
    dsimp only at h
    have hScale : (R * Real.sqrt R) ^ 2 = R ^ 3 := by
      rw [mul_pow, Real.sq_sqrt (periodicDyadicScale_pos k).le, ← pow_succ]
    rw [integral_affineReceiver_cell_lone_eq_invCube hscale e hdet center corner hΨ hcore, hScale] at h
    exact h.trans_eq (by dsimp only [B, Q, R]; ring)
  have hcubes : (∑ k ∈ K, periodicDyadicScale k ^ 3) ≤ 2 * (D * scale) ^ 3 :=
    sum_periodicDyadicScale_cube_le K (mul_nonneg hD hscale.le) (fun k hk => (hwin k hk).1)
      (fun k hk => (hwin k hk).2.2.1)
  have hpart (i : Fin 3) : (∑ z ∈ far, ‖periodicDyadicDiscreteGaussianIsometry (g i) z‖ ^ 2) ≤
      B * (2 * (D * scale) ^ 3) := by
    rw [sum_periodicDiscreteConvection_by_shell]
    calc
      _ ≤ ∑ k ∈ K, B * periodicDyadicScale k ^ 3 := Finset.sum_le_sum (hrow i)
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hcubes hB
  have hcancel : scale⁻¹ ^ 3 * scale ^ 3 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hscale.ne', one_pow]
  have hSmooth : (∑ i : Fin 3, ∑ z ∈ far, ‖periodicDyadicDiscreteGaussianIsometry (g i) z‖ ^ 2) ≤
      (6 * C * G ^ 2 * D ^ 3 / (c * L) ^ (2 * m)) * (scale⁻¹ ^ 3 * Q ^ 2) := by
    calc
      _ ≤ ∑ _i : Fin 3, B * (2 * (D * scale) ^ 3) := Finset.sum_le_sum fun i _ => hpart i
      _ = (6 * C * G ^ 2 * D ^ 3 / (c * L) ^ (2 * m)) * (scale⁻¹ ^ 3 * scale ^ 3) *
          (scale⁻¹ ^ 3 * Q ^ 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, B]
        ring
      _ = _ := by rw [hcancel, mul_one]
  let M (i : Fin 3) (y : Space) := |e (Ψ y) i|
  have hMInt (i : Fin 3) : Integrable (M i) := by
    have hcont : Continuous (M i) := ((continuous_apply i).comp (e.continuous.comp hΨ)).abs
    apply hcont.integrable_of_hasCompactSupport
    refine hΨC.of_isClosed_subset (isClosed_tsupport _) (closure_mono ?_)
    intro y hy hzero
    exact hy (by simp [M, hzero])
  have hQ : 0 ≤ Q := integral_nonneg (fun _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  have hM (i : Fin 3) : (∫ y, M i y) ≤ Q :=
    integral_mono (hMInt i) (integrable_finset_sum _ (fun j _ => hMInt j))
      (fun y => Finset.single_le_sum (f := fun j => |e (Ψ y) j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  have hError : (∑ i : Fin 3, ∑ z ∈ far, ‖periodicDyadicDiscreteGaussianIsometry (f i) z -
      periodicDyadicDiscreteGaussianIsometry (g i) z‖ ^ 2) ≤
      3 * (bandVolume lo + bandVolume hi) * (scale⁻¹ ^ 3 * Q ^ 2) :=
    hGateError hscale hLower O hO e center Ψ hQ hM E hE₀ far
  calc
    _ ≤ ∑ i : Fin 3, ∑ z ∈ far, (2 * ‖periodicDyadicDiscreteGaussianIsometry (g i) z‖ ^ 2 +
        2 * ‖periodicDyadicDiscreteGaussianIsometry (f i) z -
          periodicDyadicDiscreteGaussianIsometry (g i) z‖ ^ 2) :=
      Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum (fun _ _ => norm_sq_le_twice_norm_sq_add_difference))
    _ ≤ 2 * ((6 * C * G ^ 2 * D ^ 3 / (c * L) ^ (2 * m)) * (scale⁻¹ ^ 3 * Q ^ 2)) +
        2 * (3 * (bandVolume lo + bandVolume hi) * (scale⁻¹ ^ 3 * Q ^ 2)) := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left hSmooth (by norm_num)) (mul_le_mul_of_nonneg_left hError (by norm_num))
    _ = _ := by ring

#print axioms exists_periodicAffineReceiver_exactAnnular_rootFarMass_le

set_option maxHeartbeats 1600000 in
/-- Prescribe the far mass tolerance before choosing one fixed spatial collar
    and one scale threshold. The conclusion concerns the exact annular
    projection and is uniform in the number of labels and shells. -/
theorem exists_periodicAffineReceiver_exactAnnular_rootFarMass_le_tol
    {lo hi c D δ : ℝ} (hlo : 0 < lo) (hhi : lo < hi) (hc : 0 < c) (hD : 0 ≤ D) (hδ : 0 < δ) :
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
          (∑ i : Fin 3, ∑ z ∈ far, ‖periodicDyadicDiscreteGaussianIsometry (f i) z‖ ^ 2) ≤
            δ * scale⁻¹ ^ 3 * (∫ y, ∑ j : Fin 3, |e (Ψ y) j|) ^ 2 := by
  obtain ⟨ε, hε, hεlo, hGap, scale₀, hscale₀, hLayer⟩ :=
    exists_periodicAnnularBoundaryLayerVolume_lt hlo hhi (show 0 < δ / 12 by positivity)
  obtain ⟨C, hC, hBound⟩ := exists_periodicAffineReceiver_exactAnnular_rootFarMass_le 1 hε hεlo hGap hD
  let U := C * D ^ 3
  let t := 1 + 2 * U / δ
  let L := t / c
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have ht : 1 ≤ t := le_add_of_nonneg_right (div_nonneg (mul_nonneg (by norm_num) hU) hδ.le)
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hL : 0 < L := div_pos ht₀ hc
  have hNear : U / (c * L) ^ 2 ≤ δ / 2 := by
    rw [show c * L = t by dsimp only [L]; field_simp]
    apply (div_le_iff₀ (pow_pos ht₀ 2)).2
    have hScale : δ / 2 * t = δ / 2 + U := by dsimp only [t]; field_simp
    have hSq : t ≤ t ^ 2 := by simpa only [pow_two, one_mul] using mul_le_mul_of_nonneg_right ht ht₀.le
    have h := mul_le_mul_of_nonneg_left hSq (show 0 ≤ δ / 2 by positivity)
    linarith only [hScale, h, hδ]
  refine ⟨L, hL, scale₀, hscale₀, ?_⟩
  intro scale hs ρ O hO center corner e hdet Ψ hΨ hΨC hcore hSupp E hE₀ A hA far f
  have hscale : 0 < scale := (zero_lt_one.trans_le hscale₀).trans_le hs
  obtain ⟨hInner, hVol⟩ := hLayer scale hs
  have h := hBound hscale hc hL hInner O hO center corner e hdet hΨ hΨC hcore hSupp E hE₀ A hA
  dsimp only at h
  refine h.trans ?_
  rw [mul_assoc (_ + _) (scale⁻¹ ^ 3), mul_assoc δ]
  refine mul_le_mul_of_nonneg_right ?_
    (mul_nonneg (pow_nonneg (inv_nonneg.mpr hscale.le) _) (sq_nonneg _))
  change U / (c * L) ^ 2 + 6 * (periodicAnnularBoundaryLayerVolume lo ε scale +
    periodicAnnularBoundaryLayerVolume hi ε scale) ≤ δ
  linarith only [hNear, hVol]

#print axioms exists_periodicAffineReceiver_exactAnnular_rootFarMass_le_tol

end NavierStokes
