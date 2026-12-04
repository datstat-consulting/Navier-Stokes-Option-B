import PeriodicAffineTwoLowUniformSmall
import AnnularRecurrentOwnership

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical ENNReal

namespace NavierStokes

set_option maxHeartbeats 6000000 in
/-- A source test supported on two low Fourier inputs pairs with the
    physical source using only the low-frequency gradient energy. -/
theorem SolvesOn.norm_inner_twoLowSource_le_test_initialEnergy
    {T ν t M : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (ht : t ∈ Ico 0 T) (hM : 0 ≤ M)
    (J : Finset PeriodicSourceIndex) (G : PhysicalPeriodicSource)
    (hJ : ∀ z ∈ J, z.1.1 ∈ annularCutoffModes M ∧ z.2.1 ∈ annularCutoffModes M)
    (hG : ∀ z ∉ J, physicalPeriodicSourceBasis.repr G z = 0) :
    ‖⟪G, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ≤ ‖G‖ * (M ^ 2 * cellEnergy 0 u₀) := by
  classical
  let D := annularCutoffModes M
  let K := (D.product (Finset.univ : Finset (Fin 3))).product (D.product (Finset.univ : Finset (Fin 3)))
  let w (x : Space) := u (x, t)
  let F := normalizedFourierSourceAt hu zero_lt_one 0 t
  let f := physicalPeriodicSourceBasis.repr F
  let g := physicalPeriodicSourceBasis.repr G
  let H := ∑ n ∈ D, ∑ i : Fin 3, ‖gradientAmplitude w (n, i)‖ ^ 2
  let E := cellEnergy 0 u₀
  have hE : 0 ≤ E := cellEnergy_nonneg 0 u₀
  have hH : 0 ≤ H := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hw := hu.smoothPeriodicSolenoidal_slice ht
  have hsum := velocityModeEnergy_hasSum hw.1.continuous hw.2.1 0
  have henergy : (∑ n ∈ D, velocityModeEnergy w n) ≤ E :=
    (hsum.summable.sum_le_tsum D (fun n _ => velocityModeEnergy_nonneg w n)).trans
      (hsum.tsum_eq.trans_le (cellEnergy_le_initial hu hν ht 0))
  have hHbound : H ≤ M ^ 2 * E := by
    calc
      _ = ∑ n ∈ D, frequencyMagnitude n ^ 2 * velocityModeEnergy w n := by
        simp only [H, gradientAmplitude, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (frequencyMagnitude_nonneg _), mul_pow, velocityModeEnergy, Finset.mul_sum]
      _ ≤ ∑ n ∈ D, M ^ 2 * velocityModeEnergy w n := by
        apply Finset.sum_le_sum
        intro n hn
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (frequencyMagnitude_nonneg n) (mem_annularCutoffModes.mp hn).2 2)
          (velocityModeEnergy_nonneg w n)
      _ = M ^ 2 * ∑ n ∈ D, velocityModeEnergy w n := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left henergy (sq_nonneg _)
  have hJK : J ⊆ K := by
    intro z hz
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨(hJ z hz).1, Finset.mem_univ _⟩,
      Finset.mem_product.mpr ⟨(hJ z hz).2, Finset.mem_univ _⟩⟩
  have hGsum : (∑ z ∈ J, ‖g z‖ ^ 2) ≤ ‖G‖ ^ 2 := by
    have hs : HasSum (fun z => ‖g z‖ ^ 2) (‖g‖ ^ 2) := by
      have hsummable : Summable (fun z => ‖g z‖ ^ 2) := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp g)
      convert hsummable.hasSum using 1
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.norm_rpow_eq_tsum (by norm_num) g)
    exact ((hs.summable.sum_le_tsum J (fun _ _ => sq_nonneg _)).trans_eq hs.tsum_eq).trans_eq
      (congrArg (fun x : ℝ => x ^ 2) (physicalPeriodicSourceBasis.repr.norm_map G))
  have hFsum : (∑ z ∈ J, ‖f z‖ ^ 2) ≤ (M ^ 2 * E) ^ 2 := by
    have hKsum : (∑ z ∈ K, ‖f z‖ ^ 2) = H ^ 2 := by
      have hproduct (v : PeriodicSourceIndex → ℝ) :
          (∑ z ∈ K, v z) = ∑ n ∈ D, ∑ i : Fin 3, ∑ m ∈ D, ∑ j : Fin 3, v ((n, i), (m, j)) := by
        dsimp only [K]
        calc
          _ = ∑ x ∈ D.product (Finset.univ : Finset (Fin 3)),
              ∑ y ∈ D.product (Finset.univ : Finset (Fin 3)), v (x, y) := Finset.sum_product _ _ v
          _ = ∑ n ∈ D, ∑ i : Fin 3,
              ∑ y ∈ D.product (Finset.univ : Finset (Fin 3)), v ((n, i), y) :=
                Finset.sum_product _ _ (fun x => ∑ y ∈ D.product (Finset.univ : Finset (Fin 3)), v (x, y))
          _ = _ := by
            apply Finset.sum_congr rfl; intro n _
            apply Finset.sum_congr rfl; intro i _
            exact Finset.sum_product _ _ (fun y => v ((n, i), y))
      rw [hproduct]
      simp only [f, F, hu.physicalSource_repr_gradientAmplitude ht, norm_mul, mul_pow,
        H, Finset.sum_mul, Finset.mul_sum, pow_two]
      apply Finset.sum_congr rfl
      intro n hn
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro m hm
      apply Finset.sum_congr rfl
      intro j hj
      ring
    calc
      _ ≤ ∑ z ∈ K, ‖f z‖ ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg hJK (fun _ _ _ => sq_nonneg _)
      _ = H ^ 2 := hKsum
      _ ≤ _ := pow_le_pow_left₀ hH hHbound 2
  have hexpand : (∑ z ∈ J, g z • physicalPeriodicSourceBasis z) = G := by
    have hs := (physicalPeriodicSourceBasis.hasSum_repr G).tsum_eq
    rw [tsum_eq_sum (s := J) (fun z hz => by rw [hG z hz, zero_smul])] at hs
    exact hs
  have hinner : ⟪G, F⟫_ℂ = ∑ z ∈ J, (starRingEnd ℂ) (g z) * f z := by
    rw [← hexpand, sum_inner]
    apply Finset.sum_congr rfl
    intro z _
    rw [inner_smul_left, ← HilbertBasis.repr_apply_apply]
  have hsq : ‖⟪G, F⟫_ℂ‖ ^ 2 ≤ ‖G‖ ^ 2 * (M ^ 2 * E) ^ 2 := by
    rw [hinner]
    calc
      _ ≤ (∑ z ∈ J, ‖g z‖ * ‖f z‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun z _ => by simp only [norm_mul, Complex.norm_conj]; rfl)) 2
      _ ≤ (∑ z ∈ J, ‖g z‖ ^ 2) * (∑ z ∈ J, ‖f z‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq J (fun z => ‖g z‖) (fun z => ‖f z‖)
      _ ≤ _ := mul_le_mul hGsum hFsum (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (mul_nonneg (sq_nonneg _) hE))).mp
  simpa only [mul_pow] using hsq

end NavierStokes
