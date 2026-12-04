import GalerkinTails

/-!
# Strong Fourier convergence

Uniform convergence of the individual modes and uniform summability of the
tails upgrade the Galerkin subsequence to uniform convergence in Fourier mass.
-/

open Set Filter
open scoped Topology

namespace NavierStokes

theorem uniform_tsum_norm_sub_of_mode_tails {J : Type*}
    {f : ℕ → J → WaveVector → ComplexVelocity} {v : J → WaveVector → ComplexVelocity}
    (hmode : ∀ k, TendstoUniformly (fun n t => f n t k) (fun t => v t k) atTop)
    (htail : ∀ ε > (0 : ℝ), ∃ Q : Finset WaveVector,
      ∀ n t (P : Finset WaveVector), Disjoint P Q → (∑ k ∈ P, ‖f n t k‖) ≤ ε) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ t, (∑' k, ‖f n t k - v t k‖) < ε := by
  classical
  intro ε hε
  obtain ⟨Q, hQ⟩ := htail (ε / 4) (by positivity)
  have hv (t : J) (P : Finset WaveVector) (hP : Disjoint P Q) : (∑ k ∈ P, ‖v t k‖) ≤ ε / 4 :=
    le_of_tendsto' (tendsto_finset_sum P fun k _ => ((hmode k).tendsto_at t).norm) (fun n => hQ n t P hP)
  let δ := (ε / 4) / ((Q.card : ℝ) + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hnear : ∀ᶠ n in atTop, ∀ k ∈ Q, ∀ t, dist (v t k) (f n t k) < δ :=
    (eventually_all_finset Q).mpr fun k _ => Metric.tendstoUniformly_iff.mp (hmode k) δ hδ
  filter_upwards [hnear] with n hn
  intro t
  have hQdiff : (∑ k ∈ Q, ‖f n t k - v t k‖) ≤ ε / 4 := by
    calc
      _ ≤ ∑ _k ∈ Q, δ := by
        apply Finset.sum_le_sum
        intro k hk
        rw [← dist_eq_norm, dist_comm]
        exact (hn k hk t).le
      _ ≤ ε / 4 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have he : ((Q.card : ℝ) + 1) * δ = ε / 4 := by dsimp only [δ]; field_simp
        rw [← he]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le
  have hdiff (P : Finset WaveVector) : (∑ k ∈ P, ‖f n t k - v t k‖) ≤ ε / 2 + ε / 4 := by
    let D := P \ (P ∩ Q)
    have hD : Disjoint D Q := by
      apply Finset.disjoint_left.mpr
      intro k hk hkQ
      obtain ⟨hkP, hkn⟩ := Finset.mem_sdiff.mp hk
      exact hkn (Finset.mem_inter.mpr ⟨hkP, hkQ⟩)
    have hfar : (∑ k ∈ D, ‖f n t k - v t k‖) ≤ ε / 2 := by
      calc
        _ ≤ ∑ k ∈ D, (‖f n t k‖ + ‖v t k‖) := Finset.sum_le_sum fun _ _ => norm_sub_le _ _
        _ = _ + _ := Finset.sum_add_distrib
        _ ≤ _ := by linarith [hQ n t D hD, hv t D hD]
    have hlocal : (∑ k ∈ P ∩ Q, ‖f n t k - v t k‖) ≤ ε / 4 :=
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        (fun _ _ _ => norm_nonneg _)).trans hQdiff
    rw [← Finset.sum_sdiff (Finset.inter_subset_left : P ∩ Q ⊆ P)]
    exact add_le_add hfar hlocal
  exact (Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) hdiff).trans_lt (by linarith)

/-- Compactness in the full Fourier mass for Galerkin approximations to a fixed initial profile. -/
theorem galerkin_subseq_uniform_mass {ν M T : ℝ} {c : WaveVector → ComplexVelocity}
    (hν : 0 < ν) (hM : 0 ≤ M) (hT : 0 ≤ T) (hc : Summable (fun k => ‖c k‖))
    (S : ℕ → Finset WaveVector) (a : (n : ℕ) → ℝ → ModeState (S n))
    (hini : ∀ n (k : {k // k ∈ S n}), a n 0 k = c k)
    (ha : ∀ n t, t ∈ Icc 0 T → HasDerivAt (a n) (galerkinRhs ν (S n) (a n t)) t)
    (hbound : ∀ n t, t ∈ Icc 0 T → modeMass (S n) (a n t) ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ v : WaveVector → BoundedContinuousFunction (Icc (0 : ℝ) T) ComplexVelocity,
        (∀ k, TendstoUniformly (fun n (t : Icc (0 : ℝ) T) => modeValue (S (φ n)) (a (φ n) t) k)
          (v k) atTop) ∧
        (∀ (t : Icc (0 : ℝ) T), Summable (fun k => ‖v k t‖) ∧ (∑' k, ‖v k t‖) ≤ M) ∧
        ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ (t : Icc (0 : ℝ) T),
          (∑' k, ‖modeValue (S (φ n)) (a (φ n) t) k - v k t‖) < ε := by
  obtain ⟨φ, hφ, v, hlim, hv⟩ := galerkin_subseq_mode_tendstoUniformly hν.le hM S a ha hbound
  refine ⟨φ, hφ, v, hlim, hv, uniform_tsum_norm_sub_of_mode_tails hlim ?_⟩
  intro ε hε
  obtain ⟨Q, hQ⟩ := galerkin_uniform_mass_tails hν hM hT hc S a hini ha hbound hε
  exact ⟨Q, fun n => hQ (φ n)⟩

end NavierStokes
