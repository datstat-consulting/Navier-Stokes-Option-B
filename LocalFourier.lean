import GalerkinLimit
import GalerkinReality
import GalerkinWeightedMass

/-!
# Local evolution of summable Fourier data

The Galerkin limit solves the infinite Fourier system and preserves
solenoidality, Hermitian symmetry, and the mean on its common time interval.
-/

open Set Filter
open scoped Topology

namespace NavierStokes

theorem symmetricCutoff_waveBox (N : ℕ) : SymmetricCutoff (waveBox N) := by
  intro k hk
  refine mem_waveBox.mpr fun i => ?_
  simpa only [Pi.neg_apply, Int.cast_neg, abs_neg] using mem_waveBox.mp hk i

theorem zero_mem_waveBox (N : ℕ) : (0 : WaveVector) ∈ waveBox N := by
  apply mem_waveBox.mpr
  intro i
  simp

/-- Local solution of the projected Fourier equations, with uniform bounds for every
summable polynomial moment of the initial data. -/
theorem exists_fourier_solution_with_moments_of_mass {ν T B : ℝ} (hν : 0 < ν) (hT : 0 ≤ T)
    (c : WaveVector → ComplexVelocity) (hc : Summable (fun k => ‖c k‖))
    (hsmall : fourierMass c + (24 * B ^ 2 / Real.sqrt ν) * Real.sqrt T < B)
    (hd : ∀ k, waveDot k (c k) = 0) (hh : ∀ k, c (-k) = conjugateVelocity (c k)) :
    ∃ v : ℝ → WaveVector → ComplexVelocity,
      (∀ k, v 0 k = c k) ∧
      (∀ t ∈ Icc 0 T, Summable (fun k => ‖v t k‖) ∧ fourierMass (v t) ≤ B) ∧
      (∀ k t, t ∈ Icc 0 T → HasDerivWithinAt (fun s => v s k) (fourierRhs ν (v t) k) (Icc 0 T) t) ∧
      (∀ t ∈ Icc 0 T, (∀ k, waveDot k (v t k) = 0) ∧
        (∀ k, v t (-k) = conjugateVelocity (v t k)) ∧ v t 0 = c 0) ∧
      ∀ p : ℕ, Summable (fun k => waveWeight p k * ‖c k‖) →
        ∃ K ≥ (0 : ℝ), ∀ t ∈ Icc 0 T, Summable (fun k => waveWeight p k * ‖v t k‖) ∧
          (∑' k, waveWeight p k * ‖v t k‖) ≤ K := by
  classical
  have hB : 0 ≤ B := (add_nonneg (fourierMass_nonneg c) (by positivity)).trans hsmall.le
  let a₀ (n : ℕ) : ModeState (waveBox n) := fun k => c k
  have hm (n : ℕ) : modeMass (waveBox n) (a₀ n) ≤ fourierMass c := by
    calc
      _ = ∑ k ∈ waveBox n, ‖c k‖ := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [modeValue_of_mem _ hk]
      _ ≤ _ := hc.sum_le_tsum _ (fun _ _ => norm_nonneg _)
  have hdiv (n : ℕ) : SolenoidalModes (waveBox n) (a₀ n) := fun k => hd k
  have hreal (n : ℕ) : HermitianModes (waveBox n) (a₀ n) := by
    intro k
    by_cases hk : k ∈ waveBox n
    · rw [modeValue_of_mem _ hk, modeValue_of_mem _ (symmetricCutoff_waveBox n k hk)]
      exact hh k
    · have hn : -k ∉ waveBox n := fun h => hk (neg_neg k ▸ symmetricCutoff_waveBox n (-k) h)
      simp [hk, hn]
  choose a hi _hs ha hb using fun n =>
    exists_real_galerkin_on_of_mass hν hT (waveBox n) (a₀ n) (symmetricCutoff_waveBox n)
      ((add_le_add (hm n) le_rfl).trans_lt hsmall) (hdiv n) (hreal n)
  obtain ⟨φ, v, _, hv, hmass, hinit, hder⟩ := galerkin_limit_solves_fourier hν
    hB hT hc waveBox a
    eventually_mem_waveBox (fun n k => congrFun (hi n) k) ha (fun n t ht => (hb n t ht).1.le)
  refine ⟨v, hinit, hmass, hder, ?_, ?_⟩
  · intro t ht
    refine ⟨?_, ?_, ?_⟩
    · intro k
      have hl := ((waveDotCLM k).continuous.tendsto (v t k)).comp ((hv k).tendsto_at ht)
      refine tendsto_nhds_unique_of_eventuallyEq (by simpa only [Function.comp_apply, waveDotCLM_apply] using hl)
        tendsto_const_nhds (Eventually.of_forall fun n => ?_)
      change waveDot k (modeValue (waveBox (φ n)) (a (φ n) t) k) = 0
      by_cases hk : k ∈ waveBox (φ n)
      · rw [modeValue_of_mem _ hk]
        exact (hb (φ n) t ht).2.1 ⟨k, hk⟩
      · simp [hk]
    · intro k
      have hconj : Continuous conjugateVelocity :=
        continuous_pi fun i => Complex.conjCLE.continuous.comp (continuous_apply i)
      have hl := (hconj.tendsto (v t k)).comp ((hv k).tendsto_at ht)
      exact tendsto_nhds_unique_of_eventuallyEq ((hv (-k)).tendsto_at ht) hl
        (Eventually.of_forall fun n => (hb (φ n) t ht).2.2.1 k)
    · refine tendsto_nhds_unique_of_eventuallyEq ((hv 0).tendsto_at ht) tendsto_const_nhds
        (Eventually.of_forall fun n => ?_)
      change modeValue (waveBox (φ n)) (a (φ n) t) 0 = c 0
      rw [(hb (φ n) t ht).2.2.2, modeValue_of_mem _ (zero_mem_waveBox (φ n))]
  · intro p hp
    let C := ∑' k, waveWeight p k * ‖c k‖
    have hnonneg (k : WaveVector) : 0 ≤ waveWeight p k * ‖c k‖ :=
      mul_nonneg (waveWeight_nonneg p k) (norm_nonneg _)
    have hC : 0 ≤ C := tsum_nonneg hnonneg
    obtain ⟨K, hK, hestimate⟩ := uniform_weighted_galerkin_mass (T := T) p hν hB
    have hinitial (n : ℕ) : weightedModeMass p (waveBox n) (a n 0) ≤ C := by
      rw [hi n]
      calc
        _ = ∑ k ∈ waveBox n, waveWeight p k * ‖c k‖ := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [modeValue_of_mem _ hk]
        _ ≤ _ := hp.sum_le_tsum _ (fun k _ => hnonneg k)
    refine ⟨K * C, mul_nonneg hK hC, fun t ht => ?_⟩
    refine weighted_mass_le_of_galerkin_limit p (fun k => (hv k).tendsto_at ht) (fun n => ?_)
    have h := hestimate (waveBox (φ n)) (a (φ n)) (ha (φ n)) (fun s hs => (hb (φ n) s hs).1.le) t ht
    exact h.trans (mul_le_mul_of_nonneg_left (hinitial (φ n)) hK)

theorem exists_local_fourier_solution_with_moments {ν : ℝ} (hν : 0 < ν)
    (c : WaveVector → ComplexVelocity) (hc : Summable (fun k => ‖c k‖))
    (hd : ∀ k, waveDot k (c k) = 0) (hh : ∀ k, c (-k) = conjugateVelocity (c k)) :
    ∃ T > (0 : ℝ), ∃ v : ℝ → WaveVector → ComplexVelocity,
      (∀ k, v 0 k = c k) ∧
      (∀ t ∈ Icc 0 T, Summable (fun k => ‖v t k‖) ∧ fourierMass (v t) ≤ fourierMass c + 1) ∧
      (∀ k t, t ∈ Icc 0 T → HasDerivWithinAt (fun s => v s k) (fourierRhs ν (v t) k) (Icc 0 T) t) ∧
      (∀ t ∈ Icc 0 T, (∀ k, waveDot k (v t k) = 0) ∧
        (∀ k, v t (-k) = conjugateVelocity (v t k)) ∧ v t 0 = c 0) ∧
      ∀ p : ℕ, Summable (fun k => waveWeight p k * ‖c k‖) →
        ∃ K ≥ (0 : ℝ), ∀ t ∈ Icc 0 T, Summable (fun k => waveWeight p k * ‖v t k‖) ∧
          (∑' k, waveWeight p k * ‖v t k‖) ≤ K := by
  have hMB : fourierMass c < fourierMass c + 1 := by linarith
  have hT := fourierMassTime_pos hν (fourierMass_nonneg c) hMB
  exact ⟨_, hT, exists_fourier_solution_with_moments_of_mass hν hT.le c hc
    (fourierMassTime_small hν (fourierMass_nonneg c) hMB) hd hh⟩

/-- Local solution of the projected Fourier equations for real, solenoidal data of finite
Fourier mass. Each coefficient equation holds with a within derivative at the endpoints. -/
theorem exists_local_fourier_solution {ν : ℝ} (hν : 0 < ν)
    (c : WaveVector → ComplexVelocity) (hc : Summable (fun k => ‖c k‖))
    (hd : ∀ k, waveDot k (c k) = 0) (hh : ∀ k, c (-k) = conjugateVelocity (c k)) :
    ∃ T > (0 : ℝ), ∃ v : ℝ → WaveVector → ComplexVelocity,
      (∀ k, v 0 k = c k) ∧
      (∀ t ∈ Icc 0 T, Summable (fun k => ‖v t k‖) ∧ fourierMass (v t) ≤ fourierMass c + 1) ∧
      (∀ k t, t ∈ Icc 0 T → HasDerivWithinAt (fun s => v s k) (fourierRhs ν (v t) k) (Icc 0 T) t) ∧
      ∀ t ∈ Icc 0 T, (∀ k, waveDot k (v t k) = 0) ∧
        (∀ k, v t (-k) = conjugateVelocity (v t k)) ∧ v t 0 = c 0 := by
  obtain ⟨T, hT, v, hinit, hmass, hder, hconstraints, _⟩ :=
    exists_local_fourier_solution_with_moments hν c hc hd hh
  exact ⟨T, hT, v, hinit, hmass, hder, hconstraints⟩

end NavierStokes
