import GalerkinModeBounds
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Compactness of the Galerkin mode trajectories

Arzelà–Ascoli gives compactness for each frequency. Compactness of the
countable product then produces one subsequence for all frequencies.
-/

open Set Filter
open scoped Topology

namespace NavierStokes

theorem sum_norm_modeValue_eq_inter {S : Finset WaveVector} (a : ModeState S)
    (Q : Finset WaveVector) : (∑ k ∈ Q, ‖modeValue S a k‖) = ∑ k ∈ Q ∩ S, ‖modeValue S a k‖ := by
  classical
  symm
  apply Finset.sum_subset Finset.inter_subset_left
  intro k hk hn
  have hkn : k ∉ S := fun h => hn (Finset.mem_inter.mpr ⟨hk, h⟩)
  simp [hkn]

/-- The Fourier mass also bounds sums over any other finite set of modes. -/
theorem sum_norm_modeValue_le_modeMass {S : Finset WaveVector} (a : ModeState S)
    (Q : Finset WaveVector) : (∑ k ∈ Q, ‖modeValue S a k‖) ≤ modeMass S a := by
  classical
  rw [sum_norm_modeValue_eq_inter]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => norm_nonneg _

/-- A bounded sequence of Galerkin trajectories has a subsequence converging uniformly
in time at every fixed frequency. Its limit inherits the full mass bound. -/
theorem galerkin_subseq_mode_tendstoUniformly {ν M T : ℝ} (hν : 0 ≤ ν) (hM : 0 ≤ M)
    (S : ℕ → Finset WaveVector) (a : (n : ℕ) → ℝ → ModeState (S n))
    (ha : ∀ n t, t ∈ Icc 0 T → HasDerivAt (a n) (galerkinRhs ν (S n) (a n t)) t)
    (hbound : ∀ n t, t ∈ Icc 0 T → modeMass (S n) (a n t) ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ v : WaveVector → BoundedContinuousFunction (Icc (0 : ℝ) T) ComplexVelocity,
        (∀ k, TendstoUniformly (fun n (t : Icc (0 : ℝ) T) => modeValue (S (φ n)) (a (φ n) t) k)
          (v k) atTop) ∧ ∀ (t : Icc (0 : ℝ) T),
            Summable (fun k => ‖v k t‖) ∧ (∑' k, ‖v k t‖) ≤ M := by
  let F (n : ℕ) (k : WaveVector) : BoundedContinuousFunction (Icc (0 : ℝ) T) ComplexVelocity :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun t => modeValue (S n) (a n t) k)
      (lipschitzOnWith_galerkin_mode hν hM (ha n) (hbound n) k).continuousOn.restrict M
      (fun t => (norm_modeValue_le_modeMass (a n t) k).trans (hbound n t t.property))
  let K (k : WaveVector) := closure (range (fun n => F n k))
  have hK (k : WaveVector) : IsCompact (K k) := by
    apply BoundedContinuousFunction.arzela_ascoli (Metric.closedBall 0 M) (isCompact_closedBall _ _)
    · rintro f t ⟨n, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_modeValue_le_modeMass (a n t) k).trans (hbound n t t.property)
    · apply UniformEquicontinuous.equicontinuous
      refine Metric.uniformEquicontinuous_iff.mpr (fun ε hε => ?_)
      let C : ℝ := (modeTimeBound ν k M).toNNReal
      have hC : 0 ≤ C := NNReal.coe_nonneg _
      have hCp : 0 < C + 1 := by linarith
      refine ⟨ε / (C + 1), div_pos hε hCp, fun x y hxy i => ?_⟩
      obtain ⟨n, hn⟩ := i.property
      rw [← hn]
      calc
        _ ≤ C * dist x y := (lipschitzOnWith_galerkin_mode hν hM (ha n) (hbound n) k).dist_le_mul
          x x.property y y.property
        _ ≤ dist x y * (C + 1) := by
          rw [mul_comm C]
          exact mul_le_mul_of_nonneg_left (by linarith) dist_nonneg
        _ < ε := (lt_div_iff₀ hCp).mp hxy
  obtain ⟨v, _, φ, hφ, hv⟩ := (isCompact_pi_infinite hK).tendsto_subseq (x := F)
    (fun n k => subset_closure ⟨n, rfl⟩)
  have hlim (k : WaveVector) : TendstoUniformly
      (fun n (t : Icc (0 : ℝ) T) => modeValue (S (φ n)) (a (φ n) t) k) (v k) atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp (tendsto_pi_nhds.mp hv k)
  refine ⟨φ, hφ, v, hlim, fun t => ?_⟩
  have hsum (Q : Finset WaveVector) : (∑ k ∈ Q, ‖v k t‖) ≤ M := by
    apply le_of_tendsto' (tendsto_finset_sum Q fun k _ => ((hlim k).tendsto_at t).norm)
    intro n
    exact (sum_norm_modeValue_le_modeMass (a (φ n) t) Q).trans (hbound (φ n) t t.property)
  exact ⟨summable_of_sum_le (fun _ => norm_nonneg _) hsum,
    Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) hsum⟩

end NavierStokes
