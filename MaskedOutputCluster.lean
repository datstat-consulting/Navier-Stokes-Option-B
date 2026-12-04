import ClusterPointwisePayment
import HighRatioPayment

open Filter MeasureTheory Set
open scoped Classical

namespace NavierStokes

/-- The finite output detector obtained by summing the sectors whose
    primary ownership intervals contain the current time. -/
noncomputable def maskedOutputCluster {ι ρ : Type*} [DecidableEq ι]
    (primary : Finset ι) (sectors : Finset ρ) (intervals : ι → Set ℝ)
    (coeff : ι → ℂ) (G : ι → ρ → ℝ → WaveVector → ComplexVelocity)
    (t : ℝ) (k : WaveVector) : ComplexVelocity := by
  classical
  exact ∑ i ∈ primary.filter (fun i => t ∈ intervals i), coeff i • ∑ j ∈ sectors, G i j t k

set_option maxHeartbeats 8000000 in
/-- The output-frequency ℓ¹ norm of the masked cluster depends on the
    overlap multiplicity, not on the total number of primary detectors. -/
theorem sum_norm_maskedOutputCluster_le {ι ρ : Type*} [DecidableEq ι]
    (primary : Finset ι) (sectors : Finset ρ) (intervals : ι → Set ℝ)
    (coeff : ι → ℂ) (G : ι → ρ → ℝ → WaveVector → ComplexVelocity)
    (S : Finset WaveVector) (t C : ℝ) (M : ℕ)
    (hC : 0 ≤ C) (hcoeff : ∑ i ∈ primary, ‖coeff i‖ ^ 2 ≤ 1)
    (hoverlap : (primary.filter (fun i => t ∈ intervals i)).card ≤ M)
    (hsector : ∀ i ∈ primary, t ∈ intervals i → ∀ j ∈ sectors, (∑ k ∈ S, ‖G i j t k‖) ≤ C) :
    (∑ k ∈ S, ‖maskedOutputCluster primary sectors intervals coeff G t k‖) ≤
      (sectors.card : ℝ) * C * Real.sqrt M := by
  classical
  let active := primary.filter (fun i => t ∈ intervals i)
  let A : ℝ := (sectors.card : ℝ) * C
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hcard : (active.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hoverlap
  have hcoeffActive : (∑ i ∈ active, ‖coeff i‖ ^ 2) ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => sq_nonneg ‖coeff i‖)).trans hcoeff
  have hcoeffSum : (∑ i ∈ active, ‖coeff i‖) ≤ Real.sqrt M := by
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt active (fun _ => (1 : ℝ)) (fun i => ‖coeff i‖)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hroot : Real.sqrt (∑ i ∈ active, ‖coeff i‖ ^ 2) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt hcoeffActive
    calc
      _ ≤ Real.sqrt (active.card : ℝ) * Real.sqrt (∑ i ∈ active, ‖coeff i‖ ^ 2) := hcs
      _ ≤ Real.sqrt (M : ℝ) * 1 :=
        mul_le_mul (Real.sqrt_le_sqrt hcard) hroot (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := mul_one _
  have hsectorSum (i : ι) (hi : i ∈ active) :
      (∑ k ∈ S, ‖∑ j ∈ sectors, G i j t k‖) ≤ A := by
    calc
      _ ≤ ∑ k ∈ S, ∑ j ∈ sectors, ‖G i j t k‖ :=
        Finset.sum_le_sum fun k _ => norm_sum_le _ _
      _ = ∑ j ∈ sectors, ∑ k ∈ S, ‖G i j t k‖ := Finset.sum_comm
      _ ≤ ∑ _j ∈ sectors, C := Finset.sum_le_sum fun j hj =>
        hsector i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2 j hj
      _ = A := by simp [A, nsmul_eq_mul]
  change (∑ k ∈ S, ‖∑ i ∈ active, coeff i • ∑ j ∈ sectors, G i j t k‖) ≤ A * Real.sqrt M
  calc
    _ ≤ ∑ k ∈ S, ∑ i ∈ active, ‖coeff i‖ * ‖∑ j ∈ sectors, G i j t k‖ := by
      apply Finset.sum_le_sum
      intro k hk
      calc
        _ ≤ ∑ i ∈ active, ‖coeff i • ∑ j ∈ sectors, G i j t k‖ := norm_sum_le _ _
        _ = _ := by simp only [norm_smul]
    _ = ∑ i ∈ active, ‖coeff i‖ * ∑ k ∈ S, ‖∑ j ∈ sectors, G i j t k‖ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ active, ‖coeff i‖ * A := Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (hsectorSum i hi) (norm_nonneg _)
    _ = A * ∑ i ∈ active, ‖coeff i‖ := by rw [← Finset.sum_mul, mul_comm]
    _ ≤ A * Real.sqrt M := mul_le_mul_of_nonneg_left hcoeffSum hA

/-- Measurable ownership masks preserve strong measurability of each
    output mode of a finite detector cluster. -/
theorem aestronglyMeasurable_maskedOutputCluster {ι ρ : Type*} [DecidableEq ι] {μ : Measure ℝ}
    (primary : Finset ι) (sectors : Finset ρ) (intervals : ι → Set ℝ)
    (coeff : ι → ℂ) (G : ι → ρ → ℝ → WaveVector → ComplexVelocity) (k : WaveVector)
    (hinterval : ∀ i ∈ primary, MeasurableSet (intervals i))
    (hG : ∀ i ∈ primary, ∀ j ∈ sectors, AEStronglyMeasurable (fun t => G i j t k) μ) :
    AEStronglyMeasurable (fun t => maskedOutputCluster primary sectors intervals coeff G t k) μ := by
  classical
  have hsum : AEStronglyMeasurable (fun t => ∑ i ∈ primary,
      (intervals i).indicator (fun t => coeff i • ∑ j ∈ sectors, G i j t k) t) μ := by
    have hterm (i : ι) (hi : i ∈ primary) : AEStronglyMeasurable
        ((intervals i).indicator (fun t => coeff i • ∑ j ∈ sectors, G i j t k)) μ := by
      have hi' : AEStronglyMeasurable (fun t => ∑ j ∈ sectors, G i j t k) μ := by
        have h := Finset.aestronglyMeasurable_sum sectors (fun j hj => hG i hi j hj)
        convert h using 1
        ext t
        simp only [Finset.sum_apply]
      exact (hi'.const_smul (coeff i)).indicator (hinterval i hi)
    have h := Finset.aestronglyMeasurable_sum primary hterm
    convert h using 1
    ext t
    simp only [Finset.sum_apply]
  apply hsum.congr
  filter_upwards with t
  unfold maskedOutputCluster
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases ht : t ∈ intervals i
  · simp [ht]
  · simp [ht]

end NavierStokes
