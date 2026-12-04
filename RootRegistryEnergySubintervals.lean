import AffineResidualBridge

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 / 3 : ℝ≥0∞)) := ⟨by
  apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.div_ne_top (by simp) (by norm_num))).mp
  norm_num [ENNReal.toReal_div]⟩

set_option maxHeartbeats 900000 in
/-- A single registry stage controls a prefix's finite set of energy tests
    on every submeasure of the prefix interval. The tests and their norms
    can vary between prefixes. -/
theorem exists_diagonal_rootRegistryEnergyWork_on_submeasures
    (μ : ℕ → Measure ℝ) (tail : ∀ n, ℕ → Lp Packet (4 / 3) (μ n))
    (candidates : ∀ n, Finset (Lp Packet 4 (μ n)))
    (base : ℕ → ℕ) (δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n)
    (hTail : ∀ n, Tendsto (tail n) atTop (𝓝 0)) :
    let work (n m : ℕ) (φ : Lp Packet 4 (μ n)) (t : ℝ) :=
      realSobolevResidualPairing (tail n m t) (φ t)
    ∃ stage : ℕ → ℕ, StrictMono stage ∧ (∀ n, base n ≤ stage n) ∧
      ∀ n φ, φ ∈ candidates n → ∀ ν : Measure ℝ, ν ≤ μ n →
        Integrable (work n (stage n) φ) ν ∧ |∫ t, work n (stage n) φ t ∂ν| ≤ δ n := by
  classical
  intro work
  have hEventually (n : ℕ) : ∃ m : ℕ, ∀ m' ≥ m, ∀ φ ∈ candidates n, ‖tail n m'‖ * ‖φ‖ ≤ δ n := by
    apply eventually_atTop.mp
    apply (eventually_all_finset (candidates n)).mpr
    intro φ _
    have ht : Tendsto (fun m => ‖tail n m‖ * ‖φ‖) atTop (𝓝 0) := by
      simpa only [norm_zero, zero_mul] using (hTail n).norm.mul_const ‖φ‖
    exact (ht.eventually (Iio_mem_nhds (hδ n))).mono fun m hm =>
      (show ‖tail n m‖ * ‖φ‖ < δ n from hm).le
  choose first hFirst using hEventually
  let stage : ℕ → ℕ := Nat.rec (max (base 0) (first 0))
    (fun n m => max (m + 1) (max (base (n + 1)) (first (n + 1))))
  have hStage (n : ℕ) : max (base n) (first n) ≤ stage n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right _ _
  have hMono : StrictMono stage := strictMono_nat_of_lt_succ fun n =>
    Nat.lt_of_succ_le (le_max_left (stage n + 1) (max (base (n + 1)) (first (n + 1))))
  refine ⟨stage, hMono, fun n => (le_max_left _ _).trans (hStage n), ?_⟩
  intro n φ hφ ν hν
  let z := tail n (stage n)
  let pair (t : ℝ) := realSobolevResidualPairing (z t)
  have hz : MemLp (fun t => z t) (4 / 3) ν := (Lp.memLp z).mono_measure hν
  have hφLp : MemLp (fun t => φ t) 4 ν := (Lp.memLp φ).mono_measure hν
  have hp : MemLp pair (4 / 3) ν := hz.of_le
    ((realSobolevResidualPairing (F := C³)).continuous.comp_aestronglyMeasurable hz.aestronglyMeasurable)
    (Eventually.of_forall fun t => norm_realSobolevResidualPairing_apply_le (z t))
  obtain ⟨hint, hbound⟩ := integrable_and_abs_integral_energy_residual_le hp hφLp
  have hpNorm : (eLpNorm pair (4 / 3) ν).toReal ≤ ‖z‖ := by
    rw [Lp.norm_def]
    apply ENNReal.toReal_mono (Lp.memLp z).eLpNorm_lt_top.ne
    exact (eLpNorm_mono_ae (Eventually.of_forall fun t =>
      norm_realSobolevResidualPairing_apply_le (z t))).trans (eLpNorm_mono_measure _ hν)
  have hφNorm : (eLpNorm (fun t => φ t) 4 ν).toReal ≤ ‖φ‖ := by
    rw [Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.memLp φ).eLpNorm_lt_top.ne (eLpNorm_mono_measure _ hν)
  exact ⟨hint, hbound.trans ((mul_le_mul hpNorm hφNorm ENNReal.toReal_nonneg (norm_nonneg _)).trans
    (hFirst n (stage n) ((le_max_right _ _).trans (hStage n)) φ hφ))⟩

end NavierStokes
