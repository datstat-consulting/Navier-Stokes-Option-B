import RootResidualRegistryDual
import AffineResidualBridge

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

noncomputable local instance rootRegistryEnergyInner : InnerProductSpace ℝ Packet :=
  InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet := rootRegistryEnergyInner.toInner

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 / 3 : ℝ≥0∞)) := ⟨by
  apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.div_ne_top (by simp) (by norm_num))).mp
  norm_num [ENNReal.toReal_div]⟩

private theorem integrable_rootRegistryEnergyWork {μ : Measure ℝ}
    (z : Lp Packet (4 / 3) μ) (φ : Lp Packet 4 μ) :
    Integrable (fun t => realSobolevResidualPairing (z t) (φ t)) μ := by
  have hz : MemLp (fun t => realSobolevResidualPairing (z t)) (4 / 3) μ :=
    (Lp.memLp z).of_le
      ((realSobolevResidualPairing (F := C³)).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable z))
      (Eventually.of_forall fun t => norm_realSobolevResidualPairing_apply_le (z t))
  exact (integrable_and_abs_integral_energy_residual_le hz (Lp.memLp φ)).1

set_option maxHeartbeats 750000 in
/-- Choose a registry stage for each prefix after fixing its finite set of
    candidate energy tests. The bound holds for every candidate, so the
    later test selection can use any of those candidates. -/
theorem exists_diagonal_rootRegistryEnergyWork_on_candidates
    {μ : Measure ℝ} (tail : ℕ → ℕ → Lp Packet (4 / 3) μ)
    (candidates : ℕ → Finset (Lp Packet 4 μ)) (base : ℕ → ℕ) (δ : ℕ → ℝ)
    (hδ : ∀ n, 0 < δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    (hTail : ∀ n, Tendsto (tail n) atTop (𝓝 0)) :
    let work (n m : ℕ) (φ : Lp Packet 4 μ) (t : ℝ) := realSobolevResidualPairing (tail n m t) (φ t)
    ∃ stage : ℕ → ℕ, StrictMono stage ∧ (∀ n, base n ≤ stage n) ∧
      (∀ n φ, φ ∈ candidates n → Integrable (work n (stage n) φ) μ) ∧
      (∀ n φ, φ ∈ candidates n → |∫ t, work n (stage n) φ t ∂μ| ≤ δ n) ∧
      ∀ test : ℕ → Lp Packet 4 μ, (∀ n, test n ∈ candidates n) →
        Tendsto (fun n => ∫ t, work n (stage n) (test n) t ∂μ) atTop (𝓝 0) := by
  classical
  intro work
  have hEach (n : ℕ) (φ : Lp Packet 4 μ) : Tendsto (fun m => ∫ t, work n m φ t ∂μ) atTop (𝓝 0) := by
    let P (z : Lp Packet (4 / 3) μ) := ∫ t, ⟪z t, φ t⟫_ℝ ∂μ
    have hP : Continuous P := continuous_rootResidualPairing_left φ
    have hP₀ : P 0 = 0 := by
      have hZero : (fun t => ⟪(0 : Lp Packet (4 / 3) μ) t, φ t⟫_ℝ) =ᵐ[μ] fun _ => 0 := by
        filter_upwards [Lp.coeFn_zero (μ := μ) (p := 4 / 3) (E := Packet)] with t ht
        change (0 : Lp Packet (4 / 3) μ) t = (0 : Packet) at ht
        change ⟪(0 : Lp Packet (4 / 3) μ) t, φ t⟫_ℝ = 0
        rw [ht, inner_zero_left]
      simpa only [P, integral_zero] using integral_congr_ae hZero
    have h := (hP.continuousAt.tendsto).comp (hTail n)
    change Tendsto (fun m => P (tail n m)) atTop (𝓝 (P 0)) at h
    rw [hP₀] at h
    exact h
  have hEventually (n : ℕ) : ∃ m : ℕ, ∀ m' ≥ m, ∀ φ ∈ candidates n, |∫ t, work n m' φ t ∂μ| ≤ δ n := by
    apply eventually_atTop.mp
    apply (eventually_all_finset (candidates n)).mpr
    intro φ _
    have hnorm := (hEach n φ).norm
    rw [norm_zero] at hnorm
    filter_upwards [hnorm.eventually (Iio_mem_nhds (hδ n))] with m hm
    exact (show ‖∫ t, work n m φ t ∂μ‖ < δ n from hm).le
  choose first hFirst using hEventually
  let stage : ℕ → ℕ := Nat.rec (max (base 0) (first 0)) (fun n m => max (m + 1) (max (base (n + 1)) (first (n + 1))))
  have hStage (n : ℕ) : max (base n) (first n) ≤ stage n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right _ _
  have hMono : StrictMono stage := strictMono_nat_of_lt_succ fun n =>
    Nat.lt_of_succ_le (le_max_left (stage n + 1) (max (base (n + 1)) (first (n + 1))))
  have hBound (n : ℕ) (φ : Lp Packet 4 μ) (hφ : φ ∈ candidates n) : |∫ t, work n (stage n) φ t ∂μ| ≤ δ n :=
    hFirst n (stage n) ((le_max_right _ _).trans (hStage n)) φ hφ
  refine ⟨stage, hMono, fun n => (le_max_left _ _).trans (hStage n),
    fun n φ _ => integrable_rootRegistryEnergyWork (tail n (stage n)) φ, hBound, ?_⟩
  intro test hTest
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n =>
    by simpa only [Real.norm_eq_abs] using hBound n (test n) (hTest n)) hδlim

/-- A finite-prefix energy test fixed before the registry stage admits
    a diagonal choice with vanishing registry work. -/
theorem exists_diagonal_rootRegistryEnergyWork
    {μ : Measure ℝ} (tail : ℕ → ℕ → Lp Packet (4 / 3) μ)
    (test : ℕ → Lp Packet 4 μ) (base : ℕ → ℕ) (δ : ℕ → ℝ)
    (hδ : ∀ n, 0 < δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    (hTail : ∀ n, Tendsto (tail n) atTop (𝓝 0)) :
    let work (n m : ℕ) (t : ℝ) := realSobolevResidualPairing (tail n m t) (test n t)
    ∃ stage : ℕ → ℕ, StrictMono stage ∧ (∀ n, base n ≤ stage n) ∧
      (∀ n, Integrable (work n (stage n)) μ) ∧
      (∀ n, |∫ t, work n (stage n) t ∂μ| ≤ δ n) ∧
      Tendsto (fun n => ∫ t, work n (stage n) t ∂μ) atTop (𝓝 0) := by
  intro work
  obtain ⟨stage, hMono, hBase, hInt, hBound, hLimit⟩ :=
    exists_diagonal_rootRegistryEnergyWork_on_candidates tail (fun n => {test n}) base δ hδ hδlim hTail
  exact ⟨stage, hMono, hBase, fun n => hInt n (test n) (Finset.mem_singleton_self _),
    fun n => hBound n (test n) (Finset.mem_singleton_self _), hLimit test fun n => Finset.mem_singleton_self _⟩

end NavierStokes
