import RootOwnedForceTimeNorm
import RootResidualExhaustion

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2

private theorem one_le_fourThirds : (1 : ℝ≥0∞) ≤ 4 / 3 := by
  apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.div_ne_top (by simp) (by norm_num))).mp
  norm_num [ENNReal.toReal_div]

theorem eLpNorm_fourThirds_finset_sum_toReal_le_of_caps {ι : Type*} {μ : Measure ℝ}
    (J : Finset ι) (f : ι → ℝ → Packet) (cap : ι → ℝ)
    (hMem : ∀ j ∈ J, MemLp (f j) (4 / 3) μ)
    (hCap : ∀ j ∈ J, (eLpNorm (f j) (4 / 3) μ).toReal ≤ cap j) :
    (eLpNorm (fun t => ∑ j ∈ J, f j t) (4 / 3) μ).toReal ≤ ∑ j ∈ J, cap j := by
  have hNonneg (j : ι) (hj : j ∈ J) : 0 ≤ cap j := ENNReal.toReal_nonneg.trans (hCap j hj)
  have hFn : (fun t => ∑ j ∈ J, f j t) = ∑ j ∈ J, f j := by
    funext t
    exact (Finset.sum_apply t J f).symm
  have hSum : eLpNorm (fun t => ∑ j ∈ J, f j t) (4 / 3) μ ≤ ENNReal.ofReal (∑ j ∈ J, cap j) := by
    rw [hFn, ENNReal.ofReal_sum_of_nonneg hNonneg]
    refine (eLpNorm_sum_le (fun j hj => (hMem j hj).aestronglyMeasurable) one_le_fourThirds).trans ?_
    exact Finset.sum_le_sum fun j hj => by
      rw [← ENNReal.ofReal_toReal (hMem j hj).eLpNorm_lt_top.ne]
      exact ENNReal.ofReal_le_ofReal (hCap j hj)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hSum).trans_eq
    (ENNReal.toReal_ofReal (Finset.sum_nonneg hNonneg))

private theorem eLpNorm_fourThirds_add_three_toReal_le {μ : Measure ℝ} {f g h : ℝ → Packet}
    (hf : MemLp f (4 / 3) μ) (hg : MemLp g (4 / 3) μ) (hh : MemLp h (4 / 3) μ) :
    (eLpNorm (f + g + h) (4 / 3) μ).toReal ≤ (eLpNorm f (4 / 3) μ).toReal +
      (eLpNorm g (4 / 3) μ).toReal + (eLpNorm h (4 / 3) μ).toReal := by
  haveI : Fact (1 ≤ (4 / 3 : ℝ≥0∞)) := ⟨one_le_fourThirds⟩
  rw [← Lp.norm_toLp _ ((hf.add hg).add hh), MemLp.toLp_add (hf.add hg) hh, MemLp.toLp_add hf hg]
  have h := (norm_add_le (hf.toLp f + hg.toLp g) (hh.toLp h)).trans
    (add_le_add (norm_add_le (hf.toLp f) (hg.toLp g)) le_rfl)
  simpa only [Lp.norm_toLp] using h

set_option maxHeartbeats 2300000 in
/-- The signed coordinate of the physical root residual tends to zero
    when its owned rows meet the summable thresholds and its terminal and
    registry terms vanish in the same strip time norm. -/
theorem tendsto_eLpNorm_signedRootLedger_of_ownedRows
    {K : Set V} (hK : IsCompact K) {s T L M a b : ℝ} (hs : 0 ≤ s) (hL : 0 ≤ L)
    {scale ε : ℕ → ℝ} {root : ℕ → ℕ} (hscale : ∀ j, 0 < scale j)
    (hminimum : ∀ n, FutureMinimum scale (root n)) (hroot : Tendsto root atTop atTop)
    (hε : ∀ j, 0 ≤ ε j) (hεsum : Summable ε)
    (J : ℕ → Finset ℕ) (hJ : ∀ n j, j ∈ J n → root n ≤ j)
    (window : ℕ → ℕ → Set ℝ) (hWindow : ∀ n j, j ∈ J n → MeasurableSet (window n j))
    (row : ∀ n j, j ∈ J n → RootOwnedForceEnergyRow K hs T L (scale j / scale (root n)) (ε j))
    (hInside : ∀ n j (hj : j ∈ J n), window n j ⊆ Icc (row n j hj).left (row n j hj).right)
    (hFrame : ∀ n j (hj : j ∈ J n),
      ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc (row n j hj).left (row n j hj).right)),
        ‖((row n j hj).frame t).symm.toContinuousLinearMap‖ ≤ M)
    (childForce : ℕ → ℕ → ℝ → Packet) (force boundary registry : ℕ → ℝ → Packet) :
    let μ := (volume : Measure ℝ).restrict (Ioc a b)
    let neg := negativeBesselSnapshot (F := C³) s hs
    let localForce (n j : ℕ) (t : ℝ) := neg ((window n j).indicator (childForce n j) t)
    (∀ n j (hj : j ∈ J n), ∀ᵐ t ∂(μ.restrict (window n j)), neg (childForce n j t) =
      neg ((row n j hj).pullback (div_pos (hscale j) (hscale (root n))) t)) →
    (∀ n, ∀ᵐ t ∂μ, neg (force n t) = (∑ j ∈ J n, localForce n j t) + boundary n t + registry n t) →
    (∀ n, MemLp (boundary n) (4 / 3) μ) → (∀ n, MemLp (registry n) (4 / 3) μ) →
    Tendsto (fun n => (eLpNorm (boundary n) (4 / 3) μ).toReal) atTop (𝓝 0) →
    Tendsto (fun n => (eLpNorm (registry n) (4 / 3) μ).toReal) atTop (𝓝 0) →
    (∀ n, MemLp (fun t => neg (force n t)) (4 / 3) μ) ∧
    Tendsto (fun n => (eLpNorm (fun t => neg (force n t)) (4 / 3) μ).toReal) atTop (𝓝 0) := by
  intro μ neg localForce hActual hLedger hB hR hBlim hRlim
  let C := L * (max 1 M ^ (2 : ℕ)) ^ (s / 2)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  let localSum (n : ℕ) (t : ℝ) := ∑ j ∈ J n, localForce n j t
  let R (n : ℕ) (t : ℝ) := neg (force n t)
  let total (n : ℕ) := localSum n + boundary n + registry n
  have hOwned (n j : ℕ) (hj : j ∈ J n) : MemLp (localForce n j) (4 / 3) μ ∧
      (eLpNorm (localForce n j) (4 / 3) μ).toReal ≤ C * ε j :=
    memLp_ownedForce_negativeBessel_of_row hK hs ((one_le_div (hscale (root n))).mpr (hminimum n j (hJ n j hj))) hL
      (row n j hj) (hFrame n j hj) (hWindow n j hj) (hInside n j hj) (childForce n j) (hActual n j hj)
  have hS (n : ℕ) : MemLp (localSum n) (4 / 3) μ :=
    memLp_finset_sum (J n) (fun j hj => (hOwned n j hj).1)
  have hEq (n : ℕ) : R n =ᵐ[μ] total n := by
    filter_upwards [hLedger n] with t ht
    simpa only [R, total, localSum, Pi.add_apply] using ht
  have hMem (n : ℕ) : MemLp (R n) (4 / 3) μ :=
    (((hS n).add (hB n)).add (hR n)).ae_eq (hEq n).symm
  refine ⟨hMem, ?_⟩
  have hSup (n : ℕ) : (eLpNorm (localSum n) (4 / 3) μ).toReal ≤ ∑ j ∈ J n, C * ε j :=
    eLpNorm_fourThirds_finset_sum_toReal_le_of_caps (J n) (localForce n) (fun j => C * ε j)
      (fun j hj => (hOwned n j hj).1) (fun j hj => (hOwned n j hj).2)
  let cap (n : ℕ) := (∑ j ∈ J n, C * ε j) + (eLpNorm (boundary n) (4 / 3) μ).toReal +
    (eLpNorm (registry n) (4 / 3) μ).toReal
  have hCap (n : ℕ) : (eLpNorm (R n) (4 / 3) μ).toReal ≤ cap n := by
    rw [eLpNorm_congr_ae (hEq n)]
    exact (eLpNorm_fourThirds_add_three_toReal_le (hS n) (hB n) (hR n)).trans
      (add_le_add (add_le_add (hSup n) le_rfl) le_rfl)
  have hLim : Tendsto cap atTop (𝓝 0) := tendsto_rootResidual_of_prefix_with_tolerance_tail hC hε hεsum hroot
    J hJ cap (fun n => (eLpNorm (boundary n) (4 / 3) μ).toReal)
    (fun n => (eLpNorm (registry n) (4 / 3) μ).toReal) (fun _ j => C * ε j)
    (fun _ => rfl) (fun _ j _ => (Real.norm_of_nonneg (mul_nonneg hC (hε j))).le) hBlim hRlim
  exact squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) (Eventually.of_forall hCap) hLim

#print axioms tendsto_eLpNorm_signedRootLedger_of_ownedRows

end NavierStokes
