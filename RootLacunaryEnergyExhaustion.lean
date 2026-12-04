import RootLacunaryEnergyPairing
import RootHalfScaleShellOccupation

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

private theorem tendsto_rootPhysicalEnergyWork_halfScale_prefix
    {scale ε : ℕ → ℝ} {root : ℕ → ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hscale : ∀ j, 0 < scale j) (hminimum : ∀ n, FutureMinimum scale (root n))
    (hroot : Tendsto root atTop atTop) (hε : ∀ j, 0 ≤ ε j) (hεsum : Summable ε)
    (J : ℕ → Finset ℕ) (hJ : ∀ n j, j ∈ J n → root n ≤ j)
    (work : ℕ → ℕ → ℝ)
    (hwork : ∀ n j, j ∈ J n →
      |work n j| ≤ C * ((scale j / scale (root n)) ^ (-(1 / 2) : ℝ) * ε j)) :
    Tendsto (fun n => ∑ j ∈ J n, work n j) atTop (𝓝 0) := by
  have htail : Tendsto (fun n => C * ∑' j, ε (j + root n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((tendsto_sum_nat_add ε).comp hroot).const_mul C
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) htail
  calc
    _ ≤ ∑ j ∈ J n, ‖work n j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ J n, C * ((scale j / scale (root n)) ^ (-(1 / 2) : ℝ) * ε j) :=
      Finset.sum_le_sum (fun j hj => by simpa only [Real.norm_eq_abs] using hwork n j hj)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (rootHalfScale_prefix_le_tolerance_tail hscale (hminimum n) hε hεsum (J n) (hJ n)) hC

set_option maxHeartbeats 1200000 in
/-- The signed finite-prefix residual does vanishing energy work when its
    active child windows obey the half-scale tolerance bound, and when the
    initial, terminal and actual registry work all vanish. -/
theorem integrable_and_tendsto_signedRootEnergyPairing_of_halfScale
    {μ : Measure ℝ} {s : ℝ} (hs : 0 ≤ s)
    {scale ε : ℕ → ℝ} {root : ℕ → ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hscale : ∀ j, 0 < scale j) (hminimum : ∀ n, FutureMinimum scale (root n))
    (hroot : Tendsto root atTop atTop) (hε : ∀ j, 0 ≤ ε j) (hεsum : Summable ε)
    (J : ℕ → Finset ℕ) (hJ : ∀ n j, j ∈ J n → root n ≤ j)
    (window : ℕ → ℕ → Set ℝ) (hWindow : ∀ n j, j ∈ J n → MeasurableSet (window n j))
    (R tail start terminal test testCoordinate : ℕ → ℝ → Packet)
    (childForce : ℕ → ℕ → ℝ → Packet)
    (hTest : ∀ n, ∀ᵐ t ∂μ, RepresentsFourierSobolev s (test n t) (testCoordinate n t)) :
    let F (n j : ℕ) := (window n j).indicator (childForce n j)
    let work (n : ℕ) (f : ℝ → Packet) (t : ℝ) := (⟪f t, test n t⟫_ℂ).re
    let paired (n : ℕ) (f : ℝ → Packet) (t : ℝ) := realSobolevResidualPairing (f t) (testCoordinate n t)
    (∀ n, ∀ᵐ t ∂μ, R n t = negativeBesselSnapshot s hs (start n t) +
      (∑ j ∈ J n, negativeBesselSnapshot s hs (F n j t)) +
      negativeBesselSnapshot s hs (terminal n t) + tail n t) →
    (∀ n, Integrable (work n (start n)) μ) →
    (∀ n j, j ∈ J n → Integrable (work n (childForce n j)) (μ.restrict (window n j))) →
    (∀ n, Integrable (work n (terminal n)) μ) →
    (∀ n, Integrable (paired n (tail n)) μ) →
    (∀ n j, j ∈ J n → |∫ t, work n (childForce n j) t ∂(μ.restrict (window n j))| ≤
      C * ((scale j / scale (root n)) ^ (-(1 / 2) : ℝ) * ε j)) →
    Tendsto (fun n => ∫ t, work n (start n) t ∂μ) atTop (𝓝 0) →
    Tendsto (fun n => ∫ t, work n (terminal n) t ∂μ) atTop (𝓝 0) →
    Tendsto (fun n => ∫ t, paired n (tail n) t ∂μ) atTop (𝓝 0) →
    (∀ n, Integrable (paired n (R n)) μ) ∧ Tendsto (fun n => ∫ t, paired n (R n) t ∂μ) atTop (𝓝 0) := by
  intro F work paired hLedger hStart hChild hTerminal hTail hStep hStartLim hTerminalLim hTailLim
  have hWorkInd (n j : ℕ) (hj : j ∈ J n) : Integrable (work n (F n j)) μ ∧
      (∫ t, work n (F n j) t ∂μ) = ∫ t, work n (childForce n j) t ∂(μ.restrict (window n j)) :=
    integrable_and_integral_indicator_rootEnergyWork (hWindow n j hj) (childForce n j) (test n) (hChild n j hj)
  have hEq (n : ℕ) : Integrable (paired n (R n)) μ ∧
      (∫ t, paired n (R n) t ∂μ) = (∫ t, work n (start n) t ∂μ) +
        (∑ j ∈ J n, ∫ t, work n (F n j) t ∂μ) +
        (∫ t, work n (terminal n) t ∂μ) + (∫ t, paired n (tail n) t ∂μ) :=
    integrable_and_integral_signedRootResidualEnergy_eq_sum hs (J n) (R n) (tail n) (start n) (terminal n)
      (test n) (testCoordinate n) (F n) (hTest n) (hLedger n) (hStart n)
      (fun j hj => (hWorkInd n j hj).1) (hTerminal n) (hTail n)
  have hCap (n j : ℕ) (hj : j ∈ J n) : |∫ t, work n (F n j) t ∂μ| ≤
      C * ((scale j / scale (root n)) ^ (-(1 / 2) : ℝ) * ε j) := by
    rw [(hWorkInd n j hj).2]
    exact hStep n j hj
  have hStepLim := tendsto_rootPhysicalEnergyWork_halfScale_prefix hC hscale hminimum hroot hε hεsum
    J hJ (fun n j => ∫ t, work n (F n j) t ∂μ) hCap
  refine ⟨fun n => (hEq n).1, ?_⟩
  have hLim : Tendsto (fun n => (∫ t, work n (start n) t ∂μ) +
      (∑ j ∈ J n, ∫ t, work n (F n j) t ∂μ) +
      (∫ t, work n (terminal n) t ∂μ) + (∫ t, paired n (tail n) t ∂μ)) atTop (𝓝 0) := by
    simpa only [add_zero] using (((hStartLim.add hStepLim).add hTerminalLim).add hTailLim)
  exact hLim.congr fun n => (hEq n).2.symm

end NavierStokes
