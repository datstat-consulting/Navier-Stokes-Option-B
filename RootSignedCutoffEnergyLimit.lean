import RootLacunaryEnergyExhaustion
import AffineCutoffGradientProduct
import RootRealProjectedResidualWork

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2

private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ
private noncomputable abbrev cutoff (χ : Space → ℝ) (k : ℕ) := scaledCutoff (↑(k + 1) : ℝ) χ

set_option maxHeartbeats 1500000 in
/-- One signed ledger history supplies the physical residual work limit on
    every expanding cutoff and fixed time strip. The real projection of its
    packet force is the residual of the approximating physical equation.
    The positive coordinates are local to the strip and cutoff. -/
theorem tendsto_affineCutoffResidualWork_of_signedRootLedger
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {s : ℝ} (hs : 0 ≤ s)
    {scale ε : ℕ → ℝ} {root : ℕ → ℕ}
    (hscale : ∀ j, 0 < scale j) (hminimum : ∀ n, FutureMinimum scale (root n))
    (hroot : Tendsto root atTop atTop) (hε : ∀ j, 0 ≤ ε j) (hεsum : Summable ε)
    (J : ℕ → Finset ℕ) (hJ : ∀ n j, j ∈ J n → root n ≤ j)
    (window : ℕ → ℕ → Set ℝ) (hWindow : ∀ n j, j ∈ J n → MeasurableSet (window n j))
    (frame : ℕ → ℝ → Space ≃L[ℝ] Space) (W R : ℕ → Velocity)
    (u force tail start terminal : ℕ → ℝ → Packet) (childForce : ℕ → ℕ → ℝ → Packet)
    (A : ℕ → ℝ → C³ →L[ℂ] C³)
    (hcompat : ∀ n t v, A n t (complexAffineVelocity v) = complexAffineVelocity (affineSharp (frame n t) v)) :
    let μ (a b : ℝ) := (volume : Measure ℝ).restrict (Ioc a b)
    let F (n j : ℕ) := (window n j).indicator (childForce n j)
    let ledger (n : ℕ) (t : ℝ) := negativeBesselSnapshot s hs (start n t) +
      (∑ j ∈ J n, negativeBesselSnapshot s hs (F n j t)) +
      negativeBesselSnapshot s hs (terminal n t) + tail n t
    let test (k n : ℕ) (t : ℝ) := affineLocalizedEnergyVelocity
      (realAffineCutoffSchwartz (contDiff_expandingCutoff hχ k) (hasCompactSupport_expandingCutoff hχc k))
      1 one_ne_zero (A n t) (u n t)
    let work (k n : ℕ) (f : ℝ → Packet) (t : ℝ) := (⟪f t, test k n t⟫_ℂ).re
    (∀ a b, a ≤ b → b ≤ 0 → ∀ᶠ n in atTop,
      ∀ᵐ t ∂μ a b, negativeBesselSnapshot s hs (force n t) = ledger n t) →
    (∀ a b, a ≤ b → b ≤ 0 → ∀ᶠ n in atTop,
      ∀ᵐ t ∂μ a b, ∀ᵐ x ∂volume, u n t x = complexAffineVelocity (W n (chart x, t))) →
    (∀ a b, a ≤ b → b ≤ 0 → ∀ k, ∀ᶠ n in atTop,
      ∀ᵐ t ∂μ a b, ∀ᵐ x ∂volume,
        cutoff χ k (chart x) ≠ 0 → rootPacketRealProjection (force n t) x =
          complexAffineVelocity (R n (chart x, t))) →
    (∀ a b, a ≤ b → b ≤ 0 → ∀ k, ∃ (z : ℕ → ℝ → Packet) (C : ℝ), 0 ≤ C ∧
      (∀ᶠ n in atTop,
        (∀ᵐ t ∂μ a b, RepresentsFourierSobolev s (test k n t) (z n t)) ∧
        Integrable (work k n (start n)) (μ a b) ∧
        (∀ j ∈ J n, Integrable (work k n (childForce n j)) ((μ a b).restrict (window n j))) ∧
        Integrable (work k n (terminal n)) (μ a b) ∧
        Integrable (fun t => realSobolevResidualPairing (tail n t) (z n t)) (μ a b) ∧
        (∀ j ∈ J n, |∫ t, work k n (childForce n j) t ∂((μ a b).restrict (window n j))| ≤
          C * ((scale j / scale (root n)) ^ (-(1 / 2) : ℝ) * ε j))) ∧
      Tendsto (fun n => ∫ t, work k n (start n) t ∂μ a b) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ t, work k n (terminal n) t ∂μ a b) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ t, realSobolevResidualPairing (tail n t) (z n t) ∂μ a b) atTop (𝓝 0)) →
    ∀ a b, a ≤ b → b ≤ 0 → ∀ k,
      Tendsto (fun n => ∫ t in a..b, ∫ x, cutoff χ k x ^ 2 *
        dotVelocity (affineSharp (frame n t) (W n (x, t))) (R n (x, t))) atTop (𝓝 0) := by
  intro μ F ledger test work hLedger hW hR hTests a b hab hb k
  obtain ⟨z, C, hC, hData, hStartLim, hTerminalLim, hTailLim⟩ := hTests a b hab hb k
  obtain ⟨N, hN⟩ := eventually_atTop.mp hData
  let idx (n : ℕ) := max N n
  have hIdx : Tendsto idx atTop atTop := tendsto_atTop_atTop.mpr fun j =>
    ⟨j, fun n hn => hn.trans (le_max_right N n)⟩
  have hAt (n : ℕ) := hN (idx n) (le_max_left N n)
  obtain ⟨_, hZeroShift⟩ := integrable_and_tendsto_signedRootEnergyPairing_of_halfScale (μ := μ a b)
    hs hC hscale (fun n => hminimum (idx n)) (hroot.comp hIdx) hε hεsum
    (J ∘ idx) (fun n => hJ (idx n)) (window ∘ idx) (fun n => hWindow (idx n))
    (ledger ∘ idx) (tail ∘ idx) (start ∘ idx) (terminal ∘ idx) (test k ∘ idx) (z ∘ idx) (childForce ∘ idx)
    (fun n => (hAt n).1) (fun n => Eventually.of_forall fun _ => rfl)
    (fun n => (hAt n).2.1) (fun n => (hAt n).2.2.1) (fun n => (hAt n).2.2.2.1)
    (fun n => (hAt n).2.2.2.2.1) (fun n => (hAt n).2.2.2.2.2)
    (hStartLim.comp hIdx) (hTerminalLim.comp hIdx) (hTailLim.comp hIdx)
  have hZero : Tendsto (fun n => ∫ t, realSobolevResidualPairing (ledger n t) (z n t) ∂μ a b) atTop (𝓝 0) := by
    apply hZeroShift.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    simp only [Function.comp_apply, idx, max_eq_right hn]
  apply hZero.congr'
  filter_upwards [hLedger a b hab hb, hW a b hab hb, hR a b hab hb k, hData] with n hn hw hr h
  have hPairing :
      (∫ t, realSobolevResidualPairing (ledger n t) (z n t) ∂μ a b) =
        ∫ t, realSobolevResidualPairing (negativeBesselSnapshot s hs (force n t)) (z n t) ∂μ a b :=
    integral_congr_ae (hn.mono fun t heq => congrArg (fun d => realSobolevResidualPairing d (z n t)) heq.symm)
  exact hPairing.trans (integral_affineCutoffResidualPairing_eq_realProjectedWork
    (contDiff_expandingCutoff hχ k) (hasCompactSupport_expandingCutoff hχc k)
    hab (frame n) (W n) (R n) (u n) (force n) (z n)
    (fun t => negativeBesselSnapshot s hs (force n t)) (A n) (hcompat n)
    (hw.mono fun _ h => h.mono fun _ h _ => h) hr h.1
    (Eventually.of_forall fun t => represents_negativeBesselSnapshot s hs (force n t)))

end NavierStokes
