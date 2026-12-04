import RootOwnedChildEnergyWork
import RootLedgerEnergyEndpointScale
import RootSignedCutoffEnergyLimit

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

noncomputable local instance : NormedSpace ℝ C³ := NormedSpace.complexToReal

/-- The normalized force and chart data of one owned residual row. -/
structure RootOwnedForceEnergyRow (K : Set V) {s : ℝ} (hs : 0 ≤ s) (T L q E : ℝ) where
  origin : ℝ
  left : ℝ
  right : ℝ
  ordered : left ≤ right
  length_le : q ^ 2 * (right - left) ≤ T
  frame : ℝ → V ≃L[ℝ] V
  det_frame : ∀ t, LinearMap.det (frame t).toLinearEquiv.toLinearMap = 1
  continuous_frame : Continuous (fun t => (frame t).toContinuousLinearMap)
  offset : ℝ → V
  continuous_offset : Continuous offset
  coefficient : ℝ → C³ →L[ℂ] C³
  continuous_coefficient : Continuous coefficient
  coefficient_le : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc left right)), ‖coefficient t‖ ≤ L
  child : ℝ → Packet
  child_band : ∀ᵐ t ∂((volume : Measure ℝ).restrict
      (Icc (q ^ 2 * (left - origin)) (q ^ 2 * (right - origin)))), child t ∈ packetFourierBand K
  coordinate_memLp : MemLp (fun t => negativeBesselSnapshot s hs (child t)) (4 / 3)
    ((volume : Measure ℝ).restrict (Icc (q ^ 2 * (left - origin)) (q ^ 2 * (right - origin))))
  coordinate_le : (eLpNorm (fun t => negativeBesselSnapshot s hs (child t)) (4 / 3)
    ((volume : Measure ℝ).restrict (Icc (q ^ 2 * (left - origin)) (q ^ 2 * (right - origin))))).toReal ≤ E

/-- Reconstruct the physical force on the root clock of the same owned row. -/
noncomputable def RootOwnedForceEnergyRow.pullback {K : Set V} {s T L q E : ℝ} {hs : 0 ≤ s}
    (row : RootOwnedForceEnergyRow K hs T L q E) (hq : 0 < q) (t : ℝ) : Packet :=
  rootParabolicForcePacket q hq (row.frame t) (row.det_frame t) (row.offset t) (row.coefficient t)
    (row.child (q ^ 2 * (t - row.origin)))

set_option maxHeartbeats 1800000 in
private theorem exists_rootOwnedForceEnergyRow_work_le
    {K : Set V} (hK : IsCompact K) {s T L M : ℝ} (hs : 0 ≤ s) (hT : 0 ≤ T) (hL : 0 ≤ L) (hM : 0 ≤ M) :
    ∃ C ≥ (0 : ℝ), ∀ {q E : ℝ} (hq : 1 ≤ q) (row : RootOwnedForceEnergyRow K hs T L q E)
      {a b : ℝ} {window : Set ℝ} (_ : MeasurableSet window) (_ : window ⊆ Icc row.left row.right)
      (actual test : ℝ → Packet),
      let μ := (volume : Measure ℝ).restrict (Ioc a b)
      (∀ᵐ t ∂(μ.restrict window), negativeBesselSnapshot s hs (actual t) =
        negativeBesselSnapshot s hs (row.pullback (zero_lt_one.trans_le hq) t)) →
      AEStronglyMeasurable test μ → (∀ᵐ t ∂μ, ‖test t‖ ≤ M) →
      let work (t : ℝ) := (⟪actual t, test t⟫_ℂ).re
      Integrable work (μ.restrict window) ∧
      |∫ t, work t ∂(μ.restrict window)| ≤ C * (q ^ (-(1 / 2) : ℝ) * E) := by
  obtain ⟨C, hC, hBound⟩ := exists_rootOwnedBandedChildEnergyWork_le hK hs hT hL hM
  refine ⟨C, hC, ?_⟩
  intro q E hq row a b window hWindow hInside actual test μ hActual hTest hCap work
  let I := Icc row.left row.right
  let S := Ioc a b ∩ window
  let μS := (volume : Measure ℝ).restrict S
  let σ (t : ℝ) := q ^ 2 * (t - row.origin)
  let ν := (volume : Measure ℝ).restrict (Icc (σ row.left) (σ row.right))
  let source (t : ℝ) := negativeBesselSnapshot s hs (row.child t)
  have hS : MeasurableSet S := measurableSet_Ioc.inter hWindow
  have hμS : μS = μ.restrict window := by
    simp only [μS, S, μ, Measure.restrict_restrict hWindow, inter_comm]
  have hμI : μS.restrict I = μ.restrict window := by
    have hSI : S ⊆ I := inter_subset_right.trans hInside
    calc
      _ = μS := by
        dsimp only [μS]
        rw [Measure.restrict_restrict (show MeasurableSet I from measurableSet_Icc), inter_eq_right.mpr hSI]
      _ = _ := hμS
  have hTestS : AEStronglyMeasurable test μS := by
    rw [hμS]
    exact hTest.mono_measure Measure.restrict_le_self
  have hCapS : ∀ᵐ t ∂μS, ‖test t‖ ≤ M := by
    rw [hμS]
    exact ae_restrict_of_ae hCap
  have hCoordinate : ∀ᵐ t ∂ν, ∀ᵐ ξ ∂vol, ξ ∉ K → source t ξ = 0 := by
    filter_upwards [row.child_band] with t ht
    have hOff : ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 (row.child t) : Packet) ξ = 0 := ht
    filter_upwards [hOff, represents_negativeBesselSnapshot s hs (row.child t)] with ξ hξ hWeight hout
    change source t ξ = annularSobolevWeight (-s) ξ • (𝓕 (row.child t) : Packet) ξ at hWeight
    rw [hWeight, hξ hout]
    exact smul_zero _
  have hMatch : ∀ᵐ t ∂(μS.restrict I), negativeBesselSnapshot s hs (actual t) =
      negativeBesselSnapshot s hs (row.pullback (zero_lt_one.trans_le hq) t) := by
    rw [hμI]
    exact hActual
  have hPair : Integrable work (μS.restrict I) ∧
      |∫ t, work t ∂(μS.restrict I)| ≤ C * (q ^ (-(1 / 2) : ℝ) * E) :=
    hBound hq row.origin row.left row.right row.ordered row.length_le hS
      row.frame row.det_frame row.continuous_frame row.offset row.continuous_offset
      row.coefficient row.continuous_coefficient source row.child actual test row.coefficient_le
      hCoordinate row.coordinate_memLp row.coordinate_le (Eventually.of_forall fun _ => rfl)
      hMatch hTestS hCapS
  simpa only [hμI] using hPair

private theorem integral_ownedForce_work_eq_restricted
    (μ : Measure ℝ) {window : Set ℝ} (hWindow : MeasurableSet window) (force test : ℝ → Packet)
    (hWork : Integrable (fun t => (⟪force t, test t⟫_ℂ).re) (μ.restrict window)) :
    Integrable (fun t => (⟪window.indicator force t, test t⟫_ℂ).re) μ ∧
    (∫ t, (⟪window.indicator force t, test t⟫_ℂ).re ∂μ) =
      ∫ t, (⟪force t, test t⟫_ℂ).re ∂(μ.restrict window) := by
  let f (t : ℝ) := (⟪force t, test t⟫_ℂ).re
  have hEq : (fun t => (⟪window.indicator force t, test t⟫_ℂ).re) = window.indicator f := by
    funext t
    by_cases ht : t ∈ window
    · rw [indicator_of_mem ht, indicator_of_mem ht]
    · rw [indicator_of_notMem ht, indicator_of_notMem ht, inner_zero_left, Complex.zero_re]
  rw [hEq, integral_indicator hWindow]
  exact ⟨(integrable_indicator_iff hWindow).mpr hWork, rfl⟩

set_option maxHeartbeats 3300000 in
/-- The signed cutoff-work limit follows from the owned child and terminal
    force transports. The registry-tail pairing uses the positive coordinate
    of the same cutoff test. -/
theorem tendsto_affineCutoffResidualWork_of_ownedRootLedger
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {K : Set V} (hK : IsCompact K) {s T L E : ℝ} (hs : 0 ≤ s)
    (hT : 0 ≤ T) (hL : 0 ≤ L) (hE : 0 ≤ E)
    {scale ε : ℕ → ℝ} {root : ℕ → ℕ}
    (hscale : ∀ j, 0 < scale j) (hminimum : ∀ n, FutureMinimum scale (root n))
    (hroot : Tendsto root atTop atTop) (hε : ∀ j, 0 ≤ ε j) (hεsum : Summable ε)
    (J : ℕ → Finset ℕ) (hJ : ∀ n j, j ∈ J n → root n ≤ j)
    (window : ℕ → ℕ → Set ℝ) (hWindow : ∀ n j, j ∈ J n → MeasurableSet (window n j))
    (child : ∀ n j, j ∈ J n → RootOwnedForceEnergyRow K hs T L (scale j / scale (root n)) (ε j))
    (hInside : ∀ n j (hj : j ∈ J n), window n j ⊆ Icc (child n j hj).left (child n j hj).right)
    (last : ℕ → ℕ) (hLast : ∀ n, root n ≤ last n)
    (hLastScale : Tendsto (fun n => scale (last n) / scale (root n)) atTop atTop)
    (lastRow : ∀ n, RootOwnedForceEnergyRow K hs T L (scale (last n) / scale (root n)) E)
    (lastWindow : ℕ → Set ℝ) (hLastWindow : ∀ n, MeasurableSet (lastWindow n))
    (hLastInside : ∀ n, lastWindow n ⊆ Icc (lastRow n).left (lastRow n).right)
    (frame : ℕ → ℝ → Space ≃L[ℝ] Space) (W R : ℕ → Velocity)
    (u force tail start lastForce : ℕ → ℝ → Packet) (childForce : ℕ → ℕ → ℝ → Packet)
    (A : ℕ → ℝ → C³ →L[ℂ] C³)
    (hcompat : ∀ n t v, A n t (complexAffineVelocity v) = complexAffineVelocity (affineSharp (frame n t) v)) :
    let μ (a b : ℝ) := (volume : Measure ℝ).restrict (Ioc a b)
    let F (n j : ℕ) := (window n j).indicator (childForce n j)
    let terminal (n : ℕ) := (lastWindow n).indicator (lastForce n)
    let ledger (n : ℕ) (t : ℝ) := negativeBesselSnapshot s hs (start n t) +
      (∑ j ∈ J n, negativeBesselSnapshot s hs (F n j t)) +
      negativeBesselSnapshot s hs (terminal n t) + tail n t
    let test (k n : ℕ) (t : ℝ) := affineLocalizedEnergyVelocity
      (realAffineCutoffSchwartz (contDiff_expandingCutoff hχ k) (hasCompactSupport_expandingCutoff hχc k))
      1 one_ne_zero (A n t) (u n t)
    (∀ a b, a ≤ b → b ≤ 0 → ∀ᶠ n in atTop,
      ∀ᵐ t ∂μ a b, negativeBesselSnapshot s hs (force n t) = ledger n t) →
    (∀ a b, a ≤ b → b ≤ 0 → ∀ᶠ n in atTop,
      ∀ᵐ t ∂μ a b, ∀ᵐ x ∂vol, u n t x = complexAffineVelocity (W n (chart x, t))) →
    (∀ a b, a ≤ b → b ≤ 0 → ∀ k : ℕ, ∀ᶠ n in atTop,
      ∀ᵐ t ∂μ a b, ∀ᵐ x ∂vol,
        scaledCutoff (↑(k + 1) : ℝ) χ (chart x) ≠ 0 → rootPacketRealProjection (force n t) x =
          complexAffineVelocity (R n (chart x, t))) →
    (∀ a b, a ≤ b → b ≤ 0 → ∃ M U : ℝ, 0 ≤ M ∧ 0 ≤ U ∧ ∀ᶠ n in atTop,
      AEStronglyMeasurable (A n) (μ a b) ∧ AEStronglyMeasurable (u n) (μ a b) ∧
      (∀ᵐ t ∂μ a b, ‖A n t‖ ≤ M) ∧ (∀ᵐ t ∂μ a b, ‖u n t‖ ≤ U)) →
    (∀ a b, a ≤ b → b ≤ 0 → ∀ᶠ n in atTop,
      ∀ j (hj : j ∈ J n), ∀ᵐ t ∂((μ a b).restrict (window n j)),
        negativeBesselSnapshot s hs (childForce n j t) = negativeBesselSnapshot s hs
          ((child n j hj).pullback (div_pos (hscale j) (hscale (root n))) t)) →
    (∀ a b, a ≤ b → b ≤ 0 → ∀ᶠ n in atTop,
      ∀ᵐ t ∂((μ a b).restrict (lastWindow n)), negativeBesselSnapshot s hs (lastForce n t) =
        negativeBesselSnapshot s hs ((lastRow n).pullback (div_pos (hscale (last n)) (hscale (root n))) t)) →
    (∀ a b, a ≤ b → b ≤ 0 → ∀ᶠ n in atTop, ∀ᵐ t ∂μ a b, negativeBesselSnapshot s hs (start n t) = 0) →
    (∀ a b, a ≤ b → b ≤ 0 → ∀ k, ∃ z : ℕ → ℝ → Packet,
      (∀ᶠ n in atTop, (∀ᵐ t ∂μ a b, RepresentsFourierSobolev s (test k n t) (z n t)) ∧
        Integrable (fun t => realSobolevResidualPairing (tail n t) (z n t)) (μ a b)) ∧
      Tendsto (fun n => ∫ t, realSobolevResidualPairing (tail n t) (z n t) ∂μ a b) atTop (𝓝 0)) →
    ∀ a b, a ≤ b → b ≤ 0 → ∀ k : ℕ,
      Tendsto (fun n => ∫ t in a..b, ∫ x, scaledCutoff (↑(k + 1) : ℝ) χ x ^ 2 *
        dotVelocity (affineSharp (frame n t) (W n (x, t))) (R n (x, t))) atTop (𝓝 0) := by
  intro μ F terminal ledger test hLedger hW hR hMetric hChild hLastForce hStart hTail
  refine tendsto_affineCutoffResidualWork_of_signedRootLedger hχ hχc hs hscale hminimum hroot hε hεsum
    J hJ window hWindow frame W R u force tail start terminal childForce A hcompat hLedger hW hR ?_
  intro a b hab hb k
  obtain ⟨z, hZ, hTailLim⟩ := hTail a b hab hb k
  obtain ⟨M, U, hM, hU, hMU⟩ := hMetric a b hab hb
  let cutoff := realAffineCutoffSchwartz (contDiff_expandingCutoff hχ k) (hasCompactSupport_expandingCutoff hχc k)
  let Mtest := (SchwartzMap.seminorm ℂ 0 0 cutoff) ^ 2 * M * U
  have hMtest : 0 ≤ Mtest := by dsimp only [Mtest]; positivity
  have hTest : ∀ᶠ n in atTop, AEStronglyMeasurable (test k n) (μ a b) ∧
      ∀ᵐ t ∂μ a b, ‖test k n t‖ ≤ Mtest := by
    filter_upwards [hMU] with n hn
    refine ⟨aestronglyMeasurable_affineLocalizedEnergyVelocity cutoff 1 one_ne_zero hn.1 hn.2.1, ?_⟩
    filter_upwards [hn.2.2.1, hn.2.2.2] with t hm hu
    exact (norm_affineLocalizedEnergyVelocity_le cutoff 1 one_ne_zero (A n t) (u n t)).trans
      (by dsimp only [Mtest]; gcongr)
  have hq (n j : ℕ) (hj : root n ≤ j) : 1 ≤ scale j / scale (root n) :=
    (le_div_iff₀ (hscale (root n))).mpr (by simpa only [one_mul] using hminimum n j hj)
  let work (n : ℕ) (f : ℝ → Packet) (t : ℝ) := (⟪f t, test k n t⟫_ℂ).re
  obtain ⟨C, hC, hWork⟩ := exists_rootOwnedForceEnergyRow_work_le hK hs hT hL hMtest
  have hChildren : ∀ᶠ n in atTop, ∀ j ∈ J n,
      Integrable (work n (childForce n j)) ((μ a b).restrict (window n j)) ∧
      |∫ t, work n (childForce n j) t ∂((μ a b).restrict (window n j))| ≤
        C * ((scale j / scale (root n)) ^ (-(1 / 2) : ℝ) * ε j) := by
    filter_upwards [hChild a b hab hb, hTest] with n hn ht j hj
    exact hWork (hq n j (hJ n j hj)) (child n j hj) (hWindow n j hj) (hInside n j hj)
      (childForce n j) (test k n) (hn j hj) ht.1 ht.2
  have hTerminal : ∀ᶠ n in atTop, Integrable (work n (terminal n)) (μ a b) ∧
      |∫ t, work n (terminal n) t ∂μ a b| ≤ C * ((scale (last n) / scale (root n)) ^ (-(1 / 2) : ℝ) * E) := by
    filter_upwards [hLastForce a b hab hb, hTest] with n hn ht
    obtain ⟨hi, hbnd⟩ := hWork (hq n (last n) (hLast n)) (lastRow n) (hLastWindow n) (hLastInside n)
      (lastForce n) (test k n) hn ht.1 ht.2
    obtain ⟨hi', heq⟩ := integral_ownedForce_work_eq_restricted (μ a b) (hLastWindow n) (lastForce n) (test k n) hi
    exact ⟨hi', by rw [show (∫ t, work n (terminal n) t ∂μ a b) = _ from heq]; exact hbnd⟩
  have hTermLim : Tendsto (fun n => ∫ t, work n (terminal n) t ∂μ a b) atTop (𝓝 0) := by
    have hScale := tendsto_rootTerminalEnergyWork_weightedSource (E := fun _ => E) (M := E)
      (fun n => hq n (last n) (hLast n)) hLastScale (fun _ => hE) (fun _ => le_rfl)
    have hBound : Tendsto (fun n => C * ((scale (last n) / scale (root n)) ^ (-(1 / 2) : ℝ) * E))
        atTop (𝓝 0) := by
      simpa only [mul_comm E, mul_zero] using hScale.const_mul C
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [sub_zero, Real.norm_eq_abs] using
      squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) (hTerminal.mono fun _ h => h.2) hBound
  have hZero : negativeBesselSnapshot s hs (0 : Packet) = 0 := by
    change lowerFourierSobolev 0 s hs ((Lp.fourierTransformₗᵢ V C³) 0) = 0
    rw [map_zero, map_zero]
  have hInitial : ∀ᶠ n in atTop, Integrable (work n (start n)) (μ a b) ∧
      (∫ t, work n (start n) t ∂μ a b) = 0 := by
    filter_upwards [hStart a b hab hb] with n hn
    have hPair : work n (start n) =ᵐ[μ a b] fun _ => 0 := by
      filter_upwards [hn] with t ht
      have ht₀ : start n t = 0 := negativeBesselSnapshot_injective s hs (ht.trans hZero.symm)
      change (⟪start n t, test k n t⟫_ℂ).re = 0
      rw [ht₀, inner_zero_left, Complex.zero_re]
    exact ⟨(integrable_zero ℝ ℝ (μ a b)).congr hPair.symm, by rw [integral_congr_ae hPair, integral_zero]⟩
  have hStartLim : Tendsto (fun n => ∫ t, work n (start n) t ∂μ a b) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (hInitial.mono fun _ h => h.2.symm)
  refine ⟨z, C, hC, ?_, hStartLim, hTermLim, hTailLim⟩
  filter_upwards [hZ, hInitial, hChildren, hTerminal] with n hz hi hc ht
  exact ⟨hz.1, hi.1, fun j hj => (hc j hj).1, ht.1, hz.2, fun j hj => (hc j hj).2⟩

end NavierStokes
