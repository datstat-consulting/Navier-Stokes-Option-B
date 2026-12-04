import RootAnnularForceEnergyWork
import BranchLedger

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2

noncomputable local instance : NormedSpace ℝ C³ := NormedSpace.complexToReal

set_option maxHeartbeats 1650000 in
/-- The work of the actual transported child force on the intersection of
    a test strip and its owned window has the half-scale factor from the
    length of that window. One constant works for every child in the band. -/
theorem exists_rootOwnedBandedChildEnergyWork_le
    {K : Set V} (hK : IsCompact K) {s : ℝ} (hs : 0 ≤ s)
    {T L M : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L) (hM : 0 ≤ M) :
    ∃ C ≥ (0 : ℝ), ∀ {q E : ℝ} (hq : 1 ≤ q)
      (origin left right : ℝ) (_ : left ≤ right) (_ : q ^ 2 * (right - left) ≤ T)
      {strip : Set ℝ} (_ : MeasurableSet strip)
      (A : ℝ → V ≃L[ℝ] V) (hdet : ∀ t, LinearMap.det (A t).toLinearEquiv.toLinearMap = 1)
      (_ : Continuous (fun t => (A t).toContinuousLinearMap))
      (offset : ℝ → V) (_ : Continuous offset) (D : ℝ → C³ →L[ℂ] C³) (_ : Continuous D)
      (source child actual test : ℝ → Packet),
      let I := Icc left right
      let σ (t : ℝ) := q ^ 2 * (t - origin)
      let own := (volume : Measure ℝ).restrict I
      let childTime := (volume : Measure ℝ).restrict (Icc (σ left) (σ right))
      let μ := (volume : Measure ℝ).restrict strip
      let pull (f : ℝ → Packet) (t : ℝ) := rootParabolicForcePacket q (zero_lt_one.trans_le hq)
        (A t) (hdet t) (offset t) (D t) (f (σ t))
      (∀ᵐ t ∂own, ‖D t‖ ≤ L) →
      (∀ᵐ t ∂childTime, ∀ᵐ ξ ∂vol, ξ ∉ K → source t ξ = 0) →
      MemLp source (4 / 3) childTime → (eLpNorm source (4 / 3) childTime).toReal ≤ E →
      (∀ᵐ t ∂childTime, negativeBesselSnapshot s hs (child t) = source t) →
      (∀ᵐ t ∂(μ.restrict I), negativeBesselSnapshot s hs (actual t) =
        negativeBesselSnapshot s hs (pull child t)) →
      AEStronglyMeasurable test μ → (∀ᵐ t ∂μ, ‖test t‖ ≤ M) →
      let work (t : ℝ) := (⟪actual t, test t⟫_ℂ).re
      Integrable work (μ.restrict I) ∧
        |∫ t, work t ∂(μ.restrict I)| ≤ C * (q ^ (-(1 / 2) : ℝ) * E) := by
  obtain ⟨B, hB⟩ := exists_rootBandedForce_energyWork_le hK hs
  let C := L * ‖B‖ * M * T ^ (1 / 4 : ℝ)
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro q E hq origin left right hOrd hLen strip hStrip A hdet hAc offset hoffset D hDc
    source child actual test I σ own childTime μ pull hD hSupport hSource hCap hChild hActual
    hTest hTestCap work
  have hMeasure : μ.restrict I = own.restrict strip := by
    dsimp only [μ, own]
    rw [Measure.restrict_restrict measurableSet_Icc, Measure.restrict_restrict hStrip, inter_comm]
  have hTestOn : AEStronglyMeasurable test (own.restrict strip) := by
    rw [← hMeasure]
    exact hTest.mono_measure Measure.restrict_le_self
  have hCapOn : ∀ᵐ t ∂(own.restrict strip), ‖test t‖ ≤ M := by
    rw [← hMeasure]
    exact ae_restrict_of_ae hTestCap
  let test₀ := strip.indicator test
  have hTest₀ : AEStronglyMeasurable test₀ own := (aestronglyMeasurable_indicator_iff hStrip).2 hTestOn
  have hCap₀ : ∀ᵐ t ∂own, ‖test₀ t‖ ≤ M := by
    filter_upwards [(ae_restrict_iff' hStrip).mp hCapOn] with t ht
    by_cases hm : t ∈ strip
    · simpa only [test₀, indicator_of_mem hm] using ht hm
    · simpa only [test₀, indicator_of_notMem hm, norm_zero] using hM
  obtain ⟨hRep, _, _, hInt, hBound⟩ := hB hq hT hL hM origin left right hOrd hLen
    A hdet hAc offset hoffset D hDc source test₀ hD hSupport hSource hCap hTest₀ hCap₀
  let pulled := pull (B ∘ source)
  let paired (t : ℝ) := (⟪pulled t, test t⟫_ℂ).re
  have hIndicator : (fun t => (⟪pulled t, test₀ t⟫_ℂ).re) = strip.indicator paired := by
    funext t
    by_cases ht : t ∈ strip
    · rw [show test₀ t = test t from indicator_of_mem ht _]
      exact (indicator_of_mem ht paired).symm
    · rw [show test₀ t = 0 from indicator_of_notMem ht _, indicator_of_notMem ht, inner_zero_right,
        Complex.zero_re]
  have hIntPaired : Integrable paired (μ.restrict I) := by
    rw [hMeasure]
    apply (integrable_indicator_iff hStrip).mp
    rw [← hIndicator]
    exact hInt
  have hBoundPaired : |∫ t, paired t ∂(μ.restrict I)| ≤ C * (q ^ (-(1 / 2) : ℝ) * E) := by
    rw [hMeasure, ← integral_indicator hStrip, ← hIndicator]
    exact hBound.trans_eq (by dsimp only [C]; ring)
  have hSourceEq : (B ∘ source) =ᵐ[childTime] child := by
    filter_upwards [hRep, hChild] with t ht hct
    exact negativeBesselSnapshot_injective s hs (ht.2.trans hct.symm)
  have hClockEq : (fun t => B (source (σ t))) =ᵐ[own] fun t => child (σ t) :=
    (quasiMeasurePreserving_parabolicTime_on_Icc (zero_lt_one.trans_le hq) origin left right).tendsto_ae.eventually
      hSourceEq
  have hPulledEq : pulled =ᵐ[own] pull child :=
    hClockEq.mono fun t ht => congrArg
      (rootParabolicForcePacket q (zero_lt_one.trans_le hq) (A t) (hdet t) (offset t) (D t)) ht
  have hPullOn : pulled =ᵐ[μ.restrict I] pull child := by
    rw [hMeasure]
    exact ae_restrict_of_ae hPulledEq
  have hPairEq : work =ᵐ[μ.restrict I] paired := by
    filter_upwards [hActual, hPullOn] with t ht htPull
    have htEq := (negativeBesselSnapshot_injective s hs ht).trans htPull.symm
    exact congrArg (fun f : Packet => (⟪f, test t⟫_ℂ).re) htEq
  exact ⟨hIntPaired.congr hPairEq.symm, by rw [integral_congr_ae hPairEq]; exact hBoundPaired⟩

set_option maxHeartbeats 1650000 in
/-- The active finite-prefix rows have one half-scale work constant on a
    fixed strip and cutoff. The child-normalized tolerance is measured on
    the complete owned window of each actual row. -/
theorem exists_rootOwnedChildEnergyWork_halfScale
    {K : Set V} (hK : IsCompact K) {s : ℝ} (hs : 0 ≤ s)
    {T L M U ρ : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L) (hM : 0 ≤ M) (hU : 0 ≤ U) (hρ : ρ ≠ 0)
    (χ : 𝓢(V, ℂ)) {a b : ℝ}
    {scale ε : ℕ → ℝ} {root : ℕ → ℕ}
    (hscale : ∀ j, 0 < scale j) (hminimum : ∀ n, FutureMinimum scale (root n))
    (J : ℕ → Finset ℕ) (hJ : ∀ n j, j ∈ J n → root n ≤ j)
    (left right origin : ℕ → ℕ → ℝ)
    (window : ℕ → ℕ → Set ℝ) (hWindow : ∀ n j, j ∈ J n → MeasurableSet (window n j))
    (hInside : ∀ n j, j ∈ J n → window n j ⊆ Icc (left n j) (right n j))
    (A : ℕ → ℕ → ℝ → V ≃L[ℝ] V) (hdet : ∀ n j t, LinearMap.det (A n j t).toLinearEquiv.toLinearMap = 1)
    (hAc : ∀ n j, Continuous (fun t => (A n j t).toContinuousLinearMap))
    (offset : ℕ → ℕ → ℝ → V) (hoffset : ∀ n j, Continuous (offset n j))
    (D : ℕ → ℕ → ℝ → C³ →L[ℂ] C³) (hDc : ∀ n j, Continuous (D n j))
    (metric : ℕ → ℝ → C³ →L[ℂ] C³) (velocity : ℕ → ℝ → Packet)
    (child actual : ℕ → ℕ → ℝ → Packet) :
    let μ := (volume : Measure ℝ).restrict (Ioc a b)
    let q (n j : ℕ) := scale j / scale (root n)
    let σ (n j : ℕ) (t : ℝ) := q n j ^ 2 * (t - origin n j)
    let I (n j : ℕ) := Icc (left n j) (right n j)
    let ν (n j : ℕ) := (volume : Measure ℝ).restrict (Icc (σ n j (left n j)) (σ n j (right n j)))
    let source (n j : ℕ) (t : ℝ) := negativeBesselSnapshot s hs (child n j t)
    let pull (n j : ℕ) (t : ℝ) := rootParabolicForcePacket (q n j) (div_pos (hscale j) (hscale (root n)))
      (A n j t) (hdet n j t) (offset n j t) (D n j t) (child n j (σ n j t))
    let test (n : ℕ) (t : ℝ) := affineLocalizedEnergyVelocity χ ρ hρ (metric n t) (velocity n t)
    (∀ n, AEStronglyMeasurable (metric n) μ) → (∀ n, AEStronglyMeasurable (velocity n) μ) →
    (∀ n, ∀ᵐ t ∂μ, ‖metric n t‖ ≤ M) → (∀ n, ∀ᵐ t ∂μ, ‖velocity n t‖ ≤ U) →
    (∀ n j, j ∈ J n → left n j ≤ right n j ∧ q n j ^ 2 * (right n j - left n j) ≤ T) →
    (∀ n j, j ∈ J n → ∀ᵐ t ∂((volume : Measure ℝ).restrict (I n j)), ‖D n j t‖ ≤ L) →
    (∀ n j, j ∈ J n → ∀ᵐ t ∂ν n j, child n j t ∈ packetFourierBand K) →
    (∀ n j, j ∈ J n → MemLp (source n j) (4 / 3) (ν n j)) →
    (∀ n j, j ∈ J n → (eLpNorm (source n j) (4 / 3) (ν n j)).toReal ≤ ε j) →
    (∀ n j, j ∈ J n → ∀ᵐ t ∂(μ.restrict (window n j)),
      negativeBesselSnapshot s hs (actual n j t) = negativeBesselSnapshot s hs (pull n j t)) →
    let work (n j : ℕ) (t : ℝ) := (⟪actual n j t, test n t⟫_ℂ).re
    ∃ C ≥ (0 : ℝ),
      (∀ n j, j ∈ J n → Integrable (work n j) (μ.restrict (window n j))) ∧
      (∀ n j, j ∈ J n → |∫ t, work n j t ∂(μ.restrict (window n j))| ≤
        C * (q n j ^ (-(1 / 2) : ℝ) * ε j)) := by
  intro μ q σ I ν source pull test hMetric hVelocity hMetricCap hVelocityCap hLength hD hBand
    hSource hSourceCap hActual work
  let Mtest := (SchwartzMap.seminorm ℂ 0 0 χ) ^ 2 * M * U
  have hMtest : 0 ≤ Mtest := by dsimp only [Mtest]; positivity
  have hTest (n : ℕ) : AEStronglyMeasurable (test n) μ :=
    aestronglyMeasurable_affineLocalizedEnergyVelocity χ ρ hρ (hMetric n) (hVelocity n)
  have hTestCap (n : ℕ) : ∀ᵐ t ∂μ, ‖test n t‖ ≤ Mtest := by
    filter_upwards [hMetricCap n, hVelocityCap n] with t hm hu
    exact (norm_affineLocalizedEnergyVelocity_le χ ρ hρ (metric n t) (velocity n t)).trans
      (by dsimp only [Mtest]; gcongr)
  have hSupport (n j : ℕ) (hj : j ∈ J n) :
      ∀ᵐ t ∂ν n j, ∀ᵐ ξ ∂vol, ξ ∉ K → source n j t ξ = 0 := by
    filter_upwards [hBand n j hj] with t ht
    have hOff : ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 (child n j t) : Packet) ξ = 0 := ht
    filter_upwards [hOff, represents_negativeBesselSnapshot s hs (child n j t)] with ξ hξ hWeight hOut
    change source n j t ξ = annularSobolevWeight (-s) ξ • (𝓕 (child n j t) : Packet) ξ at hWeight
    rw [hWeight, hξ hOut]
    exact smul_zero _
  obtain ⟨C, hC, hBound⟩ := exists_rootOwnedBandedChildEnergyWork_le hK hs hT hL hMtest
  have hWork (n j : ℕ) (hj : j ∈ J n) :
      Integrable (work n j) (μ.restrict (window n j)) ∧
        |∫ t, work n j t ∂(μ.restrict (window n j))| ≤ C * (q n j ^ (-(1 / 2) : ℝ) * ε j) := by
    let S := Ioc a b ∩ window n j
    let μS := (volume : Measure ℝ).restrict S
    have hS : MeasurableSet S := measurableSet_Ioc.inter (hWindow n j hj)
    have hμS : μS = μ.restrict (window n j) := by
      simp only [μS, S, μ, Measure.restrict_restrict (hWindow n j hj), inter_comm]
    have hSI : S ⊆ I n j := inter_subset_right.trans (hInside n j hj)
    have hμI : μS.restrict (I n j) = μ.restrict (window n j) := by
      have hI : MeasurableSet (I n j) := measurableSet_Icc
      calc
        _ = μS := by
          dsimp only [μS]
          rw [Measure.restrict_restrict hI, inter_eq_right.mpr hSI]
        _ = _ := hμS
    have hTs : AEStronglyMeasurable (test n) μS := by
      rw [hμS]
      exact (hTest n).mono_measure Measure.restrict_le_self
    have hTcap : ∀ᵐ t ∂μS, ‖test n t‖ ≤ Mtest := by
      rw [hμS]
      exact ae_restrict_of_ae (hTestCap n)
    have hEq : ∀ᵐ t ∂(μS.restrict (I n j)),
        negativeBesselSnapshot s hs (actual n j t) = negativeBesselSnapshot s hs (pull n j t) := by
      rw [hμI]
      exact hActual n j hj
    have hq : 1 ≤ q n j :=
      (le_div_iff₀ (hscale (root n))).mpr (by simpa only [one_mul] using hminimum n j (hJ n j hj))
    have hR : Integrable (work n j) (μS.restrict (I n j)) ∧
        |∫ t, work n j t ∂(μS.restrict (I n j))| ≤ C * (q n j ^ (-(1 / 2) : ℝ) * ε j) :=
      hBound hq (origin n j) (left n j) (right n j) (hLength n j hj).1 (hLength n j hj).2
        hS (A n j) (hdet n j) (hAc n j) (offset n j) (hoffset n j) (D n j) (hDc n j)
        (source n j) (child n j) (actual n j) (test n) (hD n j hj) (hSupport n j hj)
        (hSource n j hj) (hSourceCap n j hj) (Eventually.of_forall fun _ => rfl) hEq hTs hTcap
    simpa only [hμI] using hR
  exact ⟨C, hC, fun n j hj => (hWork n j hj).1, fun n j hj => (hWork n j hj).2⟩

end NavierStokes
