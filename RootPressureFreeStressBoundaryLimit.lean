import RootPressureFreeStressActiveWindow
import RootSymbolProjectedStressBoundaryLimit

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
local notation "StressTwo" => Lp ComplexPressureStress 2 vol

local instance : Fact (1 ≤ (4 / 3 : ℝ≥0∞)) := ⟨by
  apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.div_ne_top (by simp) (by norm_num))).mp
  norm_num [ENNReal.toReal_div]⟩

set_option maxHeartbeats 1200000 in
/-- The smooth-symbol projection of the self-convection of a velocity
    supported on a normalized child window vanishes on the root clock.
    The fixed velocity band and the active window measures determine
    the two child caps. -/
theorem exists_tendsto_rootPressureFreeStress_of_activeWindows
    {s M L Gcap invCap E τ : ℝ}
    (hs : 1 ≤ s) (hL : 0 ≤ L) (hGcap : 0 ≤ Gcap)
    (hInvCap : 0 ≤ invCap) (hE : 0 ≤ E)
    {Kvel : Set V} (hKvel : IsCompact Kvel)
    (q origin : ℕ → ℝ) (hq : ∀ n, 1 ≤ q n) (hlim : Tendsto q atTop atTop)
    (a b : ℝ) (active : ℕ → Set ℝ) (hActive : ∀ n, MeasurableSet (active n))
    (w : ℕ → ℝ → Packet) (hBand : ∀ n, ∀ t ∈ active n, w n t ∈ packetFourierBand Kvel)
    (gInv : ℕ → ℝ → C³ →L[ℂ] C³) (G : ℕ → ℝ → C³ ≃L[ℂ] C³)
    (hG : ∀ n, Continuous (fun t => (G n t).toContinuousLinearMap))
    (hGi : ∀ n, Continuous (fun t => (G n t).symm.toContinuousLinearMap))
    (K : ℕ → Set V) (hK : ∀ n, IsCompact (K n))
    (p : ℕ → ℝ → V → ℝ) (hp : ∀ n, Measurable (Function.uncurry (p n)))
    (hb : ∀ n t ξ, |p n t ξ| ≤ 1) (hSupport : ∀ n t ξ, ξ ∉ K n → p n t ξ = 0)
    (A : ℕ → ℝ → V ≃L[ℝ] V) (hdet : ∀ n t, LinearMap.det (A n t).toLinearEquiv.toLinearMap = 1)
    (hAcont : ∀ n, Continuous (fun t => (A n t).toContinuousLinearMap))
    (offset : ℕ → ℝ → V) (hoffset : ∀ n, Continuous (offset n))
    (D : ℕ → ℝ → C³ →L[ℂ] C³) (hDcont : ∀ n, Continuous (D n)) :
    let σ (n : ℕ) (t : ℝ) := (q n) ^ 2 * (t - origin n)
    let J (n : ℕ) := Icc (σ n a) (σ n b)
    let μ := (volume : Measure ℝ).restrict (Icc a b)
    let ν (n : ℕ) := (volume : Measure ℝ).restrict (J n)
    let W (n : ℕ) := (active n).indicator (w n)
    let S (n : ℕ) (t : ℝ) := velocityPressureStressL1 (W n t) ((gInv n t).compLpL 2 vol (W n t))
    let hpSlice (n : ℕ) (t : ℝ) : Measurable (p n t) := (hp n).comp (measurable_const.prodMk measurable_id)
    (∀ n, (ν n (active n)).toReal ≤ τ) →
    (∀ n, AEStronglyMeasurable (w n) ((ν n).restrict (active n))) →
    (∀ n, ∀ᵐ t ∂(ν n).restrict (active n), ‖w n t‖ ≤ E) →
    (∀ n, AEStronglyMeasurable (gInv n) (ν n)) →
    (∀ n, ∀ᵐ t ∂ν n, ‖gInv n t‖ ≤ invCap) →
    (∀ n, ∀ t ∈ J n, ‖(G n t).symm.toContinuousLinearMap‖ * ‖(G n t).toContinuousLinearMap‖ ≤ Gcap) →
    (∀ n, ∀ t ∈ Icc a b, ‖(A n t).symm.toContinuousLinearMap‖ ≤ M) →
    (∀ n, ∀ t ∈ Icc a b, ‖D n t‖ ≤ L) →
    ∃ H ≥ (0 : ℝ), ∃ (T : ℕ → ℝ → StressTwo) (B : ℕ → Packet →L[ℝ] Packet)
      (R : ℕ → Lp Packet (4 / 3) μ),
      let U := (SNormLESNormFDerivOfEqConst C³ vol 2 : ℝ) * Real.sqrt (3 * (H ^ 2 * E ^ 2 * τ))
      let z (n : ℕ) (t : ℝ) := rootVectorFrequencyMultiplier (p n t) (hpSlice n t) (hb n t)
        (affineBesselStressDivergence (G n t) s hs (T n t))
      let u (n : ℕ) (t : ℝ) := B n (z n t)
      (∀ n t, (S n t : V → ComplexPressureStress) =ᵐ[vol] (T n t : V → ComplexPressureStress)) ∧
      (∀ n, ∀ t ∉ active n, T n t = 0) ∧
      (∀ n, (eLpNorm (S n) (4 / 3) (ν n)).toReal ≤ invCap * E ^ 2 * τ ^ (3 / 4 : ℝ)) ∧
      (∀ n, (eLpNorm (z n) (4 / 3) (ν n)).toReal ≤
        (Gcap * (3 * (2 * Real.pi))) * (invCap * (Real.sqrt (E * U) * U))) ∧
      (∀ n t, u n t ∈ packetFourierBand (K n) ∧
        negativeBesselSnapshot s (zero_le_one.trans hs) (u n t) = z n t) ∧
      (∀ n, (R n : ℝ → Packet) =ᵐ[μ] fun t => negativeBesselSnapshot s (zero_le_one.trans hs)
        (rootParabolicForcePacket (q n) (zero_lt_one.trans_le (hq n))
          (A n t) (hdet n t) (offset n t) (D n t) (u n (σ n t)))) ∧
      Tendsto R atTop (𝓝 0) := by
  classical
  intro σ J μ ν W S hpSlice hLength hw hEnergy hInv hMetric hFrame hA hD
  obtain ⟨H, hH, hSource⟩ := exists_rootPressureFreeStress_source_coordinates_of_activeWindow hKvel
  let U := (SNormLESNormFDerivOfEqConst C³ vol 2 : ℝ) * Real.sqrt (3 * (H ^ 2 * E ^ 2 * τ))
  let C₁ := invCap * E ^ 2 * τ ^ (3 / 4 : ℝ)
  let C₂ := (Gcap * (3 * (2 * Real.pi))) * (invCap * (Real.sqrt (E * U) * U))
  let z (n : ℕ) (T : ℝ → StressTwo) (t : ℝ) :=
    rootVectorFrequencyMultiplier (p n t) (hpSlice n t) (hb n t)
      (affineBesselStressDivergence (G n t) s hs (T t))
  have hSupplied (n : ℕ) : ∃ T : ℝ → StressTwo,
      (∀ t, (S n t : V → ComplexPressureStress) =ᵐ[vol] (T t : V → ComplexPressureStress)) ∧
      (∀ t ∉ active n, T t = 0) ∧ MemLp (S n) (4 / 3) (ν n) ∧ MemLp (z n T) (4 / 3) (ν n) ∧
      (eLpNorm (S n) (4 / 3) (ν n)).toReal ≤ C₁ ∧
      (eLpNorm (z n T) (4 / 3) (ν n)).toReal ≤ C₂ := by
    letI : IsFiniteMeasure (ν n) := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
    have hFrameAE : ∀ᵐ t ∂ν n,
        ‖(G n t).symm.toContinuousLinearMap‖ * ‖(G n t).toContinuousLinearMap‖ ≤ Gcap :=
      (ae_restrict_mem (measurableSet_Icc : MeasurableSet (J n))).mono (hFrame n)
    obtain ⟨T, hST, hZero, hS, _, hz, hSbound, _, hZbound⟩ :=
      hSource (hActive n) (w n) (hw n) (hBand n) hE (hEnergy n) (gInv n) (hInv n)
        hInvCap hGcap (hMetric n) (G n) (hG n) (hGi n) hFrameAE hs (p n) (hp n) (hb n)
    let U₀ := (SNormLESNormFDerivOfEqConst C³ vol 2 : ℝ) *
      Real.sqrt (3 * (H ^ 2 * E ^ 2 * (ν n (active n)).toReal))
    have hU₀ : 0 ≤ U₀ := by dsimp only [U₀]; positivity
    have hUbound : U₀ ≤ U := by
      dsimp only [U₀, U]
      gcongr
      exact hLength n
    have hSupper : (eLpNorm (S n) (4 / 3) (ν n)).toReal ≤ C₁ := hSbound.trans (by
      dsimp only [C₁]
      gcongr
      exact hLength n)
    have hZupper : (eLpNorm (z n T) (4 / 3) (ν n)).toReal ≤ C₂ := by
      refine hZbound.trans ?_
      change (Gcap * (3 * (2 * Real.pi))) * (invCap * (Real.sqrt (E * U₀) * U₀)) ≤ C₂
      dsimp only [C₂]
      gcongr
    exact ⟨T, hST, hZero, hS, hz, hSupper, hZupper⟩
  choose T hST hZero hS hz hSbound hZbound using hSupplied
  have hS' (n : ℕ) : ‖(hS n).toLp (S n)‖ ≤ C₁ := by simpa only [Lp.norm_toLp] using hSbound n
  have hz' (n : ℕ) : ‖(hz n).toLp (z n (T n))‖ ≤ C₂ := by simpa only [Lp.norm_toLp] using hZbound n
  obtain ⟨B, R, hu, hR, hLim⟩ :=
    exists_tendsto_rootSymbolProjectedStress_time_realization hs hL hGcap q origin hq hlim
      K hK a b p hp hb hSupport A hdet hAcont offset hoffset D hDcont G S T
      hA hD hFrame (fun n t _ => hST n t) hS hz hS' hz'
  exact ⟨H, hH, T, B, R, hST, hZero, hSbound, hZbound, hu, hR, hLim⟩

end NavierStokes
