import RootActiveWindowMaskedStress
import RootAnnularRawForceLimit
import RootConvectionCollarReadout

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
local notation "StressTwo" => Lp ComplexPressureStress 2 vol

local instance : Fact (1 ≤ (4 / 3 : ℝ≥0∞)) := ⟨by
  apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.div_ne_top (by simp) (by norm_num))).mp
  norm_num [ENNReal.toReal_div]⟩

set_option maxHeartbeats 1600000 in
/-- The signed self-convection term with the actual outer Fourier
    projection and finite phase mask vanishes on the root clock.
    The input collar is common to the child masks and outer projection. -/
theorem exists_tendsto_rootActiveWindowSignedMaskStress
    {ι : Type} {s r M L Gcap invCap E τ : ℝ}
    (hs : 1 ≤ s) (hr : 0 < r) (hL : 0 ≤ L) (hGcap : 0 ≤ Gcap)
    (hInvCap : 0 ≤ invCap) (hE : 0 ≤ E)
    {Kvel Kin Kout : Set V} (hKvel : IsCompact Kvel) (hKin : IsCompact Kin)
    (hKout : IsCompact Kout) (hSub : Kout ⊆ Kin) (hFloor : ∀ ξ ∈ Kout, r ≤ ‖ξ‖)
    {pOuter : V → ℝ} (hpOuter : Measurable pOuter) (hbOuter : ∀ ξ, |pOuter ξ| ≤ 1)
    (hOuter : ∀ ξ ∉ Kout, pOuter ξ = 0)
    (q origin : ℕ → ℝ) (hq : ∀ n, 1 ≤ q n) (hlim : Tendsto q atTop atTop) (a b : ℝ)
    (active : ℕ → Set ℝ) (hActive : ∀ n, MeasurableSet (active n))
    (w : ℕ → ℝ → Packet) (hBand : ∀ n, ∀ t ∈ active n, w n t ∈ packetFourierBand Kvel)
    (I : ℕ → Finset ι) (p : ℕ → ι → V → ℝ)
    (hp : ∀ n j, Measurable (p n j)) (hb : ∀ n j ξ, |p n j ξ| ≤ 1)
    (hPart : ∀ n ξ, ∑ j ∈ I n, p n j ξ ^ 2 ≤ 1)
    (hCollar : ∀ n, ∀ j ∈ I n, ∀ ξ ∉ Kin, p n j ξ = 0)
    (ψ : ℕ → ι → 𝓢(V, ℂ)) (hψ : ∀ n j, (∫⁻ y : V, ‖ψ n j y‖ₑ ^ (2 : ℕ)) = 1)
    (m : ℕ → ℝ → ι → V × V → ℝ)
    (hm : ∀ n, ∀ j ∈ I n, Measurable (fun z : ℝ × (V × V) => m n z.1 j z.2))
    (hmSlice : ∀ n t j, Measurable (m n t j)) (hm₁ : ∀ n t j z, |m n t j z| ≤ 1)
    (hm₀ : ∀ n t j z, 0 ≤ m n t j z)
    (gInv : ℕ → ℝ → C³ →L[ℂ] C³) (G : ℕ → ℝ → C³ ≃L[ℂ] C³)
    (hG : ∀ n, Continuous (fun t => (G n t).toContinuousLinearMap))
    (hGi : ∀ n, Continuous (fun t => (G n t).symm.toContinuousLinearMap))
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
    let F (n : ℕ) (t : ℝ) (v : Packet) := rootFrequencyProjectedForce pOuter hpOuter hbOuter
      (finiteRootVelocity (I n) (p n) (hp n) (hb n) (ψ n) (hψ n) (m n t) (hmSlice n t) (hm₁ n t) v - v)
    (∀ n, (ν n (active n)).toReal ≤ τ) →
    (∀ n, AEStronglyMeasurable (w n) ((ν n).restrict (active n))) →
    (∀ n, ∀ᵐ t ∂(ν n).restrict (active n), ‖w n t‖ ≤ E) →
    (∀ n, AEStronglyMeasurable (gInv n) (ν n)) →
    (∀ n, ∀ᵐ t ∂ν n, ‖gInv n t‖ ≤ invCap) →
    (∀ n, ∀ t ∈ J n, ‖(G n t).symm.toContinuousLinearMap‖ * ‖(G n t).toContinuousLinearMap‖ ≤ Gcap) →
    (∀ n, ∀ t ∈ Icc a b, ‖(A n t).symm.toContinuousLinearMap‖ ≤ M) →
    (∀ n, ∀ t ∈ Icc a b, ‖D n t‖ ≤ L) →
    ∃ H ≥ (0 : ℝ), ∃ (B : Packet →L[ℝ] Packet) (T : ℕ → ℝ → StressTwo)
      (R : ℕ → Lp Packet (4 / 3) μ),
      let U := (SNormLESNormFDerivOfEqConst C³ vol 2 : ℝ) * Real.sqrt (3 * (H ^ 2 * E ^ 2 * τ))
      let C := (Gcap * (3 * (2 * Real.pi))) * (invCap * (Real.sqrt (E * U) * U))
      let c := Kin.indicator (fun _ => (1 : ℝ))
      let hc : Measurable c := measurable_const.indicator hKin.isClosed.measurableSet
      let hbC : ∀ ξ, |c ξ| ≤ 1 := fun ξ => by
        classical
        by_cases hξ : ξ ∈ Kin <;> simp [c, hξ]
      let z (n : ℕ) (t : ℝ) := rootVectorFrequencyMultiplier c hc hbC
        (affineBesselStressDivergence (G n t) s hs (T n t))
      let Fchild (n : ℕ) (t : ℝ) := F n t (B (z n t))
      (∀ n t, (S n t : V → ComplexPressureStress) =ᵐ[vol] (T n t : V → ComplexPressureStress)) ∧
      (∀ n, ∀ t ∉ active n, T n t = 0) ∧
      (∀ n t, B (z n t) ∈ packetFourierBand Kin ∧
        negativeBesselSnapshot s (zero_le_one.trans hs) (B (z n t)) = z n t) ∧
      (∀ n t, negativeBesselSnapshot 3 (by norm_num) (B (z n t)) =
        rootVectorFrequencyMultiplier c hc hbC (affineBesselConvectionL1 (G n t) (gInv n t) (W n t) (W n t))) ∧
      (∀ n t (v : Packet), (∀ᵐ ξ ∂vol, ξ ∈ Kin →
          negativeBesselSnapshot s (zero_le_one.trans hs) v ξ =
            affineBesselStressDivergence (G n t) s hs (T n t) ξ) → F n t v = Fchild n t) ∧
      (∀ n t, Fchild n t ∈ packetFourierBand Kout) ∧
      (∀ n, MemLp (Fchild n) (4 / 3) (ν n)) ∧
      (∀ n, (eLpNorm (Fchild n) (4 / 3) (ν n)).toReal ≤ 2 * ‖B‖ * C) ∧
      (∀ n, (R n : ℝ → Packet) =ᵐ[μ] fun t => negativeBesselSnapshot s (zero_le_one.trans hs)
        (rootParabolicForcePacket (q n) (zero_lt_one.trans_le (hq n))
          (A n t) (hdet n t) (offset n t) (D n t) (Fchild n (σ n t)))) ∧
      (∀ n, ‖R n‖ ≤
        (L * (max 1 M ^ (2 : ℕ)) ^ (s / 2) * (1 + (r ^ 2)⁻¹) ^ (s / 2) *
          (2 * ‖B‖ * C)) * (q n) ^ (-s)) ∧
      Tendsto R atTop (𝓝 0) := by
  classical
  intro σ J μ ν W S F hLength hw hEnergy hInv hMetric hFrame hA hD
  obtain ⟨H, hH, B, hSource⟩ := exists_rootActiveWindowSignedMaskStress hKvel hKin hSub hs hpOuter hbOuter hOuter
  let U := (SNormLESNormFDerivOfEqConst C³ vol 2 : ℝ) * Real.sqrt (3 * (H ^ 2 * E ^ 2 * τ))
  let C := (Gcap * (3 * (2 * Real.pi))) * (invCap * (Real.sqrt (E * U) * U))
  let c := Kin.indicator (fun _ => (1 : ℝ))
  have hc : Measurable c := measurable_const.indicator hKin.isClosed.measurableSet
  have hbC (ξ : V) : |c ξ| ≤ 1 := by by_cases hξ : ξ ∈ Kin <;> simp [c, hξ]
  let z (n : ℕ) (T : ℝ → StressTwo) (t : ℝ) := rootVectorFrequencyMultiplier c hc hbC
    (affineBesselStressDivergence (G n t) s hs (T t))
  let Fchild (n : ℕ) (T : ℝ → StressTwo) (t : ℝ) := F n t (B (z n T t))
  have hOne (n : ℕ) : ∃ T : ℝ → StressTwo,
      (∀ t, (S n t : V → ComplexPressureStress) =ᵐ[vol] (T t : V → ComplexPressureStress)) ∧
      (∀ t ∉ active n, T t = 0) ∧
      (∀ t, B (z n T t) ∈ packetFourierBand Kin ∧
        negativeBesselSnapshot s (zero_le_one.trans hs) (B (z n T t)) = z n T t) ∧
      (∀ t (v : Packet), (∀ᵐ ξ ∂vol, ξ ∈ Kin →
          negativeBesselSnapshot s (zero_le_one.trans hs) v ξ =
            affineBesselStressDivergence (G n t) s hs (T t) ξ) → F n t v = Fchild n T t) ∧
      (∀ t, Fchild n T t ∈ packetFourierBand Kout) ∧
      MemLp (Fchild n T) (4 / 3) (ν n) ∧
      (eLpNorm (Fchild n T) (4 / 3) (ν n)).toReal ≤ 2 * ‖B‖ * C := by
    letI : IsFiniteMeasure (ν n) := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
    have hFrameAE : ∀ᵐ t ∂ν n,
        ‖(G n t).symm.toContinuousLinearMap‖ * ‖(G n t).toContinuousLinearMap‖ ≤ Gcap :=
      (ae_restrict_mem (measurableSet_Icc : MeasurableSet (J n))).mono (hFrame n)
    obtain ⟨T, hST, hZero, hu, hExact, hFband, hFmem, hFnorm⟩ :=
      hSource (I n) (p n) (hp n) (hb n) (hPart n) (hCollar n)
        (ψ n) (hψ n) (m n) (hm n) (hmSlice n) (hm₁ n) (hm₀ n)
        (hActive n) (w n) (hw n) (hBand n) hE (hEnergy n) (gInv n) (hInv n)
        hInvCap hGcap (hMetric n) (G n) (hG n) (hGi n) hFrameAE
    let U₀ := (SNormLESNormFDerivOfEqConst C³ vol 2 : ℝ) *
      Real.sqrt (3 * (H ^ 2 * E ^ 2 * (ν n (active n)).toReal))
    have hU₀ : 0 ≤ U₀ := by dsimp only [U₀]; positivity
    have hUle : U₀ ≤ U := by
      dsimp only [U₀, U]
      gcongr
      exact hLength n
    refine ⟨T, hST, hZero, hu, hExact, hFband, hFmem, hFnorm.trans ?_⟩
    change 2 * ‖B‖ * ((Gcap * (3 * (2 * Real.pi))) *
      (invCap * (Real.sqrt (E * U₀) * U₀))) ≤ 2 * ‖B‖ * C
    dsimp only [C]
    gcongr
  choose T hST hZero hu hExact hFband hFmem hFbound using hOne
  have hThree (n : ℕ) (t : ℝ) : negativeBesselSnapshot 3 (by norm_num) (B (z n (T n) t)) =
      rootVectorFrequencyMultiplier c hc hbC (affineBesselConvectionL1 (G n t) (gInv n t) (W n t) (W n t)) :=
    negativeBesselSnapshot_three_eq_projected_affineBesselConvectionL1 hs
      (G n t) (gInv n t) (W n t) (T n t) (hST n t) hc hbC _ (hu n t).2
  obtain ⟨R, hR, hRbound, hLimit⟩ :=
    exists_tendsto_rootAnnularRawForce_time (zero_lt_one.trans_le hs) hr hL hKout hFloor
      q origin hq hlim a b A hdet hAcont offset hoffset D hDcont (fun n => Fchild n (T n)) hFband
      hA hD hFmem hFbound
  exact ⟨H, hH, B, T, R, hST, hZero, hu, hThree, hExact, hFband, hFmem, hFbound,
    hR, hRbound, hLimit⟩

end NavierStokes
