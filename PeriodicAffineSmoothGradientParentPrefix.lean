import PeriodicAffineSmoothGradientPrefix
import PeriodicDiscreteCollarChargedPrefix

open MeasureTheory Set
open scoped ENNReal

namespace NavierStokes

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxHeartbeats 5000000 in
/-- The original signed prefix yields a strict earlier parent in a fixed
    registry chosen before the frame, center, cutoff receiver, and owned subinterval. -/
theorem exists_registered_parent_of_owned_smoothHigh_work_preassigned
    (χ : V → ℝ) (hχ : Continuous χ) (hcχ : HasCompactSupport χ) (m : ℕ) :
    ∃ B ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ {T ν reset horizon level floor M R r₀ s₀ scale origin : ℝ}
    {u₀ : Space → Space} {u : Velocity} {π : Pressure},
      ∀ (hu : SolvesOn (before T) ν u₀ u π) (hν : 0 < ν) (hreset : reset ∈ Ico 0 T) (horizonT : horizon < T)
    (hlevel : 0 < level) (hM : 0 < M) (hR : 1 ≤ R) (hfloor : floor ≤ M / 16)
    (hResetPower : cellIntegral 0 (gradientSquared (fun x => u (x, reset))) < level)
    (hr₀ : reset ≤ r₀) (hrs₀ : r₀ ≤ s₀) (hs₀ : s₀ ≤ horizon) (hscale : 0 < scale)
    (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (J : Fin 3 → Finset ℤ)
    (hPad : ∀ i n, n ∉ E → periodicDyadicOutputMultiplier (J i) n = 0),
    let a₀ := normalizedTime scale origin r₀
    let b₀ := normalizedTime scale origin s₀
    let clock := physicalTime scale origin
    let p := periodicSmoothConvectionMultipliers J
    (∀ n, p 0 n ≠ 0 → M < frequencyMagnitude n ∧ frequencyMagnitude n ≤ 4 * R) →
    (∀ n, p 1 n ≠ 0 → M < frequencyMagnitude n ∧ frequencyMagnitude n ≤ 4 * R) →
      ∀ {c D F radius Lanchor Lphase ε ε₀ amp charge duration : ℝ},
      0 < c → 0 ≤ D → 0 ≤ F → 0 < Lanchor → 0 ≤ Lphase → 0 ≤ ε → 0 < ε₀ → 0 ≤ amp →
      ((1 + Lphase) ^ m)⁻¹ ≤ ε → Real.sqrt (B * D ^ 3) / (c * Lanchor) ^ m ≤ ε →
      0 < charge → 0 < duration →
      level ≤ scale * (charge / (2 * (1 + C * amp) * duration)) →
      (∀ i k, (∃ n ∈ periodicDyadicBandModes k, p i n ≠ 0) → 0 ≤ k ∧ periodicDyadicBandModes k ⊆ E) →
      (∀ k, (∃ n ∈ periodicDyadicBandModes k, p 2 n ≠ 0) →
        c * scale ≤ periodicDyadicScale k ∧ periodicDyadicScale k ≤ D * scale) →
      ∃ S : Finset GridPhase,
      let A (i : Fin 3) := periodicConvectionActiveGridLabels (p i) S
      ∃ events : Finset FloorTaylorEvent, events.card ≤ 2 ^ (periodicConvectionGridOwnershipInputs (A 0 ∪ A 1)).card ∧
      ∀ {r s : ℝ}, r₀ ≤ r → r < s → s ≤ s₀ → scale ^ 2 * (s - r) ≤ duration →
      let a := normalizedTime scale origin r
      let b := normalizedTime scale origin s
      ∀ (cell : Space) (e : ℝ → Space ≃L[ℝ] Space) (center corner : ℝ → Space),
      ContinuousOn (fun τ => (e τ).toContinuousLinearMap) (Icc a b) → ContinuousOn center (Icc a b) →
      (∀ τ ∈ Icc a b, ‖(e τ).toContinuousLinearMap‖ ≤ F ∧ LinearMap.det (e τ).toLinearEquiv.toLinearMap = 1) →
      (∀ y ∈ tsupport (fun x : Space => χ (chart.symm x)), ‖y‖ ≤ radius) →
      (∀ τ ∈ Icc a b, tsupport (fun x : Space => χ (chart.symm x)) ⊆
        affinePosition scale (center τ) (e τ) ⁻¹' {x : Space | ∀ j, x j ∈ Ioc (corner τ j) (corner τ j + 1)}) →
      ∀ (Φ : V × ℝ → C³), ContinuousOn Φ (univ ×ˢ Icc a b) →
      let θ (τ : ℝ) (y : Space) := χ (chart.symm y) • complexPacketRealVelocity (Φ (chart.symm y, τ))
      (∀ τ ∈ Icc a b, Real.sqrt (6 * D) * Real.sqrt (∑ i : Fin 3, ∫ y, |e τ (θ τ y) i| ^ 2) ≤ amp) →
      let U (τ : ℝ) (n : WaveVector) := velocityFourierCoeff (fun x => u (x, clock τ)) n
      let out (τ : ℝ) := affineHighOutputReceiver scale (e τ) (center τ) (θ τ)
      let v (τ : ℝ) (i : Fin 3) (n : WaveVector) := periodicDyadicOutputMultiplier (J i) n • U τ n
      let work (τ : ℝ) := (periodicConvectionWork E (v τ 0) (v τ 1)
        (fun n => periodicDyadicOutputMultiplier (J 2) n • lerayMode n (out τ n))).re
      let Z (τ : ℝ) := A 2 \ periodicReceiverRootFarLabels scale (F * radius) Lanchor (center τ) (A 2)
      let H (j : Bool) (τ : ℝ) := (Z τ).biUnion
        (fun z => periodicDiscreteConvectionInputCollar Lphase z (if j then A 1 else A 0))
      ((charge + (ε₀ * (scale ^ 2 * (s - r)) +
          ((ε * (C * amp) * scale) / ν) * (dissipationMeasure T ν cell u (Ioc r s)).toReal) ≤
          |∫ τ in Ioc a b, work τ|) →
        ∃ τ ∈ Ioo a b, ∃ j : Bool, ∃ q ∈ Ioc reset (clock τ),
          let P := periodicConvectionGridOwnershipInputs (H j τ)
          (P, q) ∈ events ∧ AffineStrictParentAtLevel hu reset s level (P, q) ∧
            HeatInputVelocityParent u reset q (4 * R) level P) := by
  obtain ⟨B, hB, C, hC, hUniform⟩ := exists_uniform_owned_smoothHigh_sampledCollarBound_preassigned χ hχ hcχ m
  refine ⟨B, hB, C, hC, ?_⟩
  intro T ν reset horizon level floor M R r₀ s₀ scale origin u₀ u π
    hu hν hreset horizonT hlevel hM hR hfloor hResetPower hr₀ hrs₀ hs₀ hscale E hE₀ J hPad a₀ b₀ clock p hp₀ hp₁
  have hTime : ∀ τ ∈ Icc a₀ b₀, clock τ ∈ Ico 0 T := fun τ hτ =>
    physicalTime_mem_Ico hscale.ne' (hreset.1.trans hr₀) (hs₀.trans_lt horizonT) hτ
  intro c D F radius Lanchor Lphase ε ε₀ amp charge duration hc hD hF hLa hLp hε hε₀ hAmp hPhase hRatio
    hcharge hdur hFront hBand hWindow
  obtain ⟨S, hS⟩ := hUniform hu hscale (normalizedTime_monotone scale origin hrs₀) hTime E hE₀ J hPad
    hc hD hF hLa hLp hε hε₀ hAmp hPhase hRatio
  let A (i : Fin 3) := periodicConvectionActiveGridLabels (p i) S
  have hActive (i : Fin 3) (z : GridPhase) (hz : z ∈ A i) : periodicDyadicBandModes z.1 ⊆ E :=
    (hBand i z.1 ((mem_periodicConvectionActiveGridLabels (p i) S z).mp hz).2).2
  have hAB : ∀ z ∈ A 0 ∪ A 1, periodicDyadicBandModes z.1 ⊆ E := fun z hz =>
    (Finset.mem_union.mp hz).elim (hActive 0 z) (hActive 1 z)
  obtain ⟨events, hCard, hFind⟩ := hu.exists_registered_parent_of_sampled_collar_charge hν hreset horizonT
    hlevel hM hR hfloor hResetPower S S (p 0) (p 1) hp₀ hp₁ E hE₀ hAB
  refine ⟨S, ?_⟩
  intro A'
  refine ⟨events, hCard, ?_⟩
  intro r s hr hrs hs hWidth a b cell e center corner he hCenter hdet hRad hCell Φ hΦ θ hCap U out v work Z H hWork
  have hMono := normalizedTime_monotone scale origin
  obtain ⟨hInt, hCluster, hPoint⟩ := hS S (fun _ hz => hz) (hMono hr) (hMono hrs.le) (hMono hs)
    cell e center corner he hCenter hdet hRad hCell Φ hΦ hCap hBand hWindow
  have hCA : 0 ≤ C * amp := mul_nonneg hC hAmp
  refine hFind (r := r) (s := s) (scale := scale) (origin := origin) (cap := 1 + C * amp)
    (hr₀.trans hr) hrs (hs.trans hs₀) hscale hcharge hdur (by positivity) hWidth hFront cell work H hInt
    (fun τ hτ => hCluster τ ⟨hτ.1.le, hτ.2.le⟩) (fun τ hτ => ?_) hWork
  refine (hPoint τ ⟨hτ.1.le, hτ.2.le⟩).trans (add_le_add le_rfl ?_)
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hscale.le))
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  linarith

set_option maxHeartbeats 5000000 in
/-- Specialize the preassigned parent registry to one receiver. -/
theorem exists_registered_parent_of_owned_smoothHigh_work_uniform
    (χ : V → ℝ) (hχ : Continuous χ) (hcχ : HasCompactSupport χ) (m : ℕ) :
    ∃ B ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ {T ν reset horizon level floor M R r s scale origin : ℝ}
    {u₀ : Space → Space} {u : Velocity} {π : Pressure},
      ∀ (hu : SolvesOn (before T) ν u₀ u π) (hν : 0 < ν) (hreset : reset ∈ Ico 0 T) (horizonT : horizon < T)
    (hlevel : 0 < level) (hM : 0 < M) (hR : 1 ≤ R) (hfloor : floor ≤ M / 16)
    (hResetPower : cellIntegral 0 (gradientSquared (fun x => u (x, reset))) < level)
    (hr : reset ≤ r) (hrs : r < s) (hs : s ≤ horizon) (hscale : 0 < scale)
    (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (J : Fin 3 → Finset ℤ)
    (hPad : ∀ i n, n ∉ E → periodicDyadicOutputMultiplier (J i) n = 0),
    let a := normalizedTime scale origin r
    let b := normalizedTime scale origin s
    let clock := physicalTime scale origin
    let p := periodicSmoothConvectionMultipliers J
    (∀ n, p 0 n ≠ 0 → M < frequencyMagnitude n ∧ frequencyMagnitude n ≤ 4 * R) →
    (∀ n, p 1 n ≠ 0 → M < frequencyMagnitude n ∧ frequencyMagnitude n ≤ 4 * R) →
      ∀ {c D F radius Lanchor Lphase ε ε₀ amp charge duration : ℝ},
      0 < c → 0 ≤ D → 0 ≤ F → 0 < Lanchor → 0 ≤ Lphase → 0 ≤ ε → 0 < ε₀ → 0 ≤ amp →
      ((1 + Lphase) ^ m)⁻¹ ≤ ε → Real.sqrt (B * D ^ 3) / (c * Lanchor) ^ m ≤ ε →
      0 < charge → 0 < duration → scale ^ 2 * (s - r) ≤ duration →
      level ≤ scale * (charge / (2 * (1 + C * amp) * duration)) →
      ∀ (cell : Space) (e : ℝ → Space ≃L[ℝ] Space) (center corner : ℝ → Space),
      ContinuousOn (fun τ => (e τ).toContinuousLinearMap) (Icc a b) → ContinuousOn center (Icc a b) →
      (∀ τ ∈ Icc a b, ‖(e τ).toContinuousLinearMap‖ ≤ F ∧ LinearMap.det (e τ).toLinearEquiv.toLinearMap = 1) →
      (∀ y ∈ tsupport (fun x : Space => χ (chart.symm x)), ‖y‖ ≤ radius) →
      (∀ τ ∈ Icc a b, tsupport (fun x : Space => χ (chart.symm x)) ⊆
        affinePosition scale (center τ) (e τ) ⁻¹' {x : Space | ∀ j, x j ∈ Ioc (corner τ j) (corner τ j + 1)}) →
      ∀ (Φ : V × ℝ → C³), ContinuousOn Φ (univ ×ˢ Icc a b) →
      let θ (τ : ℝ) (y : Space) := χ (chart.symm y) • complexPacketRealVelocity (Φ (chart.symm y, τ))
      (∀ τ ∈ Icc a b, Real.sqrt (6 * D) * Real.sqrt (∑ i : Fin 3, ∫ y, |e τ (θ τ y) i| ^ 2) ≤ amp) →
      (∀ i k, (∃ n ∈ periodicDyadicBandModes k, p i n ≠ 0) → 0 ≤ k ∧ periodicDyadicBandModes k ⊆ E) →
      (∀ k, (∃ n ∈ periodicDyadicBandModes k, p 2 n ≠ 0) →
        c * scale ≤ periodicDyadicScale k ∧ periodicDyadicScale k ≤ D * scale) →
      let U (τ : ℝ) (n : WaveVector) := velocityFourierCoeff (fun x => u (x, clock τ)) n
      let out (τ : ℝ) := affineHighOutputReceiver scale (e τ) (center τ) (θ τ)
      let v (τ : ℝ) (i : Fin 3) (n : WaveVector) := periodicDyadicOutputMultiplier (J i) n • U τ n
      let work (τ : ℝ) := (periodicConvectionWork E (v τ 0) (v τ 1)
        (fun n => periodicDyadicOutputMultiplier (J 2) n • lerayMode n (out τ n))).re
      ∃ S : Finset GridPhase,
      let A (i : Fin 3) := periodicConvectionActiveGridLabels (p i) S
      let Z (τ : ℝ) := A 2 \ periodicReceiverRootFarLabels scale (F * radius) Lanchor (center τ) (A 2)
      let H (j : Bool) (τ : ℝ) := (Z τ).biUnion
        (fun z => periodicDiscreteConvectionInputCollar Lphase z (if j then A 1 else A 0))
      ∃ events : Finset FloorTaylorEvent, events.card ≤ 2 ^ (periodicConvectionGridOwnershipInputs (A 0 ∪ A 1)).card ∧
        ((charge + (ε₀ * (scale ^ 2 * (s - r)) +
          ((ε * (C * amp) * scale) / ν) * (dissipationMeasure T ν cell u (Ioc r s)).toReal) ≤
          |∫ τ in Ioc a b, work τ|) →
        ∃ τ ∈ Ioo a b, ∃ j : Bool, ∃ q ∈ Ioc reset (clock τ),
          let P := periodicConvectionGridOwnershipInputs (H j τ)
          (P, q) ∈ events ∧ AffineStrictParentAtLevel hu reset s level (P, q) ∧
            HeatInputVelocityParent u reset q (4 * R) level P) := by
  obtain ⟨B, hB, C, hC, hPreassigned⟩ := exists_registered_parent_of_owned_smoothHigh_work_preassigned χ hχ hcχ m
  refine ⟨B, hB, C, hC, ?_⟩
  intro T ν reset horizon level floor M R r s scale origin u₀ u π
    hu hν hreset horizonT hlevel hM hR hfloor hResetPower hr hrs hs hscale E hE₀ J hPad a b clock p hp₀ hp₁
    c D F radius Lanchor Lphase ε ε₀ amp charge duration hc hD hF hLa hLp hε hε₀ hAmp hPhase hRatio
    hcharge hdur hWidth hFront cell e center corner he hCenter hdet hRad hCell Φ hΦ θ hCap hBand hWindow U out v work
  obtain ⟨S, events, hCard, hFind⟩ := hPreassigned (origin := origin) hu hν hreset horizonT hlevel hM hR hfloor
    hResetPower hr hrs.le hs hscale E hE₀ J hPad hp₀ hp₁ hc hD hF hLa hLp hε hε₀ hAmp hPhase hRatio
    hcharge hdur hFront hBand hWindow
  refine ⟨S, ?_⟩
  intro A Z H
  exact ⟨events, hCard, hFind le_rfl hrs le_rfl hWidth cell e center corner he hCenter hdet hRad hCell Φ hΦ hCap⟩

set_option maxHeartbeats 3000000 in
/-- The uniform signed detector specialized to one physical prefix. -/
theorem SolvesOn.exists_registered_parent_of_owned_smoothHigh_work
    {T ν reset horizon level floor M R r s scale origin : ℝ}
    {u₀ : Space → Space} {u : Velocity} {π : Pressure}
    (hu : SolvesOn (before T) ν u₀ u π) (hν : 0 < ν) (hreset : reset ∈ Ico 0 T) (horizonT : horizon < T)
    (hlevel : 0 < level) (hM : 0 < M) (hR : 1 ≤ R) (hfloor : floor ≤ M / 16)
    (hResetPower : cellIntegral 0 (gradientSquared (fun x => u (x, reset))) < level)
    (hr : reset ≤ r) (hrs : r < s) (hs : s ≤ horizon) (hscale : 0 < scale)
    (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (J : Fin 3 → Finset ℤ)
    (hPad : ∀ i n, n ∉ E → periodicDyadicOutputMultiplier (J i) n = 0)
    (χ : V → ℝ) (hχ : Continuous χ) (hcχ : HasCompactSupport χ) (m : ℕ) :
    let a := normalizedTime scale origin r
    let b := normalizedTime scale origin s
    let clock := physicalTime scale origin
    let p := periodicSmoothConvectionMultipliers J
    (∀ n, p 0 n ≠ 0 → M < frequencyMagnitude n ∧ frequencyMagnitude n ≤ 4 * R) →
    (∀ n, p 1 n ≠ 0 → M < frequencyMagnitude n ∧ frequencyMagnitude n ≤ 4 * R) →
    ∃ B ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ {c D F radius Lanchor Lphase ε ε₀ amp charge duration : ℝ},
      0 < c → 0 ≤ D → 0 ≤ F → 0 < Lanchor → 0 ≤ Lphase → 0 ≤ ε → 0 < ε₀ → 0 ≤ amp →
      ((1 + Lphase) ^ m)⁻¹ ≤ ε → Real.sqrt (B * D ^ 3) / (c * Lanchor) ^ m ≤ ε →
      0 < charge → 0 < duration → scale ^ 2 * (s - r) ≤ duration →
      level ≤ scale * (charge / (2 * (1 + C * amp) * duration)) →
      ∀ (cell : Space) (e : ℝ → Space ≃L[ℝ] Space) (center corner : ℝ → Space),
      ContinuousOn (fun τ => (e τ).toContinuousLinearMap) (Icc a b) → ContinuousOn center (Icc a b) →
      (∀ τ ∈ Icc a b, ‖(e τ).toContinuousLinearMap‖ ≤ F ∧ LinearMap.det (e τ).toLinearEquiv.toLinearMap = 1) →
      (∀ y ∈ tsupport (fun x : Space => χ (chart.symm x)), ‖y‖ ≤ radius) →
      (∀ τ ∈ Icc a b, tsupport (fun x : Space => χ (chart.symm x)) ⊆
        affinePosition scale (center τ) (e τ) ⁻¹' {x : Space | ∀ j, x j ∈ Ioc (corner τ j) (corner τ j + 1)}) →
      ∀ (Φ : V × ℝ → C³), ContinuousOn Φ (univ ×ˢ Icc a b) →
      let θ (τ : ℝ) (y : Space) := χ (chart.symm y) • complexPacketRealVelocity (Φ (chart.symm y, τ))
      (∀ τ ∈ Icc a b, Real.sqrt (6 * D) * Real.sqrt (∑ i : Fin 3, ∫ y, |e τ (θ τ y) i| ^ 2) ≤ amp) →
      (∀ i k, (∃ n ∈ periodicDyadicBandModes k, p i n ≠ 0) → 0 ≤ k ∧ periodicDyadicBandModes k ⊆ E) →
      (∀ k, (∃ n ∈ periodicDyadicBandModes k, p 2 n ≠ 0) →
        c * scale ≤ periodicDyadicScale k ∧ periodicDyadicScale k ≤ D * scale) →
      let U (τ : ℝ) (n : WaveVector) := velocityFourierCoeff (fun x => u (x, clock τ)) n
      let out (τ : ℝ) := affineHighOutputReceiver scale (e τ) (center τ) (θ τ)
      let v (τ : ℝ) (i : Fin 3) (n : WaveVector) := periodicDyadicOutputMultiplier (J i) n • U τ n
      let work (τ : ℝ) := (periodicConvectionWork E (v τ 0) (v τ 1)
        (fun n => periodicDyadicOutputMultiplier (J 2) n • lerayMode n (out τ n))).re
      ∃ S : Finset GridPhase,
      let A (i : Fin 3) := periodicConvectionActiveGridLabels (p i) S
      let Z (τ : ℝ) := A 2 \ periodicReceiverRootFarLabels scale (F * radius) Lanchor (center τ) (A 2)
      let H (j : Bool) (τ : ℝ) := (Z τ).biUnion
        (fun z => periodicDiscreteConvectionInputCollar Lphase z (if j then A 1 else A 0))
      ∃ events : Finset FloorTaylorEvent, events.card ≤ 2 ^ (periodicConvectionGridOwnershipInputs (A 0 ∪ A 1)).card ∧
        ((charge + (ε₀ * (scale ^ 2 * (s - r)) +
          ((ε * (C * amp) * scale) / ν) * (dissipationMeasure T ν cell u (Ioc r s)).toReal) ≤
          |∫ τ in Ioc a b, work τ|) →
        ∃ τ ∈ Ioo a b, ∃ j : Bool, ∃ q ∈ Ioc reset (clock τ),
          let P := periodicConvectionGridOwnershipInputs (H j τ)
          (P, q) ∈ events ∧ AffineStrictParentAtLevel hu reset s level (P, q) ∧
            HeatInputVelocityParent u reset q (4 * R) level P) := by
  intro a b clock p hp₀ hp₁
  obtain ⟨B, hB, C, hC, h⟩ := exists_registered_parent_of_owned_smoothHigh_work_uniform χ hχ hcχ m
  exact ⟨B, hB, C, hC, h (origin := origin) hu hν hreset horizonT hlevel hM hR hfloor hResetPower hr hrs hs hscale
    E hE₀ J hPad hp₀ hp₁⟩

end NavierStokes
