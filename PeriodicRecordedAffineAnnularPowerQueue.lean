import PeriodicRecordedAffineAnnularOwnedPowerPayment
import PeriodicRecordedAffineAnnularPowerParent

open MeasureTheory Set
open scoped Classical ContDiff InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "chart" => (EuclideanSpace.equiv (Fin 3) ℝ)
local instance : IsScalarTower ℝ ℂ PhysicalPeriodicSource := IsScalarTower.restrictScalars ℝ ℂ _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4600000 in
/-- Preassign the finite charged-parent registry before choosing the physical
    cutoff used by the owned annular source on its exact prefix. -/
theorem SolvesOn.exists_preassigned_annularPower_payment_or_registered_parent_for_cutoff
    {K : Set V} (hK : IsCompact K) {T ν reset δ bound B C Ef amp : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hReset : reset ∈ Ico 0 T)
    (hδ : 0 < δ) (hBound : 0 < bound) (hB : 1 ≤ B) (hC : 2 * B ≤ C) (hEf : 0 ≤ Ef) (hAmp : 0 ≤ amp) :
    ∃ level > (0 : ℝ), ∃ Λ ≥ (1 : ℝ), ∀ root ≥ Λ, ∀ horizon < T,
    ∀ (scale : ℝˣ), 1 ≤ (scale : ℝ) →
    let aScale := (scale : ℝ)
    let R := (C * Real.sqrt aScale) * aScale
    let K₁ := Real.sqrt ((5 * B) ^ 3) * (1 + (Real.sqrt 3 * (Ef * ‖complexPacketRealVelocity‖)) * amp)
    ∃ J : Finset OwnershipSpatialSourceIndex, ∃ events : Finset FloorTaylorEvent,
    (∀ x ∈ events, reset < x.2 ∧ ∀ n ∈ ownershipInputClusterModes x.1,
      RecurrentBlockBandExit.heatInputFloor root ≤ frequencyMagnitude n) ∧
    ∀ (χ : Space → ℝ), ContDiff ℝ 1 χ → HasCompactSupport χ → (∀ y, |χ y| ≤ 1) →
    ∀ {origin q b M : ℝ}, 4 * RecurrentBlockBandExit.heatInputFloor root < M → M ≤ aScale →
    let clock := physicalTime aScale origin
    let I := Icc q b
    MapsTo clock I (Icc reset horizon) →
    ∀ (O : Finset WaveVector), (0 : WaveVector) ∉ O → (∀ n ∈ O, frequencyMagnitude n ≤ B * aScale) →
    ∀ (e : ℝ → Space ≃L[ℝ] Space) (center corner : ℝ → Space) (cell : Space),
    ContinuousOn (fun t => (e t).toContinuousLinearMap) I → ContinuousOn center I →
    (∀ t ∈ I, ‖(e t).toContinuousLinearMap‖ ≤ Ef) →
    (∀ t ∈ I, LinearMap.det (e t).toLinearEquiv.toLinearMap = 1) →
    (∀ t ∈ I, tsupport χ ⊆ affinePosition aScale (center t) (e t) ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner t i) (corner t i + 1)}) →
    ∀ (z : ℝ → Packet) (Φ : V × ℝ → C³),
    (∀ t ∈ I, z t ∈ packetFourierBand K) → ContinuousOn Φ (univ ×ˢ I) →
    (∀ t ∈ I, (fun y => Φ (y, t)) =ᵐ[(volume : Measure V)]
      (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) (z t) : V → C³)) →
    (∀ t ∈ I, ‖z t‖ ≤ amp) →
    ∀ (high : ℝ → ℝ) (g g₀ : ℝ → PhysicalPeriodicSource),
      OwnedHighConvectionSourceHitData hu scale origin q b M bound δ high g →
      g = physicalAnnularOutputProjection O ∘ g₀ →
    let θ (t : ℝ) (y : Space) := χ y • complexPacketRealVelocity (Φ ((chart).symm y, t))
    (∀ t ∈ I, AffineHighDerivativeSourceBundle aScale (e t) (center t) (θ t)
      {n | M < frequencyMagnitude n} (g₀ t)) →
    ∃ t ∈ Ioo q b,
      (ν * δ * C ^ 2 / (72 * B * K₁)) ≤ (dissipationMeasure T ν cell u (Ioc (clock q) (clock t))).toReal ∨
      let d := (δ / 2) / (2 * bound)
      ∃ Q : Finset OwnershipInteractionPacketIndex,
        (∀ j ∈ Q, j.2 ∈ J ∧ ownershipInputPacketAboveFloor (RecurrentBlockBandExit.heatInputFloor root) j.2.1) ∧
        d ^ 2 ≤ affineBundleChargeSq hu (clock q) (clock t) Q ∧
        ∃ second : Bool, ∃ P ⊆ Q,
          d ^ 2 / 2 ≤ affineBundleChargeSq hu (clock q) (clock t) P ∧
          ∃ x ∈ events, x.1 = P.image (fun j => if second then j.2.2 else j.2.1) ∧
            AffineStrictParentAtLevel hu reset (clock t) level x ∧
            ∀ n ∈ ownershipInputClusterModes x.1, frequencyMagnitude n ≤ 4 * R := by
  obtain ⟨level, hLevel, Λ, hΛ, hPreassign⟩ :=
    hu.exists_registered_parent_of_annularPowerInput_charge hν hReset (half_pos hδ) hBound
  refine ⟨level, hLevel, Λ, hΛ, ?_⟩
  intro root hRoot horizon hHorizon scale hscale aScale R K₁
  obtain ⟨J, events, hEvents, hFind⟩ := hPreassign root hRoot horizon hHorizon R
  refine ⟨J, events, hEvents, ?_⟩
  intro χ hχ hχc hχb origin q b M hFloor hM clock I hClock O hO₀ hO e center corner cell
    he hCenter hFrame hDet hCell z Φ hz hΦ hRep hNorm high g g₀ hHit hg θ hBundle
  have hTime : MapsTo clock I (Ico 0 T) := fun t ht =>
    ⟨hReset.1.trans (hClock ht).1, (hClock ht).2.trans_lt hHorizon⟩
  obtain ⟨t, ht, k, hk, hG, hSupport, _, _, hPay⟩ :=
    hu.owned_annularHigh_physicalPayment_or_powerCutoff_charge_with_source_prefix hK hν hmean hδ hB hC hEf hAmp
      scale hscale hM O hO₀ hO e center corner cell hχ hχc hχb z Φ high g g₀ hHit hg
      hTime he hCenter hFrame hDet hCell hz hΦ hRep hNorm hBundle
  refine ⟨t, ht, ?_⟩
  rcases hPay with hPay | ⟨_, sign, hSign, _, hCharge⟩
  · exact Or.inl hPay
  right
  have hq : q ∈ I := ⟨le_rfl, ht.1.le.trans ht.2.le⟩
  have hti : t ∈ I := ⟨ht.1.le, ht.2.le⟩
  have hScalePos : 0 < aScale := zero_lt_one.trans_le hscale
  have hTimeLt : clock q < clock t := by
    dsimp only [clock, physicalTime]
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ht.1 (sq_pos_of_pos (inv_pos.mpr hScalePos))) le_rfl
  have hθ (τ : ℝ) (hτ : τ ∈ I) : ContDiff ℝ 1 (θ τ) ∧ HasCompactSupport (θ τ) :=
    ⟨hχ.smul ((contDiff_projectedCutoffAdjointSlice hK z hz Φ hΦ hRep hτ).of_le (by simp)), hχc.smul_right⟩
  obtain ⟨hG, hGnorm⟩ := hG
  obtain ⟨⟨hTest, hTestNorm⟩, hTestSupport, hExact⟩ :=
    hu.annularPowerInput_replay_owned_source_prefix (R := R) hν hmean scale hscale O hq hti ht.1.le
      e center θ g g₀ hg k hTime hθ hBundle hG hSupport
  let test (x : ℝ) : PhysicalPeriodicSource := physicalAnnularPowerInputProjection R
    (k • ((((aScale : ℝ) : ℂ) ^ 2) • g (normalizedTime aScale origin x)))
  have hTestCharge : δ / 2 ≤ |∫ τ in Ioc (clock q) (clock t),
      (⟪test τ, normalizedFourierSourceAt hu zero_lt_one 0 τ⟫_ℂ).re| := by
    rw [hExact, abs_mul, abs_of_nonneg (zero_le_one.trans hk)]
    have hpos := (half_pos hδ).le
    refine hCharge.trans ((le_abs_self _).trans ?_)
    rw [abs_mul, hSign, one_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) hk
  have hNorm' := hTestNorm.trans_eq hGnorm
  exact hFind (clock q) (clock t) (hClock hq).1 hTimeLt (hClock hti).2 M hFloor test hTest hNorm'
    hTestSupport hTestCharge

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4600000 in
/-- Fixed-cutoff form of the preassigned annular source payment. -/
theorem SolvesOn.exists_preassigned_annularPower_payment_or_registered_parent
    {K : Set V} (hK : IsCompact K) {T ν reset δ bound B C Ef amp : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hReset : reset ∈ Ico 0 T)
    (hδ : 0 < δ) (hBound : 0 < bound) (hB : 1 ≤ B) (hC : 2 * B ≤ C) (hEf : 0 ≤ Ef) (hAmp : 0 ≤ amp)
    {χ : Space → ℝ} (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) (hχb : ∀ y, |χ y| ≤ 1) :
    ∃ level > (0 : ℝ), ∃ Λ ≥ (1 : ℝ), ∀ root ≥ Λ, ∀ horizon < T,
    ∀ (scale : ℝˣ), 1 ≤ (scale : ℝ) →
    let aScale := (scale : ℝ)
    let R := (C * Real.sqrt aScale) * aScale
    let K₁ := Real.sqrt ((5 * B) ^ 3) * (1 + (Real.sqrt 3 * (Ef * ‖complexPacketRealVelocity‖)) * amp)
    ∃ J : Finset OwnershipSpatialSourceIndex, ∃ events : Finset FloorTaylorEvent,
    (∀ x ∈ events, reset < x.2 ∧ ∀ n ∈ ownershipInputClusterModes x.1,
      RecurrentBlockBandExit.heatInputFloor root ≤ frequencyMagnitude n) ∧
    ∀ {origin q b M : ℝ}, 4 * RecurrentBlockBandExit.heatInputFloor root < M → M ≤ aScale →
    let clock := physicalTime aScale origin
    let I := Icc q b
    MapsTo clock I (Icc reset horizon) →
    ∀ (O : Finset WaveVector), (0 : WaveVector) ∉ O → (∀ n ∈ O, frequencyMagnitude n ≤ B * aScale) →
    ∀ (e : ℝ → Space ≃L[ℝ] Space) (center corner : ℝ → Space) (cell : Space),
    ContinuousOn (fun t => (e t).toContinuousLinearMap) I → ContinuousOn center I →
    (∀ t ∈ I, ‖(e t).toContinuousLinearMap‖ ≤ Ef) →
    (∀ t ∈ I, LinearMap.det (e t).toLinearEquiv.toLinearMap = 1) →
    (∀ t ∈ I, tsupport χ ⊆ affinePosition aScale (center t) (e t) ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner t i) (corner t i + 1)}) →
    ∀ (z : ℝ → Packet) (Φ : V × ℝ → C³),
    (∀ t ∈ I, z t ∈ packetFourierBand K) → ContinuousOn Φ (univ ×ˢ I) →
    (∀ t ∈ I, (fun y => Φ (y, t)) =ᵐ[(volume : Measure V)]
      (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) (z t) : V → C³)) →
    (∀ t ∈ I, ‖z t‖ ≤ amp) →
    ∀ (high : ℝ → ℝ) (g g₀ : ℝ → PhysicalPeriodicSource),
      OwnedHighConvectionSourceHitData hu scale origin q b M bound δ high g →
      g = physicalAnnularOutputProjection O ∘ g₀ →
    let θ (t : ℝ) (y : Space) := χ y • complexPacketRealVelocity (Φ ((chart).symm y, t))
    (∀ t ∈ I, AffineHighDerivativeSourceBundle aScale (e t) (center t) (θ t)
      {n | M < frequencyMagnitude n} (g₀ t)) →
    ∃ t ∈ Ioo q b,
      (ν * δ * C ^ 2 / (72 * B * K₁)) ≤ (dissipationMeasure T ν cell u (Ioc (clock q) (clock t))).toReal ∨
      let d := (δ / 2) / (2 * bound)
      ∃ Q : Finset OwnershipInteractionPacketIndex,
        (∀ j ∈ Q, j.2 ∈ J ∧ ownershipInputPacketAboveFloor (RecurrentBlockBandExit.heatInputFloor root) j.2.1) ∧
        d ^ 2 ≤ affineBundleChargeSq hu (clock q) (clock t) Q ∧
        ∃ second : Bool, ∃ P ⊆ Q,
          d ^ 2 / 2 ≤ affineBundleChargeSq hu (clock q) (clock t) P ∧
          ∃ x ∈ events, x.1 = P.image (fun j => if second then j.2.2 else j.2.1) ∧
            AffineStrictParentAtLevel hu reset (clock t) level x ∧
            ∀ n ∈ ownershipInputClusterModes x.1, frequencyMagnitude n ≤ 4 * R := by
  have hReady := @SolvesOn.exists_preassigned_annularPower_payment_or_registered_parent_for_cutoff K hK T ν reset δ bound B C Ef amp
    u₀ u p hu hν hmean hReset hδ hBound hB hC hEf hAmp
  obtain ⟨level, hLevel, Λ, hΛ, hPreassigned⟩ := hReady
  refine ⟨level, hLevel, Λ, hΛ, ?_⟩
  intro root hRoot horizon hHorizon scale hScale
  obtain ⟨J, events, hEvents, hChoice⟩ := hPreassigned root hRoot horizon hHorizon scale hScale
  exact ⟨J, events, hEvents, hChoice χ hχ hχc hχb⟩

#print axioms SolvesOn.exists_preassigned_annularPower_payment_or_registered_parent_for_cutoff

#print axioms SolvesOn.exists_preassigned_annularPower_payment_or_registered_parent

end NavierStokes
