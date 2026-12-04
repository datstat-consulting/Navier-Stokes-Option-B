import PeriodicRecurrentRegisteredPlateauPayment
import PeriodicRecordedAffineAnnularPowerQueue

open Filter MeasureTheory Set
open scoped Classical ContDiff InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize
local notation "MatrixMap" => (C³ →L[ℂ] C³)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

noncomputable local instance : NormedSpace ℝ MatrixMap := NormedSpace.complexToReal
local instance : IsScalarTower ℝ ℂ MatrixMap := IsScalarTower.restrictScalars ℝ ℂ MatrixMap
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 8500000 in
/-- The registered parent detector and its actual fixed-width annular
    balance yield a shell debit, a fixed high-source debit, or an
    earlier event in the preassigned parent registry. -/
theorem SolvesOn.exists_registered_plateau_payment_or_registered_parent
    {T ν r terminal Rseed lo hi loShell hiShell ratio R₀ E L frontier : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hr : r ∈ Ico 0 T) (hTerminal : 0 ≤ terminal)
    (hlo : 0 < lo) (hhi : hi < 768 * Rseed) (hLoShell : 0 < loShell) (hHiShell : 0 < hiShell)
    (hRatio : 0 < ratio) (hR₀ : 0 ≤ R₀) (hE : 0 ≤ E) (hL : 0 ≤ L) (hFrontier : 0 < frontier)
    (χ₀ : Space → ℝ) (hχ₀ : ContDiff ℝ ∞ χ₀) (hc : HasCompactSupport χ₀)
    (hχBound : ∀ x, χ₀ x ∈ Icc (0 : ℝ) 1) (hχOne : ∀ x, ‖x‖ ≤ 1 → χ₀ x = 1) :
    let Bcut := max 1 R₀
    let Ccut := 2 * Bcut
    ∃ Λroot ≥ (1 : ℝ), ∃ Λscale ≥ (1 : ℝ), ∃ payShell > (0 : ℝ), ∃ payHigh > (0 : ℝ),
    ∃ level > (0 : ℝ), ∃ parentCharge > (0 : ℝ),
    ∀ {s root : ℝ}, Λroot ≤ root → s < T →
    ∀ (scale : ℝˣ), Λscale ≤ (scale : ℝ) → root ≤ (scale : ℝ) → (scale : ℝ) ≤ ratio * root →
      R₀ * (scale : ℝ) ≤ hi * root →
    ∃ Jₛ : Finset OwnershipSpatialSourceIndex, ∃ events : Finset FloorTaylorEvent,
      (∀ x ∈ events, r < x.2 ∧ ∀ n ∈ ownershipInputClusterModes x.1,
        RecurrentBlockBandExit.heatInputFloor root ≤ frequencyMagnitude n) ∧
    ∀ {B floor charge detector testConstant aboveTestConstant ledger payment : ℝ}
      {seeds : Finset WaveVector}
      {original : RecurrentBlockBandExit hu r s root B floor charge detector testConstant aboveTestConstant seeds}
      {regs : original.RegeneratedInputRegistries ledger payment} {basePoint : Space}
      {ret : RecurrentBlockBandExit.RegeneratedRetest regs basePoint} {active : Finset FloorTaylorEvent},
      ret.SeedEnergyBound terminal → active ⊆ ret.events → recurrentAnnularSeedEnvelope Rseed root ⊆ seeds →
    ∀ {qPhys hit : ℝ}, qPhys ∈ Ioo r s → hit < T →
      (∀ t ∈ Icc r qPhys, root * (ret.localizedMaskEnergy active t + ν * ret.localizedMaskDissipation active t) ≤
        terminal / 4) →
    ∀ {ρ : ℝ}, lo * root ≤ ρ → ∀ (origin : ℝ) (O : Finset WaveVector), (∀ k, -k ∈ O ↔ k ∈ O) →
      (∀ n ∈ O, ρ ≤ frequencyMagnitude n ∧ frequencyMagnitude n ≤ R₀ * (scale : ℝ)) →
    ∀ (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space) (cell : Space),
      let a := normalizedTime scale origin r
      let b := normalizedTime scale origin qPhys
      let J := Icc a b
      let clock := physicalTime scale origin
      let M := (scale : ℝ) ^ (5 / 9 : ℝ)
      SolvesAffineChartOn (fun t => periodicLowFrequencyVelocity M (fun x => u (x, clock t)))
        ((scale : ℝ)⁻¹ ^ 2) center F J →
      (∀ t ∈ J, LinearMap.det (F t).toLinearEquiv.toLinearMap = 1) →
      (∀ t ∈ J, ‖(F t).toContinuousLinearMap‖ ≤ E ∧ ‖(F t).symm.toContinuousLinearMap‖ ≤ E) →
    ∀ (H : Finset GridPhase),
      (∀ z ∈ H, 0 ≤ z.1 ∧ loShell * (scale : ℝ) ≤ periodicDyadicScale z.1 ∧
        periodicDyadicScale z.1 ≤ hiShell * (scale : ℝ)) →
      (∀ z ∈ H, (scale : ℝ) * ‖periodicPacketGridPoint z.2.1 - torusPoint (center b)‖ ≤ L) →
      ownershipInputClusterModes (periodicConvectionGridOwnershipInputs H) ⊆ O →
      AffineStrictParentAtLevel hu r hit ((scale : ℝ) * frontier) (periodicConvectionGridOwnershipInputs H, qPhys) →
    ∃ q ∈ Ioo a b, clock q ∈ Ioo r qPhys ∧
      (payShell * (scale : ℝ)⁻¹ ≤ (dissipationMeasure T ν cell u (Ioc (clock q) qPhys)).toReal ∨
      ∃ t ∈ Ioo q b,
        payHigh ≤ (dissipationMeasure T ν cell u (Ioc (clock q) (clock t))).toReal ∨
        ∃ Q : Finset OwnershipInteractionPacketIndex,
          (∀ j ∈ Q, j.2 ∈ Jₛ ∧
            ownershipInputPacketAboveFloor (RecurrentBlockBandExit.heatInputFloor root) j.2.1) ∧
          parentCharge ≤ affineBundleChargeSq hu (clock q) (clock t) Q ∧
          ∃ second : Bool, ∃ P ⊆ Q,
            parentCharge / 2 ≤ affineBundleChargeSq hu (clock q) (clock t) P ∧
            ∃ x ∈ events, x.1 = P.image (fun j => if second then j.2.2 else j.2.1) ∧
              AffineStrictParentAtLevel hu r (clock t) level x ∧
              ∀ n ∈ ownershipInputClusterModes x.1,
                frequencyMagnitude n ≤ 4 * ((Ccut * Real.sqrt (scale : ℝ)) * (scale : ℝ))) := by
  intro Bcut Ccut
  have hAssemblyData := @SolvesOn.exists_registered_plateau_payment_or_ownedHighSource
    T ν r terminal Rseed lo hi loShell hiShell ratio R₀ E L frontier u₀ u p hu
    hν hu₀ hmean hr hTerminal hlo hhi hLoShell hHiShell hRatio hR₀ hE hL hFrontier χ₀ hχ₀ hc hχBound hχOne
  obtain ⟨W, hW, K, hK, _, _, _, ΛaRoot, hΛaRoot, Λa, hΛa, d, hd, payShell, hPayShell,
    bound, hBound, hAssembly⟩ := hAssemblyData
  let Z := 1 + ((‖complexAffineOperator‖ * ‖spatialTranspose‖) * E) ^ 2
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hBcut : 1 ≤ Bcut := le_max_left _ _
  have hBpos : 0 < Bcut := zero_lt_one.trans_le hBcut
  have hCpos : 0 < Ccut := by dsimp only [Ccut]; positivity
  have hQueueData := @SolvesOn.exists_preassigned_annularPower_payment_or_registered_parent_for_cutoff
    K hK T ν r d bound Bcut Ccut E Z u₀ u p hu hν hmean hr hd hBound hBcut le_rfl hE hZ
  obtain ⟨level, hLevel, Λq, _, hQueue⟩ := hQueueData
  let K₁ := Real.sqrt ((5 * Bcut) ^ 3) * (1 + (Real.sqrt 3 * (E * ‖complexPacketRealVelocity‖)) * Z)
  have hK₁ : 0 < K₁ := by dsimp only [K₁]; positivity
  let payHigh := ν * d * Ccut ^ 2 / (72 * Bcut * K₁)
  have hPayHigh : 0 < payHigh := by dsimp only [payHigh]; positivity
  let parentCharge := ((d / 2) / (2 * bound)) ^ 2
  have hParentCharge : 0 < parentCharge := by dsimp only [parentCharge]; positivity
  let Λroot := max ΛaRoot Λq
  refine ⟨Λroot, hΛaRoot.trans (le_max_left _ _), Λa, hΛa,
    payShell, hPayShell, payHigh, hPayHigh, level, hLevel, parentCharge, hParentCharge, ?_⟩
  intro s root hRoot hs scale hScaleA hRootScale hCompare hCap
  let x : ℝ := scale
  have hRootQ : Λq ≤ root := (le_max_right _ _).trans hRoot
  have hRootA : ΛaRoot ≤ root := (le_max_left _ _).trans hRoot
  have hScale₁ : 1 ≤ x := hΛa.trans hScaleA
  have hx : 0 < x := zero_lt_one.trans_le hScale₁
  obtain ⟨Jₛ, events, hEvents, hTake⟩ := hQueue root hRootQ s hs scale hScale₁
  refine ⟨Jₛ, events, hEvents, ?_⟩
  intro B floor charge detector testConstant aboveTestConstant ledger payment seeds original regs basePoint
    ret active hSeed hActive hBorn qPhys hit hHit hHitT hPrefix ρ hρ origin O hO hOBand
    F center cell a b J clock M hChart hDet hFrame H hH hCenters hInput hEvent
  have hTakeAssembly := hAssembly (ret := ret) (active := active) hSeed hActive hs hBorn hRootA
    hHit hHitT hPrefix scale hScaleA hCompare hCap hρ origin O hO hOBand F center cell
    hChart hDet hFrame H hH hCenters hInput hEvent
  obtain ⟨hCell, q, hq, hqPhys, hCharge⟩ := hTakeAssembly
  refine ⟨q, hq, hqPhys, ?_⟩
  rcases hCharge with hShell | ⟨z, Ψ, hBand, hΨ, hRep, g, hG, _, g₀, hg, hBundle⟩
  · exact Or.inl hShell
  right
  have hM₁ : 1 ≤ M := Real.one_le_rpow hScale₁ (by norm_num)
  have hMscale : M ≤ x :=
    (Real.rpow_le_rpow_of_exponent_le hScale₁ (by norm_num : (5 / 9 : ℝ) ≤ 1)).trans_eq (Real.rpow_one x)
  have hMfloor : 4 * RecurrentBlockBandExit.heatInputFloor root < M := by
    have hSq := Real.sqrt_le_sqrt hRootScale
    have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
    have hpow : Real.sqrt x ≤ M := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hScale₁ (by norm_num)
    apply lt_of_lt_of_le _ hpow
    dsimp only [RecurrentBlockBandExit.heatInputFloor]
    nlinarith only [hSq, hsx]
  have hab : a < b := hq.1.trans hq.2
  have ha : clock a = r := physicalTime_normalizedTime hx.ne' origin r
  have hb : clock b = qPhys := physicalTime_normalizedTime hx.ne' origin qPhys
  have hTime : MapsTo clock J (Ico 0 T) := fun t ht =>
    ⟨hr.1.trans (ha.symm.trans_le (physicalTime_monotone scale origin ht.1)),
      ((physicalTime_monotone scale origin ht.2).trans_eq hb).trans_lt (hHit.2.trans hs)⟩
  have hSub : Icc q b ⊆ J := Icc_subset_Icc_left hq.1.le
  have hTime' : MapsTo clock (Icc q b) (Icc r s) := fun t ht =>
    ⟨hqPhys.1.le.trans (physicalTime_monotone scale origin ht.1),
      ((physicalTime_monotone scale origin ht.2).trans_eq hb).trans hHit.2.le⟩
  have hReg := @SolvesOn.periodicLowFrequencyChart_frame_regularity T ν origin M a b u₀ u p
    hu hν.le hM₁ hab.le scale center F hTime hChart
  have hCenter : ContinuousOn center J := fun t ht => (hChart t ht).1.continuousWithinAt
  have hO₀ : (0 : WaveVector) ∉ O := by
    intro hzero
    have hRootPos : 0 < root := zero_lt_one.trans_le (hΛaRoot.trans hRootA)
    have hPos := ((mul_pos hlo hRootPos).trans_le hρ).trans_le (hOBand 0 hzero).1
    simp [frequencyMagnitude, waveLengthSq] at hPos
  let χ := scaledCutoff (x / W) χ₀
  let Lχ : Space →L[ℝ] Space := (x / W)⁻¹ • ContinuousLinearMap.id ℝ Space
  have hχ₀C₁ : ContDiff ℝ 1 χ₀ := hχ₀.of_le (by simp)
  have hχ : ContDiff ℝ 1 χ := hχ₀C₁.comp Lχ.contDiff
  have hχc : HasCompactSupport χ :=
    hasCompactSupport_scaledCutoff hc (div_pos hx (zero_lt_one.trans_le hW))
  have hχ₁ (y : Space) : |χ y| ≤ 1 :=
    (abs_of_nonneg (hχBound (Lχ y)).1).trans_le (hχBound (Lχ y)).2
  let corner (t : ℝ) : Space := fun i => center t i - 1 / 2
  exact hTake χ hχ hχc hχ₁ (origin := origin) (q := q) (b := b) (M := M)
    hMfloor hMscale hTime' O hO₀
    (fun n hn => (hOBand n hn).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hx.le))
    F center corner cell (hReg.2.1.mono hSub) (hCenter.mono hSub)
    (fun t ht => (hFrame t (hSub ht)).1) (fun t ht => hDet t (hSub ht))
    (fun t ht => hCell t (hSub ht)) z Ψ (fun t ht => (hBand t (hSub ht)).1)
    (hΨ.mono fun _ ht => ⟨ht.1, hSub ht.2⟩) (fun t ht => hRep t (hSub ht))
    (fun t ht => (hBand t (hSub ht)).2) _ g g₀ hG hg (fun t ht => hBundle t (hSub ht))

#print axioms SolvesOn.exists_registered_plateau_payment_or_registered_parent

end NavierStokes
