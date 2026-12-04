import PeriodicRecurrentAnnularPrefixCap
import PeriodicRecordedAffineAnnularCutoffState
import PeriodicAffineCutoffMovingCoreCell

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes
namespace RecurrentBlockBandExit.RegeneratedRetest

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : NormedSpace ℝ (C³ →L[ℂ] C³) := NormedSpace.complexToReal
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4300000 in
/-- The original recurrent prefix supplies the projected state cap and
    the lower reset for the terminal annular adjoint on the same clock. -/
theorem exists_annularAffineAdjoint_lastLower_of_maskPrefix
    {T ν r s root B floor charge detector testConstant aboveTestConstant ledger payment : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {seeds : Finset WaveVector}
    {original : RecurrentBlockBandExit hu r s root B floor charge detector testConstant aboveTestConstant seeds}
    {regs : original.RegeneratedInputRegistries ledger payment} {basePoint : Space}
    {ret : RegeneratedRetest regs basePoint} {active : Finset FloorTaylorEvent} {terminal : ℝ}
    (hSeed : ret.SeedEnergyBound terminal) (hActive : active ⊆ ret.events) (hν : 0 ≤ ν)
    (hr : r ∈ Ico 0 T) (hs : s < T) (hTerminal : 0 ≤ terminal)
    (W : Submodule ℝ Packet) [W.HasOrthogonalProjection]
    {E ratio κ lower upper : ℝ} (hE : 0 ≤ E) (hκ : 0 < κ) (hlower : 0 < lower) (hupper : lower < upper)
    (χ : V → ℝ) (hχ : Continuous χ) (hχ₁ : ∀ y, |χ y| ≤ 1) (hχc : HasCompactSupport χ) :
    let cap := Real.sqrt 3 * (‖spatialTranspose‖ * E) * Real.sqrt (ratio * (3 * terminal / 4))
    let amp := 1 + ((‖complexAffineOperator‖ * ‖spatialTranspose‖) * E) ^ 2
    ∃ Λ ≥ (1 : ℝ), ∃ S > (0 : ℝ),
      ∀ {q : ℝ}, q ∈ Ioo r s →
        (∀ t ∈ Icc r q,
          root * (ret.localizedMaskEnergy active t + ν * ret.localizedMaskDissipation active t) ≤ terminal / 4) →
      ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) → (scale : ℝ) ≤ ratio * root →
      ∀ (origin : ℝ) (O : Finset WaveVector), O ⊆ seeds → (∀ n, -n ∈ O ↔ n ∈ O) →
      ∀ (center : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space),
        let a := normalizedTime scale origin r
        let b := normalizedTime scale origin q
        let J := Icc a b
        let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
        let state (t : ℝ) (y : V) := complexAffineVelocity (χ y • ((scale : ℝ)⁻¹ •
          spatialTranspose (F t).toContinuousLinearMap
            (periodicTerminalAnnularVelocity O (fun x => u (x, physicalTime scale origin t))
              (affinePosition (scale : ℝ) (center t) (F t) (chart y)))))
        ContinuousOn center J → ContinuousOn (fun t => (F t).toContinuousLinearMap) J →
        (∀ t ∈ J, LinearMap.det (F t).toLinearEquiv.toLinearMap = 1) →
        (∀ t ∈ J, ‖(F t).toContinuousLinearMap‖ ≤ E ∧ ‖(F t).symm.toContinuousLinearMap‖ ≤ E) →
        ∀ (Utop φ : Packet) (z : ℝ → Packet),
          (∀ᵐ y ∂(volume : Measure V), Utop y = state b y) →
          upper ≤ |⟪Utop, φ⟫_ℝ| →
          ContinuousOn z J → (∀ t ∈ J, L (z t) ∈ W) → ‖φ‖ ≤ 1 → L φ = φ → z b = φ →
          (∀ t ∈ J, ‖affineFramePacketDualMetric (F t) (z t)‖ ≤
            Real.exp (-κ * (b - t)) * ‖affineFramePacketDualMetric (F b) φ‖) →
        a < b ∧ physicalTime scale origin a = r ∧ physicalTime scale origin b = q ∧
        MapsTo (physicalTime scale origin) J (Icc r q) ∧
        ∃ U : ℝ → Packet,
          let value (t : ℝ) := ⟪U t, L (z t)⟫_ℝ
          ContinuousOn U J ∧
          (∀ t ∈ J, ∀ᵐ y ∂(volume : Measure V), U t y = state t y) ∧
          U b = Utop ∧ (∀ t ∈ J, ‖U t‖ ≤ cap ∧ ‖W.starProjection (U t)‖ ≤ cap) ∧
          |value a| < lower / 2 ∧ upper ≤ |value b| ∧
          (∀ t ∈ J, |value t| ≤ (cap * amp) * Real.exp (-κ * (b - t))) ∧
          (∫ t in a..b, ‖L (z t)‖ ^ 2) ≤ amp ^ 2 / (2 * κ) ∧
          ∃ t ∈ Ioo a b, physicalTime scale origin t ∈ Ioo r q ∧
            |value t| = lower ∧ (∀ v ∈ Ioc t b, lower < |value v|) ∧ b - t < S ∧
            q - physicalTime scale origin t < (scale : ℝ)⁻¹ ^ 2 * S := by
  intro cap amp
  have hCap : 0 ≤ cap := by dsimp only [cap]; positivity
  obtain ⟨Λ₀, hΛ₀, S, hS, hLower⟩ :=
    hu.exists_periodicTerminalAnnular_affineAdjoint_lastLower W hr hE hκ hlower hupper hCap χ hχ hχc
  obtain ⟨R, hR⟩ := hχc.exists_bound_of_continuousOn continuous_id.continuousOn
  let radius := max 0 R
  have hRadius : 0 ≤ radius := le_max_left _ _
  have hSupport : tsupport χ ⊆ Metric.closedBall (0 : V) radius := by
    intro y hy
    exact Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using (hR y hy).trans (le_max_right 0 R))
  let Λ := max Λ₀ (1 + 2 * (E * ‖chart.toContinuousLinearMap‖ * radius))
  refine ⟨Λ, hΛ₀.trans (le_max_left _ _), S, hS, ?_⟩
  intro q hq hPrefix scale hLarge hCompare origin O hSeedO hO center F a b J L state
    hcenter hF hdet hFrames Utop φ z hTop hReading hz hBand hφ hL hzb hDecay
  have hScale := zero_lt_one.trans_le (hΛ₀.trans ((le_max_left _ _).trans hLarge))
  have hFit : 2 * (E * ‖chart.toContinuousLinearMap‖ * radius) < (scale : ℝ) :=
    (lt_one_add _).trans_le ((le_max_right _ _).trans hLarge)
  have ha : physicalTime scale origin a = r := physicalTime_normalizedTime hScale.ne' origin r
  have hb : physicalTime scale origin b = q := physicalTime_normalizedTime hScale.ne' origin q
  have hab : a < b := by
    dsimp only [a, b, normalizedTime]
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right hq.1 _) (sq_pos_of_pos hScale)
  have hClock : MapsTo (physicalTime scale origin) J (Icc r q) := fun t ht =>
    ⟨ha.symm.trans_le (physicalTime_monotone scale origin ht.1),
      (physicalTime_monotone scale origin ht.2).trans_eq hb⟩
  have hClockT : MapsTo (physicalTime scale origin) J (Ico 0 T) := fun t ht =>
    ⟨hr.1.trans (hClock ht).1, (hClock ht).2.trans_lt (hq.2.trans hs)⟩
  have hCell := cutoff_support_fits_moving_centered_cells hScale hE hRadius hFit F center
    (fun t (ht : t ∈ J) => (hFrames t ht).1) χ hSupport
  obtain ⟨_, U, hU, hState⟩ :=
    hu.exists_periodicTerminalAnnular_cutoff_L2 hab.le scale O χ hχ hχc center F hClockT hcenter hF
  have hUtop : U b = Utop := by
    apply Lp.ext
    filter_upwards [hState b ⟨hab.le, le_rfl⟩, hTop] with y hy htop
    exact hy.trans htop.symm
  have hRead : upper ≤ |⟪U b, φ⟫_ℝ| := by rwa [hUtop]
  have hProj (t : ℝ) (ht : t ∈ J) : ‖U t‖ ≤ cap ∧ ‖W.starProjection (U t)‖ ≤ cap := by
    have hFrame : ‖spatialTranspose (F t).toContinuousLinearMap‖ ≤ ‖spatialTranspose‖ * E :=
      (spatialTranspose.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hFrames t ht).1 (norm_nonneg _))
    exact norm_and_starProjection_annularCutoff_le_of_maskPrefix hSeed hActive hν hTerminal
      (hClockT ht) (hClock ht).1 (hPrefix _ (hClock ht)) O hSeedO hO W hScale hCompare
      (center t) (fun i => center t i - 1 / 2) (F t) (hdet t ht) hFrame χ hχ hχ₁ (hCell t ht)
      (U t) (hState t ht)
  have hUa : ∀ᵐ y ∂(volume : Measure V), U a y = complexAffineVelocity (χ y • ((scale : ℝ)⁻¹ •
      spatialTranspose (F a).toContinuousLinearMap
        (periodicTerminalAnnularVelocity O (fun x => u (x, r))
          (affinePosition (scale : ℝ) (center a) (F a) (chart y))))) := by
    simpa only [ha] using hState a ⟨le_rfl, hab.le⟩
  obtain ⟨hSmall, hLargeEnd, hEnvelope, hAdjointEnergy, t, ht, hAt, hAfter, hWindow⟩ :=
    hLower scale ((le_max_left _ _).trans hLarge) O hab.le center F U z φ
      hFrames hUa hU hz hBand (fun t ht => (hProj t ht).2) hφ hL hzb hDecay hRead
  refine ⟨hab, ha, hb, hClock, U, hU, hState, hUtop, hProj, hSmall, hLargeEnd, hEnvelope, hAdjointEnergy,
    t, ht, ?_, hAt, hAfter, hWindow, ?_⟩
  · have hMono : StrictMono (physicalTime (scale : ℝ) origin) := by
      intro x y hxy
      simpa only [physicalTime, add_comm] using
        add_lt_add_right (mul_lt_mul_of_pos_left hxy (sq_pos_of_pos (inv_pos.mpr hScale))) origin
    exact ⟨ha.symm.trans_lt (hMono ht.1), (hMono ht.2).trans_eq hb⟩
  · calc
      _ = (scale : ℝ)⁻¹ ^ 2 * (b - t) := by rw [← hb]; unfold physicalTime; ring
      _ < _ := mul_lt_mul_of_pos_left hWindow (sq_pos_of_pos (inv_pos.mpr hScale))

#print axioms exists_annularAffineAdjoint_lastLower_of_maskPrefix

end RecurrentBlockBandExit.RegeneratedRetest
end NavierStokes
