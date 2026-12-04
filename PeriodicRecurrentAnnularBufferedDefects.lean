import PeriodicAnnularCutoffOffBand
import PeriodicRecurrentAnnularPrefixCap
import PeriodicRecordedAffineAnnularLerayDefectBound
import PeriodicAffineOwnedReceiverCaps
import AffineEuclideanFrameBound

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace

namespace NavierStokes
namespace RecurrentBlockBandExit.RegeneratedRetest

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : NormedSpace ℝ (C³ →L[ℂ] C³) := NormedSpace.complexToReal

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4300000 in
/-- The exact retained periodic annulus on a seeded prefix supplies both
    defects of the cutoff state in the buffered Euclidean adjoint band.
    The same normalized physical seed energy bounds both defects. -/
theorem exists_bufferedAnnularCutoff_defect_caps_of_maskPrefix
    {T ν terminal : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    (hν : 0 ≤ ν) (hTerminal : 0 ≤ terminal)
    {K : Set V} (hK : IsCompact K) {rad d W Ohi E ratio : ℝ}
    (hRad : 0 < rad) (hKrad : ∀ ξ ∈ K, rad ≤ ‖ξ‖) (hd : 0 < d)
    (hW : 0 < W) (hOhi : 1 ≤ Ohi) (hE : 0 ≤ E) (hRatio : 0 ≤ ratio)
    {χ₀ : Space → ℝ} (hχ₀ : ContDiff ℝ ∞ χ₀) (hχ₀c : HasCompactSupport χ₀) :
    ∃ Co ≥ (0 : ℝ), ∃ Cl ≥ (0 : ℝ),
    ∀ {r s root B floor charge detector testConstant aboveTestConstant ledger payment : ℝ}
    {seeds : Finset WaveVector}
    {original : RecurrentBlockBandExit hu r s root B floor charge detector testConstant aboveTestConstant seeds}
    {regs : original.RegeneratedInputRegistries ledger payment} {basePoint : Space}
    {ret : RegeneratedRetest regs basePoint} {active : Finset FloorTaylorEvent},
    ret.SeedEnergyBound terminal → active ⊆ ret.events → 0 ≤ r → s < T →
    ∀ {q : ℝ}, q ∈ Ioo r s →
    (∀ t ∈ Icc r q, root * (ret.localizedMaskEnergy active t + ν * ret.localizedMaskDissipation active t) ≤ terminal / 4) →
    ∀ {scale : ℝ}, 1 ≤ scale → scale ≤ ratio * root →
    ∀ (O : Finset WaveVector), O ⊆ seeds → (0 : WaveVector) ∉ O → (∀ n, -n ∈ O ↔ n ∈ O) →
    (∀ k ∈ O, frequencyMagnitude k ≤ Ohi * scale) →
    ∀ {J : Set ℝ} (clock : ℝ → ℝ), MapsTo clock J (Icc r q) →
    ∀ (F : ℝ → Space ≃L[ℝ] Space) (center corner : ℝ → Space),
    (∀ t ∈ J, ‖(F t).toContinuousLinearMap‖ ≤ E ∧ ‖(F t).symm.toContinuousLinearMap‖ ≤ E) →
    (∀ t ∈ J, LinearMap.det (F t).toLinearEquiv.toLinearMap = 1) →
    (∀ t ∈ J, ∀ k ∈ O, ∀ ξ ∉ K, d ≤ ‖ξ -
      (periodicAffineEuclideanLinearPart scale (F t)).adjoint (euclideanWaveVector k)‖) →
    let χ := scaledCutoff (scale / W) χ₀
    (∀ t ∈ J, tsupport χ ⊆ affinePosition scale (center t) (F t) ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner t i) (corner t i + 1)}) →
    ∀ (U : ℝ → Packet),
    (∀ t ∈ J, ∀ᵐ y ∂(volume : Measure V), U t y = complexAffineVelocity (χ (chart y) • (scale⁻¹ •
      spatialTranspose (F t).toContinuousLinearMap
        (periodicTerminalAnnularVelocity O (fun x => u (x, clock t))
          (affinePosition scale (center t) (F t) (chart y)))))) →
    letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    ∀ t ∈ J, ‖U t - P (U t)‖ ≤ Co * scale ^ (-(3 / 2 : ℝ)) ∧
      ‖P (U t) - affinePhysicalLeray (affineFrameInverseTranspose (F t)) (P (U t))‖ ≤ Cl * scale ^ (-(1 : ℝ)) := by
  let D := Real.sqrt (ratio * (3 * terminal / 4))
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  obtain ⟨Co, hCo, hOff⟩ := exists_norm_periodicTerminalAnnular_cutoff_offBand_le hχ₀ hχ₀c hW hOhi hE hD hd
  obtain ⟨R, hR⟩ := hχ₀c.exists_bound_of_continuousOn
    (hχ₀.continuous_fderiv (by simp)).continuousOn
  let J₀ := max 0 R
  have hJ₀ : 0 ≤ J₀ := le_max_left _ _
  have hJet (x : Space) : ‖fderiv ℝ χ₀ x‖ ≤ J₀ := by
    by_cases hx : x ∈ tsupport χ₀
    · exact (hR x hx).trans (le_max_right _ _)
    · rw [fderiv_of_notMem_tsupport ℝ hx, norm_zero]
      exact hJ₀
  let L := ‖complexAffineOperator‖ * ‖spatialTranspose‖ * E
  let Cl := (L ^ 2 / ((2 * Real.pi) * rad)) * ((W * J₀) * E * D)
  refine ⟨Co, hCo, Cl, by dsimp only [Cl, L]; positivity, ?_⟩
  intro r s root B floor charge detector testConstant aboveTestConstant ledger payment seeds original regs basePoint ret active
    hSeed hActive hr hs q hq hPrefix scale hscale hCompare O hSeedO hzero hO hOCap J clock hClock
    F center corner hFrame hDet hGap χ hCell U hU
  letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P t ht
  have ha : 0 < scale := zero_lt_one.trans_le hscale
  have hRadius : 0 < scale / W := div_pos ha hW
  have hPhys : clock t ∈ Ico 0 T := ⟨hr.trans (hClock ht).1, ((hClock ht).2.trans_lt hq.2).trans hs⟩
  let v := fun x => u (x, clock t)
  let vO := periodicTerminalAnnularVelocity O v
  have hv : SmoothPeriodicSolenoidal v := hu.smoothPeriodicSolenoidal_slice hPhys
  have hNormalized : scale * cellEnergy (corner t) vO ≤ ratio * (3 * terminal / 4) := by
    calc
      _ ≤ (ratio * root) * cellEnergy (corner t) vO := mul_le_mul_of_nonneg_right hCompare (cellEnergy_nonneg _ _)
      _ = ratio * (root * cellEnergy (corner t) vO) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (annularCellEnergy_le_of_maskPrefix hSeed hActive hν hPhys
        (hClock ht).1 (hPrefix _ (hClock ht)) O hSeedO hO (corner t)) hRatio
  have hEnergy : scale * ∑ k ∈ O, velocityModeEnergy v k ≤ D ^ 2 := by
    rw [show D ^ 2 = ratio * (3 * terminal / 4) from Real.sq_sqrt (by positivity),
      ← cellEnergy_periodicTerminalAnnularVelocity_eq_sum_modeEnergy hv (corner t) O hO]
    exact hNormalized
  have hOff' := hOff hscale hv O hzero hO hOCap hEnergy (F t) (hFrame t ht).1
    (center t) hK (hGap t ht) (U t) (hU t ht)
  refine ⟨hOff', ?_⟩
  let χV : V → ℝ := fun y => χ (chart y)
  let Q : Space →L[ℝ] Space := (scale / W)⁻¹ • ContinuousLinearMap.id ℝ Space
  have hχ : ContDiff ℝ ∞ χ := hχ₀.comp Q.contDiff
  have hc : HasCompactSupport χ := hasCompactSupport_scaledCutoff hχ₀c hRadius
  have hDerComp : χV ∘ chart.symm = χ := by
    funext x
    simp only [χV, Function.comp_apply, chart.apply_symm_apply]
  have hDeriv (x : Space) : ‖fderiv ℝ (χV ∘ chart.symm) x‖ ≤ (W * J₀) / scale := by
    rw [hDerComp]
    refine (norm_fderiv_scaledCutoff_le (hχ₀.differentiable (by simp)) hJ₀ hJet hRadius x).trans_eq ?_
    field_simp [ha.ne', hW.ne']
  have hLeray := norm_bandProjection_sub_affinePhysicalLeray_le_periodicTerminalAnnular_cutoff
    hK.isClosed.measurableSet hRad hKrad hv O ha (center t) (corner t) (F t) (hDet t ht)
    χV (hχ.comp chart.toContinuousLinearMap.contDiff) (hc.comp_homeomorph chart.toHomeomorph)
    (div_nonneg (mul_nonneg hW.le hJ₀) ha.le) hDeriv (by rw [hDerComp]; exact hCell t ht) (U t) (hU t ht)
  have hFrameInv : ‖(affineFrameInverseTranspose (F t)).symm.toContinuousLinearMap‖ ≤ L := by
    exact (norm_affineFrameInverseTranspose_symm_le (F t)).trans
      (mul_le_mul_of_nonneg_left (hFrame t ht).1 (by positivity))
  have hD' : Real.sqrt (scale * cellEnergy (corner t) vO) ≤ D := Real.sqrt_le_sqrt hNormalized
  let Qd := ((W * J₀) / scale : ℝ)
  let c := (2 * Real.pi) * rad
  let N := ‖(affineFrameInverseTranspose (F t)).symm.toContinuousLinearMap‖
  let X := Real.sqrt (scale * cellEnergy (corner t) vO)
  have hQd : 0 ≤ Qd := by dsimp only [Qd]; positivity
  have hInv : N ^ 2 / c ≤ L ^ 2 / c := div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hFrameInv 2) (by dsimp only [c]; positivity)
  have hState : (Qd * ‖(F t).symm.toContinuousLinearMap‖) * X ≤ (Qd * E) * D :=
    mul_le_mul (mul_le_mul_of_nonneg_left (hFrame t ht).2 hQd) hD' (Real.sqrt_nonneg _) (mul_nonneg hQd hE)
  have hBound : (N ^ 2 / c) * ((Qd * ‖(F t).symm.toContinuousLinearMap‖) * X) ≤ (L ^ 2 / c) * ((Qd * E) * D) :=
    mul_le_mul hInv hState (by dsimp only [X]; positivity) (by dsimp only [c]; positivity)
  have hRate : (L ^ 2 / c) * ((Qd * E) * D) = Cl * scale ^ (-(1 : ℝ)) := by
    rw [Real.rpow_neg_one]
    dsimp only [Cl, c, Qd]
    ring
  exact hLeray.trans (hBound.trans_eq hRate)

#print axioms exists_bufferedAnnularCutoff_defect_caps_of_maskPrefix

end RecurrentBlockBandExit.RegeneratedRetest
end NavierStokes
