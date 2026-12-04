import PeriodicRecurrentRegeneratedRetest
import PeriodicRecordedAffineAnnularEnergyCapAlternative
import PeriodicRecordedAffineAnnularLowWorkBound

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes
namespace RecurrentBlockBandExit.RegeneratedRetest

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Packet" => Lp (EuclideanSpace ℂ (Fin 3)) 2 (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

variable {T ν r s root B floor charge detector testConstant aboveTestConstant ledger payment : ℝ}
variable {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
variable {seeds : Finset WaveVector}
variable {original : RecurrentBlockBandExit hu r s root B floor charge detector testConstant aboveTestConstant seeds}
variable {regs : original.RegeneratedInputRegistries ledger payment} {basePoint : Space}
variable {ret : RegeneratedRetest regs basePoint} {active : Finset FloorTaylorEvent} {terminal : ℝ}

/-- The signed prefix estimate bounds the physical energy of any
    symmetric subset of the seeds in the same retest. -/
theorem annularCellEnergy_le_of_maskPrefix
    (hSeed : ret.SeedEnergyBound terminal) (hActive : active ⊆ ret.events) (hν : 0 ≤ ν)
    {t : ℝ} (ht : t ∈ Ico 0 T) (hrt : r ≤ t)
    (hPrefix : root * (ret.localizedMaskEnergy active t + ν * ret.localizedMaskDissipation active t) ≤ terminal / 4)
    (O : Finset WaveVector) (hSeedO : O ⊆ seeds) (hO : ∀ n, -n ∈ O ↔ n ∈ O) (corner : Space) :
    root * cellEnergy corner (periodicTerminalAnnularVelocity O (fun x => u (x, t))) ≤ 3 * terminal / 4 := by
  have hRoot : 0 ≤ root := zero_le_one.trans original.scale_ge_one
  have hMaskNonneg (z : PeriodicFramePhase) : 0 ≤ ret.mask active z :=
    (periodicPairedSoftUnionMask_bounds ret.shells (ret.hull active) ret.collar
      (L := ret.width) ret.amplitude_nonneg z).1
  have hDiss : 0 ≤ ret.localizedMaskDissipation active t :=
    intervalIntegral.integral_nonneg_of_forall hrt fun v =>
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        periodicDyadicAmbientAntiWick_derivative_quadratic_nonneg (ret.mask active) (ret.mask_measurable active)
          (ret.mask_bound active) hMaskNonneg ret.localizedModes j
          (periodicModeSynthesis ret.localizedModes (fun n => velocityFourierCoeff (fun x => u (x, v)) n i))
  have hEnergy : root * ret.localizedMaskEnergy active t ≤ terminal / 4 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hν hDiss)) hRoot).trans hPrefix
  rw [cellEnergy_periodicTerminalAnnularVelocity_eq_sum_modeEnergy (hu.smoothPeriodicSolenoidal_slice ht) corner O hO]
  calc
    _ ≤ root * ∑ n ∈ seeds, velocityModeEnergy (fun x => u (x, t)) n :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hSeedO fun k _ _ => velocityModeEnergy_nonneg _ k) hRoot
    _ ≤ 2 * (root * ret.localizedMaskEnergy active t) + terminal / 4 := hSeed active hActive t ht
    _ ≤ _ := by linarith only [hEnergy]

/-- The annular cap holds throughout the actual selected first total-work
    prefix, with its signed crossing and all individual-cell chronology. -/
theorem HasTotalWorkCrossing.exists_annularPrefixCap
    {S : Finset FloorTaylorEvent → Finset ℕ} {hS : ∀ A, S A ⊆ Finset.range ret.cutoff}
    (hCross : ret.HasTotalWorkCrossing S hS active terminal) (hSeed : ret.SeedEnergyBound terminal)
    (hActive : active ⊆ ret.events) (hν : 0 ≤ ν) (hr : 0 ≤ r) (hs : s < T)
    (O : Finset WaveVector) (hSeedO : O ⊆ seeds) (hO : ∀ n, -n ∈ O ↔ n ∈ O) :
    ∃ q ∈ Ioo r s,
      ret.totalWork S hS active q = terminal / 32 ∧
      (∀ t ∈ Ico r q, ret.totalWork S hS active t < terminal / 32) ∧
      (∀ t ∈ Icc r q,
        root * (ret.localizedMaskEnergy active t + ν * ret.localizedMaskDissipation active t) ≤ terminal / 4) ∧
      (∀ i ∈ ret.cells, ∀ t, ret.FirstCrossing S hS active i t → t < q) ∧
      ∀ t ∈ Icc r q, ∀ corner : Space,
        root * cellEnergy corner (periodicTerminalAnnularVelocity O (fun x => u (x, t))) ≤ 3 * terminal / 4 := by
  obtain ⟨_, q, hq, hHit, hFirst, hPrefix, hCells⟩ := hCross
  refine ⟨q, hq, hHit, hFirst, hPrefix, hCells, ?_⟩
  intro t ht corner
  exact annularCellEnergy_le_of_maskPrefix hSeed hActive hν
    ⟨hr.trans ht.1, ht.2.trans_lt (hq.2.trans hs)⟩ ht.1 (hPrefix t ht) O hSeedO hO corner

/-- Retain the final strain register and read the annular energy on that
    register's own total-work prefix. -/
theorem StrainRetestHistory.exists_final_annularPrefixCap
    {S : Finset FloorTaylorEvent → Finset ℕ} {hS : ∀ A, S A ⊆ Finset.range ret.cutoff}
    {initial : Finset FloorTaylorEvent} {hit : ℝ → Prop} {source : ℝ → FloorTaylorEvent → Prop}
    (hStrain : ret.StrainRetestHistory S hS initial hit source terminal)
    (hSeed : ret.SeedEnergyBound terminal) (hν : 0 ≤ ν) (hr : 0 ≤ r) (hs : s < T)
    (O : Finset WaveVector) (hSeedO : O ⊆ seeds) (hO : ∀ n, -n ∈ O ↔ n ∈ O) :
    ∃ history : List (Finset FloorTaylorEvent),
      let final := (initial :: history).getLast (by simp)
      (initial :: history).IsChain (ret.InsertsWithStrain S hS hit source) ∧
      final ⊆ ret.events ∧ StrainRecordsCover r hit source final ∧
      ret.SourceEventResolved S hS final terminal ∧ ret.HasChargedSourceFloorSplit S hS final terminal ∧
      ∃ q ∈ Ioo r s,
        ret.totalWork S hS final q = terminal / 32 ∧
        (∀ t ∈ Ico r q, ret.totalWork S hS final t < terminal / 32) ∧
        (∀ t ∈ Icc r q,
          root * (ret.localizedMaskEnergy final t + ν * ret.localizedMaskDissipation final t) ≤ terminal / 4) ∧
        (∀ i ∈ ret.cells, ∀ t, ret.FirstCrossing S hS final i t → t < q) ∧
        ∀ t ∈ Icc r q, ∀ corner : Space,
          root * cellEnergy corner (periodicTerminalAnnularVelocity O (fun x => u (x, t))) ≤ 3 * terminal / 4 := by
  obtain ⟨history, hChain, hValid, _, hCover, hCross, _, hResolved, hSplit, _⟩ := hStrain
  let final := (initial :: history).getLast (by simp)
  have hActive : final ⊆ ret.events := (hValid final (List.getLast_mem (by simp))).2
  exact ⟨history, hChain, hActive, hCover, hResolved, hSplit,
    hCross.exists_annularPrefixCap hSeed hActive hν hr hs O hSeedO hO⟩

/-- The cutoff one-form and its orthogonal projection both have a norm
    bound on the same signed prefix, in a comparable affine scale. -/
theorem norm_and_starProjection_annularCutoff_le_of_maskPrefix
    (hSeed : ret.SeedEnergyBound terminal) (hActive : active ⊆ ret.events) (hν : 0 ≤ ν)
    (hTerminal : 0 ≤ terminal) {t : ℝ} (ht : t ∈ Ico 0 T) (hrt : r ≤ t)
    (hPrefix : root * (ret.localizedMaskEnergy active t + ν * ret.localizedMaskDissipation active t) ≤ terminal / 4)
    (O : Finset WaveVector) (hSeedO : O ⊆ seeds) (hO : ∀ n, -n ∈ O ↔ n ∈ O)
    (W : Submodule ℝ Packet) [W.HasOrthogonalProjection]
    {scale ratio C : ℝ} (hScale : 0 < scale) (hCompare : scale ≤ ratio * root)
    (center corner : Space) (F : Space ≃L[ℝ] Space) (hdet : LinearMap.det F.toLinearEquiv.toLinearMap = 1)
    (hF : ‖spatialTranspose F.toContinuousLinearMap‖ ≤ C)
    (χ : V → ℝ) (hχ : Continuous χ) (hχ₁ : ∀ y, |χ y| ≤ 1)
    (hCell : tsupport (fun y : Space => χ (chart.symm y)) ⊆ affinePosition scale center F ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)}) (U : Packet)
    (hU : ∀ᵐ y ∂(volume : Measure V), U y = complexAffineVelocity (χ y • (scale⁻¹ •
      spatialTranspose F.toContinuousLinearMap
        (periodicTerminalAnnularVelocity O (fun x => u (x, t)) (affinePosition scale center F (chart y)))))) :
    let cap := Real.sqrt 3 * C * Real.sqrt (ratio * (3 * terminal / 4))
    ‖U‖ ≤ cap ∧ ‖W.starProjection U‖ ≤ cap := by
  intro cap
  let w := periodicTerminalAnnularVelocity O (fun x => u (x, t))
  have hRatio : 0 ≤ ratio :=
    (pos_of_mul_pos_left (hScale.trans_le hCompare) (zero_le_one.trans original.scale_ge_one)).le
  have hC : 0 ≤ C := (norm_nonneg _).trans hF
  have hEnergy : scale * cellEnergy corner w ≤ ratio * (3 * terminal / 4) := by
    calc
      _ ≤ (ratio * root) * cellEnergy corner w := mul_le_mul_of_nonneg_right hCompare (cellEnergy_nonneg _ _)
      _ = ratio * (root * cellEnergy corner w) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (annularCellEnergy_le_of_maskPrefix hSeed hActive hν ht hrt hPrefix O hSeedO hO corner) hRatio
  have hNorm := norm_sq_recordedAffine_cutoffSlice_le_cellEnergy hScale center corner F hdet hF
    w (smooth_periodicTerminalAnnularVelocity O _).continuous χ hχ hχ₁ hCell U hU
  have hCap : ‖U‖ ≤ cap := by
    apply (sq_le_sq₀ (norm_nonneg _) (by dsimp only [cap]; positivity)).mp
    refine (hNorm.trans (mul_le_mul_of_nonneg_left hEnergy (by positivity))).trans_eq ?_
    dsimp only [cap]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sq_sqrt (by positivity), mul_assoc]
  exact ⟨hCap, (W.norm_starProjection_apply_le U).trans hCap⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3600000 in
/-- The enlarged annulus in the low projection commutator reads its energy
    from the same signed prefix as the original detector. -/
theorem abs_annularLowCommutator_work_le_of_maskPrefix
    (hSeed : ret.SeedEnergyBound terminal) (hActive : active ⊆ ret.events) (hν : 0 ≤ ν)
    (hr : r ∈ Ico 0 T) (hs : s < T) (hTerminal : 0 ≤ terminal)
    {q : ℝ} (hq : q ∈ Ioo r s)
    (hPrefix : ∀ t ∈ Icc r q,
      root * (ret.localizedMaskEnergy active t + ν * ret.localizedMaskDissipation active t) ≤ terminal / 4)
    {a b origin scale ratio ρ R₀ Q : ℝ} (hab : a ≤ b) (hscale : 1 ≤ scale)
    (hCompare : scale ≤ ratio * root) (hρ : scale ^ (5 / 9 : ℝ) < ρ) (hR : 0 ≤ R₀) (hQ : 0 ≤ Q)
    (O : Finset WaveVector) (hO : ∀ n, -n ∈ O ↔ n ∈ O)
    (hBand : ∀ n ∈ O, ρ ≤ frequencyMagnitude n ∧ frequencyMagnitude n ≤ R₀ * scale)
    (e : ℝ → Space ≃L[ℝ] Space) (center corner : ℝ → Space) (θ : ℝ → Space → Space)
    (hTime : MapsTo (physicalTime scale origin) (Icc a b) (Icc r q))
    (hdet : ∀ t ∈ Icc a b, LinearMap.det (e t).toLinearEquiv.toLinearMap = 1)
    (hθ : ∀ t ∈ Icc a b, Continuous (θ t)) (hθc : ∀ t ∈ Icc a b, HasCompactSupport (θ t))
    (hCell : ∀ t ∈ Icc a b, tsupport (θ t) ⊆ affinePosition scale (center t) (e t) ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner t i) (corner t i + 1)})
    (hReceiver : ∀ t ∈ Icc a b, (∑ i : Fin 3, ∫ y, |e t (θ t y) i| ^ 2) ≤ Q ^ 2) :
    let M := scale ^ (5 / 9 : ℝ)
    let D := (annularCutoffModes (R₀ * scale + M)).filter (fun n => ρ - M ≤ frequencyMagnitude n)
    let A := Real.sqrt (ratio * (3 * terminal / 4))
    let w (t : ℝ) (x : Space) := u (x, physicalTime scale origin t)
    let B (t : ℝ) := scale⁻¹ • (e t).toContinuousLinearMap
    let lowError (t : ℝ) := periodicTerminalAnnularLowCommutator O (periodicLowFrequencyVelocity M (w t)) (w t)
    D ⊆ seeds →
    |∫ t in a..b, ∫ y, dotVelocity (θ t y)
      (spatialTranspose (B t) (scale⁻¹ ^ 2 • lowError t (B t y + center t)))| ≤
      (6 * (R₀ + 1) * Real.sqrt ((5 : ℝ) ^ 3 * cellEnergy 0 u₀) * Q * A) *
        scale ^ (-(1 / 6) : ℝ) * (b - a) := by
  classical
  intro M D A w B lowError hD
  have hRoot : 0 ≤ root := zero_le_one.trans original.scale_ge_one
  have hRatio : 0 ≤ ratio :=
    (pos_of_mul_pos_left ((zero_lt_one.trans_le hscale).trans_le hCompare) hRoot).le
  have hTimeT : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T) := fun _ ht =>
    ⟨hr.1.trans (hTime ht).1, (hTime ht).2.trans_lt (hq.2.trans hs)⟩
  have hDSymm (n : WaveVector) : -n ∈ D ↔ n ∈ D := by
    simp only [D, Finset.mem_filter, mem_annularCutoffModes, neg_ne_zero, frequencyMagnitude_neg]
  have hCap (t : ℝ) (ht : t ∈ Icc a b) :
      scale * ∑ n ∈ D, velocityModeEnergy (w t) n ≤ A ^ 2 := by
    have hPhysical := annularCellEnergy_le_of_maskPrefix hSeed hActive hν (hTimeT ht) (hTime ht).1
      (hPrefix _ (hTime ht)) D hD hDSymm (corner t)
    rw [cellEnergy_periodicTerminalAnnularVelocity_eq_sum_modeEnergy
      (hu.smoothPeriodicSolenoidal_slice (hTimeT ht)) (corner t) D hDSymm] at hPhysical
    calc
      _ ≤ (ratio * root) * ∑ n ∈ D, velocityModeEnergy (w t) n :=
        mul_le_mul_of_nonneg_right hCompare (Finset.sum_nonneg fun n _ => velocityModeEnergy_nonneg _ n)
      _ = ratio * (root * ∑ n ∈ D, velocityModeEnergy (w t) n) := mul_assoc _ _ _
      _ ≤ ratio * (3 * terminal / 4) := mul_le_mul_of_nonneg_left hPhysical hRatio
      _ = A ^ 2 := (Real.sq_sqrt (by positivity)).symm
  rw [show (-(1 / 6) : ℝ) = (5 / 9) * (3 / 2) - 1 by norm_num]
  exact hu.abs_intervalIntegral_periodicTerminalAnnularLowCommutator_le_of_energyCap_power
    hν hab hscale (by norm_num) (by norm_num) hρ hR hQ (Real.sqrt_nonneg _) O hO hBand e center corner θ
    hTimeT hdet hθ hθc hCell hReceiver hCap

#print axioms annularCellEnergy_le_of_maskPrefix
#print axioms HasTotalWorkCrossing.exists_annularPrefixCap
#print axioms StrainRetestHistory.exists_final_annularPrefixCap
#print axioms norm_and_starProjection_annularCutoff_le_of_maskPrefix
#print axioms abs_annularLowCommutator_work_le_of_maskPrefix

end RecurrentBlockBandExit.RegeneratedRetest
end NavierStokes
