import PeriodicCoreStopping
import AnnularRecurrentRegistry
import PeriodicRecordedAffineAnnularEnergyCapAlternative
import PeriodicRecordedAffineAnnularCutoffState

open Filter MeasureTheory Set
open scoped Topology

namespace NavierStokes

/-- Fix the whole frequency envelope of a child before choosing its first hit. -/
noncomputable def guardedAnnularModes (ρ R : ℝ) (j : ℤ) : Finset WaveVector :=
  (annularCutoffModes (R * periodicDyadicScale j)).filter fun k =>
    ρ * periodicDyadicScale j ≤ frequencyMagnitude k

theorem mem_guardedAnnularModes {ρ R : ℝ} {j : ℤ} {k : WaveVector} :
    k ∈ guardedAnnularModes ρ R j ↔
      k ≠ 0 ∧ ρ * periodicDyadicScale j ≤ frequencyMagnitude k ∧
        frequencyMagnitude k ≤ R * periodicDyadicScale j := by
  rw [guardedAnnularModes, Finset.mem_filter, mem_annularCutoffModes]
  exact ⟨fun ⟨⟨h₀, hhi⟩, hlo⟩ => ⟨h₀, hlo, hhi⟩, fun ⟨h₀, hlo, hhi⟩ => ⟨⟨h₀, hhi⟩, hlo⟩⟩

theorem neg_mem_guardedAnnularModes (ρ R : ℝ) (j : ℤ) (k : WaveVector) :
    -k ∈ guardedAnnularModes ρ R j ↔ k ∈ guardedAnnularModes ρ R j := by
  simp only [mem_guardedAnnularModes, neg_ne_zero, frequencyMagnitude_neg]

theorem periodicDyadicBandModes_subset_guardedAnnularModes {ρ R : ℝ}
    (hρ : ρ ≤ 1) (hR : 4 ≤ R) (j : ℤ) :
    periodicDyadicBandModes j ⊆ guardedAnnularModes ρ R j := by
  intro k hk
  have hscale := (periodicDyadicScale_pos j).le
  have hfreq := mem_periodicDyadicBandModes.mp hk
  exact mem_guardedAnnularModes.mpr
    ⟨fun hk₀ => periodicDyadicBandModes_zero_notMem j (hk₀ ▸ hk),
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hρ hscale : ρ * periodicDyadicScale j ≤ periodicDyadicScale j).trans hfreq.1.le,
      hfreq.2.le.trans (mul_le_mul_of_nonneg_right hR hscale)⟩

/-- The paid detecting interval and the first hit refer to the same
    physical velocity and the same complete buffered annulus. -/
structure GuardedAnnularFirstHit {T ν : ℝ} (u : Velocity) (base : Space) (ρ R : ℝ) where
  band : ℤ
  paid : PaidStoppingInterval (dissipationMeasure T ν base u) T
    (periodicCoreCrossingPayment ν ρ R (annularFourierFrontier ν) 0 (Real.log 2 / (ν * ρ ^ 2)))
  scale_eq : paid.scale = periodicDyadicScale band
  reset : ℝ
  resetNonneg : 0 ≤ reset
  resetLtLeft : reset < paid.left
  hit : (annularFourierFrontier ν) ^ 2 = paid.scale *
    ∑ k ∈ guardedAnnularModes ρ R band, velocityModeEnergy (fun x => u (x, paid.right)) k
  beforeHit : ∀ t ∈ Ico reset paid.right, paid.scale *
    ∑ k ∈ guardedAnnularModes ρ R band, velocityModeEnergy (fun x => u (x, t)) k < (annularFourierFrontier ν) ^ 2
  detectingLength : paid.scale ^ 2 * (paid.right - paid.left) ≤ Real.log 2 / (ν * ρ ^ 2)

theorem GuardedAnnularFirstHit.energy_le_on_prefix {T ν ρ R : ℝ} {u : Velocity} {base : Space}
    (w : GuardedAnnularFirstHit (T := T) (ν := ν) u base ρ R) {t : ℝ} (ht : t ∈ Icc w.reset w.paid.right) :
    w.paid.scale * ∑ k ∈ guardedAnnularModes ρ R w.band, velocityModeEnergy (fun x => u (x, t)) k ≤
      (annularFourierFrontier ν) ^ 2 := by
  rcases ht.2.eq_or_lt with h | h
  · rw [h, ← w.hit]
  · exact (w.beforeHit t ⟨ht.1, h⟩).le

/-- On the root clock the paid detecting interval has squared relative
    scale in its length. -/
theorem GuardedAnnularFirstHit.detectingLength_on_rootClock
    {T ν ρ R a : ℝ} {u : Velocity} {base : Space}
    (w : GuardedAnnularFirstHit (T := T) (ν := ν) u base ρ R) (origin : ℝ) :
    normalizedTime a origin w.paid.right - normalizedTime a origin w.paid.left ≤
      (a / w.paid.scale) ^ 2 * (Real.log 2 / (ν * ρ ^ 2)) := by
  calc
    _ = (a / w.paid.scale) ^ 2 * (w.paid.scale ^ 2 * (w.paid.right - w.paid.left)) := by
      unfold normalizedTime
      field_simp [w.paid.scalePositive.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left w.detectingLength (sq_nonneg _)

/-- A root-frequency derivative costs the square of the relative scale.
    The same detecting interval supplies the compensating time factor. -/
theorem PaidStoppingInterval.integral_rootTube_derivativeWeight_le
    {μ : Measure ℝ} {T charge a E B weight S : ℝ}
    (w : PaidStoppingInterval μ T charge)
    (ha : 0 < a) (hE : 0 ≤ E) (hLength : w.scale ^ 2 * (w.right - w.left) ≤ S)
    (origin : ℝ) (mass : ℝ → ℝ) :
    let q := w.scale / a
    let l := normalizedTime a origin w.left
    let r := normalizedTime a origin w.right
    0 ≤ weight → weight ≤ B * q → IntervalIntegrable mass volume l r →
    (∀ t ∈ Icc l r, 0 ≤ mass t ∧ mass t ≤ E * q⁻¹) →
    (∫ t in l..r, weight ^ 2 * mass t) ≤ (B ^ 2 * E * S) * q⁻¹ := by
  intro q l r hweight hweight' hInt hMass
  have hq : 0 < q := div_pos w.scalePositive ha
  have hlr : l ≤ r := normalizedTime_monotone a origin w.leftLtRight.le
  have hRatio : a / w.scale = q⁻¹ := (inv_div _ _).symm
  have hLengthScale : r - l = (a / w.scale) ^ 2 * (w.scale ^ 2 * (w.right - w.left)) := by
    dsimp only [r, l, normalizedTime]
    field_simp [w.scalePositive.ne']
    ring
  have hWidth : r - l ≤ q⁻¹ ^ 2 * S := by
    rw [hLengthScale, hRatio]
    exact mul_le_mul_of_nonneg_left hLength (sq_nonneg _)
  let M := (B * q) ^ 2 * (E * q⁻¹)
  have hM : 0 ≤ M := mul_nonneg (sq_nonneg _) (mul_nonneg hE (inv_nonneg.mpr hq.le))
  calc
    _ ≤ ∫ _t in l..r, M := by
      apply intervalIntegral.integral_mono_on hlr (hInt.const_mul _) intervalIntegrable_const
      intro t ht
      exact mul_le_mul (pow_le_pow_left₀ hweight hweight' 2) (hMass t ht).2 (hMass t ht).1 (sq_nonneg _)
    _ = (r - l) * M := by rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ (q⁻¹ ^ 2 * S) * M := mul_le_mul_of_nonneg_right hWidth hM
    _ = _ := by
      dsimp only [M]
      field_simp [hq.ne']

/-- A root-frequency derivative costs the square of the relative scale.
    The same detecting interval supplies the compensating time factor. -/
theorem GuardedAnnularFirstHit.integral_rootTube_derivativeWeight_le
    {T ν ρ R a E B weight : ℝ} {u : Velocity} {base : Space}
    (w : GuardedAnnularFirstHit (T := T) (ν := ν) u base ρ R)
    (ha : 0 < a) (hE : 0 ≤ E)
    (origin : ℝ) (mass : ℝ → ℝ) :
    let q := w.paid.scale / a
    let l := normalizedTime a origin w.paid.left
    let r := normalizedTime a origin w.paid.right
    0 ≤ weight → weight ≤ B * q → IntervalIntegrable mass volume l r →
    (∀ t ∈ Icc l r, 0 ≤ mass t ∧ mass t ≤ E * q⁻¹) →
    (∫ t in l..r, weight ^ 2 * mass t) ≤ (B ^ 2 * E * (Real.log 2 / (ν * ρ ^ 2))) * q⁻¹ := by
  exact w.paid.integral_rootTube_derivativeWeight_le ha hE w.detectingLength origin mass

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- The actual preprojected buffered section in the root chart has
    squared norm at most a fixed constant times the inverse relative scale. -/
theorem GuardedAnnularFirstHit.norm_sq_rootCutoff_of_guard
    {T ν ρ R a C : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure} {base : Space}
    (w : GuardedAnnularFirstHit (T := T) (ν := ν) u base ρ R)
    (hu : SolvesOn (before T) ν u₀ u p) {t : ℝ} (ht : t ∈ Icc w.reset w.paid.right) (ha : 0 < a)
    (center corner : Space) (F : Space ≃L[ℝ] Space) (hdet : LinearMap.det F.toLinearEquiv.toLinearMap = 1)
    (hF : ‖spatialTranspose F.toContinuousLinearMap‖ ≤ C) (χ : V → ℝ) (hχ : Continuous χ)
    (hχ₁ : ∀ y, |χ y| ≤ 1)
    (hCell : tsupport (fun y : Space => χ (chart.symm y)) ⊆ affinePosition a center F ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)}) (U : Packet) :
    let v := periodicTerminalAnnularVelocity (guardedAnnularModes ρ R w.band) (fun x => u (x, t))
    (∀ᵐ y ∂(volume : Measure V), U y = complexAffineVelocity (χ y • (a⁻¹ •
      spatialTranspose F.toContinuousLinearMap (v (affinePosition a center F (chart y)))))) →
    ‖U‖ ^ 2 ≤ 3 * C ^ 2 * ((a / w.paid.scale) * (annularFourierFrontier ν) ^ 2) := by
  intro v hU
  have hreg : t ∈ Ico 0 T := ⟨w.resetNonneg.trans ht.1, ht.2.trans_lt w.paid.rightLtTerminal⟩
  have hEnergy : w.paid.scale * cellEnergy corner v ≤ (annularFourierFrontier ν) ^ 2 := by
    change w.paid.scale * cellEnergy corner
      (periodicTerminalAnnularVelocity (guardedAnnularModes ρ R w.band) (fun x => u (x, t))) ≤ _
    rw [cellEnergy_periodicTerminalAnnularVelocity_eq_sum_modeEnergy (hu.smoothPeriodicSolenoidal_slice hreg)
      corner _ (neg_mem_guardedAnnularModes ρ R w.band)]
    exact w.energy_le_on_prefix ht
  have hRescaled : a * cellEnergy corner v ≤ (a / w.paid.scale) * (annularFourierFrontier ν) ^ 2 := by
    calc
      _ = (a / w.paid.scale) * (w.paid.scale * cellEnergy corner v) := by
        rw [← mul_assoc, div_mul_cancel₀ _ w.paid.scalePositive.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hEnergy (div_nonneg ha.le w.paid.scalePositive.le)
  exact (norm_sq_recordedAffine_cutoffSlice_le_cellEnergy ha center corner F hdet hF v
    (smooth_periodicTerminalAnnularVelocity _ _).continuous χ hχ hχ₁ hCell U hU).trans
      (mul_le_mul_of_nonneg_left hRescaled (by positivity))

set_option maxHeartbeats 3400000 in
/-- A dyadic energy hit forces an earlier or simultaneous hit of the
    preassigned buffered annulus at the same scale. -/
theorem FiniteTerminalTime.exists_guarded_annular_first_hit_after_reset
    {T ν r ρ R : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hT : FiniteTerminalTime ν u₀ T) (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν)
    (hmean : velocityFourierCoeff u₀ 0 = 0) (hr : r ∈ Ico 0 T) (base : Space) (lower : ℝ)
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hR : 4 ≤ R) :
    ∃ w : GuardedAnnularFirstHit (T := T) (ν := ν) u base ρ R, w.reset = r ∧ lower ≤ w.paid.scale := by
  let δ := annularFourierFrontier ν
  have hδ := annularFourierFrontier_pos hν
  obtain ⟨M, hM, hSmall⟩ := hu.exists_small_band_reset hr (mul_pos hρ (sq_pos_of_pos hδ))
  obtain ⟨s, hs, j, hlarge, hhit⟩ :=
    hT.exists_annular_fourierFrontier_after_reset hu hν hr (max lower (M / ρ))
  let scale := periodicDyadicScale j
  let O := guardedAnnularModes ρ R j
  have hScalePos : 0 < scale := periodicDyadicScale_pos j
  have hLarge : max lower (M / ρ) ≤ scale := (le_max_right 1 _).trans hlarge
  have hLo (k : WaveVector) (hk : k ∈ O) : ρ * scale ≤ frequencyMagnitude k := (mem_guardedAnnularModes.mp hk).2.1
  have hHi (k : WaveVector) (hk : k ∈ O) : frequencyMagnitude k ≤ R * scale := (mem_guardedAnnularModes.mp hk).2.2
  have hScale : M ≤ ρ * scale := by
    rw [mul_comm]
    exact (div_le_iff₀ hρ).mp ((le_max_right lower (M / ρ)).trans hLarge)
  have hreset : 4 * (scale * ∑ k ∈ O, velocityModeEnergy (fun x => u (x, r)) k) < δ ^ 2 := by
    apply lt_of_mul_lt_mul_left (a := ρ) _ hρ.le
    calc
      _ = 4 * ((ρ * scale) * ∑ k ∈ O, velocityModeEnergy (fun x => u (x, r)) k) := by ring
      _ < ρ * δ ^ 2 / (ρ * scale) := hSmall (ρ * scale) O hScale hLo
      _ ≤ ρ * δ ^ 2 := div_le_self (by positivity) (hM.trans hScale)
  have hterminal : δ ^ 2 ≤ scale * ∑ k ∈ O, velocityModeEnergy (fun x => u (x, s)) k :=
    hhit.trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (periodicDyadicBandModes_subset_guardedAnnularModes hρ₁ hR j)
        (fun k _ _ => velocityModeEnergy_nonneg (fun x => u (x, s)) k)) hScalePos.le)
  obtain ⟨paid, hleft, _, hscale, hfrontier, hbefore, hwidth⟩ :=
    hu.exists_paid_annular_interval_with_guard_prefix hmean hν hScalePos hδ hr.1 hs.1.le hs.2 O
      (fun h => (mem_guardedAnnularModes.mp h).1 rfl) hρ (by linarith only [hR]) hLo hHi base hreset hterminal
  exact ⟨⟨j, paid, hscale, r, hr.1, hleft, by simpa only [hscale] using hfrontier,
      by simpa only [hscale] using hbefore, by simpa only [hscale] using hwidth⟩,
    rfl, ((le_max_left lower (M / ρ)).trans hLarge).trans_eq hscale.symm⟩

/-- The wider first-hit envelope stays fixed across the charged chain.
    Every detector uses the physical interval that entered the ledger. -/
theorem FiniteTerminalTime.exists_charged_guarded_annular_first_hits
    {T ν ρ R ratio : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hT : FiniteTerminalTime ν u₀ T) (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν)
    (hmean : velocityFourierCoeff u₀ 0 = 0) (base : Space) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hR : 4 ≤ R) (hRatio : 1 < ratio) :
    ∃ w : ℕ → GuardedAnnularFirstHit (T := T) (ν := ν) u base ρ R, ∃ chain : ChargedScaleChain,
      (∀ n, chain.scale n = (w n).paid.scale ∧
        chain.payment n = (dissipationMeasure T ν base u (Ioc (w n).paid.left (w n).paid.right)).toReal) ∧
      (∀ n, (w n).paid.right < (w (n + 1)).paid.left) ∧
      Tendsto (fun n => (w n).paid.right) atTop (𝓝 T) := by
  obtain ⟨w, hw, hchrono, hscale, hleft⟩ := exists_chronological_paid_intervals_with hT.1
    (fun p => ∃ hit : GuardedAnnularFirstHit (T := T) (ν := ν) u base ρ R, hit.paid = p) (fun r hr q => by
      obtain ⟨hit, hreset, hscale⟩ := hT.exists_guarded_annular_first_hit_after_reset hu hν hmean hr base q hρ hρ₁ hR
      exact ⟨hit.paid, ⟨hit, rfl⟩, hreset ▸ hit.resetLtLeft, hscale⟩)
  have hright : Tendsto (fun n => (w n).right) atTop (𝓝 T) := by
    refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => Eventually.of_forall fun n => (w n).rightLtTerminal.trans hb⟩
    filter_upwards [(tendsto_order.1 hleft).1 b hb] with n hn
    exact hn.trans (w n).leftLtRight
  have hpay := periodicCoreCrossingPayment_pos hν hρ (show 0 < R by linarith only [hR])
    (annularFourierFrontier_pos hν) (show (0 : ℝ) ≤ 0 from le_rfl)
    (div_pos (Real.log_pos (show (1 : ℝ) < 2 by norm_num)) (mul_pos hν (sq_pos_of_pos hρ)))
  let chain := chargedScaleChain_of_chronological_intervals hu hν.le base hRatio hpay w hchrono hscale
  choose hit hHit using hw
  refine ⟨hit, chain, ?_, ?_, ?_⟩
  · intro n
    rw [hHit]
    exact ⟨rfl, rfl⟩
  · simpa only [hHit] using hchrono
  · simpa only [hHit] using hright

#print axioms SolvesOn.exists_paid_annular_interval_with_guard_prefix
#print axioms PaidStoppingInterval.integral_rootTube_derivativeWeight_le
#print axioms FiniteTerminalTime.exists_charged_guarded_annular_first_hits
#print axioms GuardedAnnularFirstHit.norm_sq_rootCutoff_of_guard

end NavierStokes
