import PeriodicRecordedAffineAnnularEnergyCapAlternative
import PeriodicRecordedAffineAnnularCutoffState
import PeriodicRecordedAffineTerminalExteriorCrossing

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

private theorem firstHit_band_symmetric (j : ℤ) (k : WaveVector) :
    -k ∈ periodicDyadicBandModes j ↔ k ∈ periodicDyadicBandModes j := by
  simp only [mem_periodicDyadicBandModes, frequencyMagnitude_neg]

/-- One unit Fourier detector reads the exact annular first hit and stays
    strictly below its frontier throughout the same earlier prefix. -/
theorem AnnularCoreFirstHit.exists_fixed_terminalDetector {T ν : ℝ}
    {u : Velocity} {base : Space} (w : AnnularCoreFirstHit (T := T) (ν := ν) u base) (hν : 0 < ν) :
    let O := periodicDyadicBandModes w.band
    let state := periodicTerminalAnnularState u O w.paid.scale
    ∃ φ : PeriodicCoreEnergySpace O, ‖φ‖ = 1 ∧
      ⟪φ, state w.paid.right⟫_ℝ = annularFourierFrontier ν ∧
      ∀ t ∈ Ico w.reset w.paid.right, |⟪φ, state t⟫_ℝ| < annularFourierFrontier ν := by
  intro O state
  let δ := annularFourierFrontier ν
  have hδ : 0 < δ := annularFourierFrontier_pos hν
  let φ : PeriodicCoreEnergySpace O := ((δ⁻¹ : ℝ) : ℂ) • state w.paid.right
  have hSq (t : ℝ) : ‖state t‖ ^ 2 =
      w.paid.scale * ∑ k ∈ O, velocityModeEnergy (fun x => u (x, t)) k :=
    norm_sq_periodicTerminalAnnularState w.paid.scalePositive.le u O t
  have hTop : ‖state w.paid.right‖ = δ :=
    (sq_eq_sq₀ (norm_nonneg _) hδ.le).mp ((hSq _).trans w.hit.symm)
  have hφ : ‖φ‖ = 1 := by
    change ‖((δ⁻¹ : ℝ) : ℂ) • state w.paid.right‖ = 1
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le),
      hTop, inv_mul_cancel₀ hδ.ne']
  refine ⟨φ, hφ, ?_, ?_⟩
  · rw [real_inner_eq_re_inner ℂ]
    change (⟪((δ⁻¹ : ℝ) : ℂ) • state w.paid.right, state w.paid.right⟫_ℂ).re = δ
    have hre : (⟪state w.paid.right, state w.paid.right⟫_ℂ).re = ‖state w.paid.right‖ ^ 2 :=
      inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul,
      hre, hTop, pow_two,
      ← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul]
  · intro t ht
    have hlt : ‖state t‖ < δ := by
      by_contra! h
      exact ((hSq t).trans_lt (w.beforeHit t ht)).not_ge (pow_le_pow_left₀ hδ.le h 2)
    exact (abs_real_inner_le_norm φ (state t)).trans_lt (by simpa only [hφ, one_mul] using hlt)

/-- The physical section retained at a canonical first hit obeys its cap on
    every period cell throughout the same restarted prefix. -/
theorem AnnularCoreFirstHit.cellEnergy_le_on_prefix {T ν : ℝ} {u₀ : Space → Space}
    {u : Velocity} {p : Pressure} {base : Space} (w : AnnularCoreFirstHit (T := T) (ν := ν) u base)
    (hu : SolvesOn (before T) ν u₀ u p) {t : ℝ} (ht : t ∈ Icc w.reset w.paid.right) (corner : Space) :
    w.paid.scale * cellEnergy corner
      (periodicTerminalAnnularVelocity (periodicDyadicBandModes w.band) (fun x => u (x, t))) ≤
      (annularFourierFrontier ν) ^ 2 := by
  have hreg : t ∈ Ico 0 T := ⟨w.resetNonneg.trans ht.1, ht.2.trans_lt w.paid.rightLtTerminal⟩
  rw [cellEnergy_periodicTerminalAnnularVelocity_eq_sum_modeEnergy (hu.smoothPeriodicSolenoidal_slice hreg)
    corner _ (firstHit_band_symmetric w.band)]
  exact w.energy_le_on_prefix ht

/-- Bernstein on the retained physical annulus gives the gradient energy
    bound from the same prefix and cutoff frequencies. -/
theorem AnnularCoreFirstHit.cellGradient_le_on_prefix {T ν : ℝ} {u₀ : Space → Space}
    {u : Velocity} {p : Pressure} {base : Space} (w : AnnularCoreFirstHit (T := T) (ν := ν) u base)
    (hu : SolvesOn (before T) ν u₀ u p) {t : ℝ} (ht : t ∈ Icc w.reset w.paid.right) (corner : Space) :
    cellIntegral corner (gradientSquared
      (periodicTerminalAnnularVelocity (periodicDyadicBandModes w.band) (fun x => u (x, t)))) ≤
      16 * w.paid.scale * (annularFourierFrontier ν) ^ 2 := by
  let O := periodicDyadicBandModes w.band
  let v (x : Space) := u (x, t)
  let vO := periodicTerminalAnnularVelocity O v
  have hreg : t ∈ Ico 0 T := ⟨w.resetNonneg.trans ht.1, ht.2.trans_lt w.paid.rightLtTerminal⟩
  have hv : SmoothPeriodicSolenoidal v := hu.smoothPeriodicSolenoidal_slice hreg
  have hSum : HasSum (fun k => frequencyMagnitude k ^ 2 * velocityModeEnergy vO k)
      (cellIntegral corner (gradientSquared vO)) :=
    frequency_sq_mul_velocityModeEnergy_hasSum (smooth_periodicTerminalAnnularVelocity O v)
      (periodic_periodicTerminalAnnularVelocity O v) corner
  have hEq (k : WaveVector) : velocityModeEnergy vO k = if k ∈ O then velocityModeEnergy v k else 0 := by
    unfold velocityModeEnergy
    rw [velocityFourierCoeff_periodicTerminalAnnularVelocity hv O (firstHit_band_symmetric w.band) k]
    split_ifs <;> simp
  change cellIntegral corner (gradientSquared vO) ≤ _
  rw [← hSum.tsum_eq]
  have hfinite : (∑' k, frequencyMagnitude k ^ 2 * velocityModeEnergy vO k) =
      ∑ k ∈ O, frequencyMagnitude k ^ 2 * velocityModeEnergy vO k := by
    apply tsum_eq_sum (s := O)
    intro k hk
    change frequencyMagnitude k ^ 2 * velocityModeEnergy vO k = 0
    rw [hEq, if_neg hk, mul_zero]
  rw [hfinite]
  calc
    _ = ∑ k ∈ O, frequencyMagnitude k ^ 2 * velocityModeEnergy v k :=
      Finset.sum_congr rfl fun k hk => by
        rw [hEq, if_pos hk]
    _ ≤ ∑ k ∈ O, (4 * w.paid.scale) ^ 2 * velocityModeEnergy v k := by
      apply Finset.sum_le_sum
      intro k hk
      have hhi : frequencyMagnitude k ≤ 4 * w.paid.scale := by
        rw [w.scale_eq]
        exact (mem_periodicDyadicBandModes.mp hk).2.le
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (frequencyMagnitude_nonneg k) hhi 2)
        (velocityModeEnergy_nonneg v k)
    _ = (16 * w.paid.scale) * (w.paid.scale * ∑ k ∈ O, velocityModeEnergy v k) := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (w.energy_le_on_prefix ht) (mul_nonneg (by norm_num) w.paid.scalePositive.le)

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- Applying a one-cell cutoff in a chart of scale `a` gives the energy of
    the same retained first-hit band, with the exact factor `a / w.paid.scale`. -/
theorem AnnularCoreFirstHit.norm_sq_cutoffSlice_le_on_prefix {T ν a C : ℝ} {u₀ : Space → Space}
    {u : Velocity} {p : Pressure} {base : Space} (w : AnnularCoreFirstHit (T := T) (ν := ν) u base)
    (hu : SolvesOn (before T) ν u₀ u p) {t : ℝ} (ht : t ∈ Icc w.reset w.paid.right) (ha : 0 < a)
    (center corner : Space) (F : Space ≃L[ℝ] Space) (hdet : LinearMap.det F.toLinearEquiv.toLinearMap = 1)
    (hF : ‖spatialTranspose F.toContinuousLinearMap‖ ≤ C) (χ : V → ℝ) (hχ : Continuous χ)
    (hχ₁ : ∀ y, |χ y| ≤ 1)
    (hCell : tsupport (fun y : Space => χ (chart.symm y)) ⊆ affinePosition a center F ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)}) (U : Packet) :
    let v := periodicTerminalAnnularVelocity (periodicDyadicBandModes w.band) (fun x => u (x, t))
    (∀ᵐ y ∂(volume : Measure V), U y = complexAffineVelocity (χ y • (a⁻¹ •
      spatialTranspose F.toContinuousLinearMap (v (affinePosition a center F (chart y)))))) →
    ‖U‖ ^ 2 ≤ 3 * C ^ 2 * ((a / w.paid.scale) * (annularFourierFrontier ν) ^ 2) := by
  intro v hU
  have hE : a * cellEnergy corner v ≤ (a / w.paid.scale) * (annularFourierFrontier ν) ^ 2 := by
    calc
      _ = (a / w.paid.scale) * (w.paid.scale * cellEnergy corner v) := by
        rw [← mul_assoc, div_mul_cancel₀ _ w.paid.scalePositive.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (w.cellEnergy_le_on_prefix hu ht corner)
        (div_nonneg ha.le w.paid.scalePositive.le)
  have hNorm := norm_sq_recordedAffine_cutoffSlice_le_cellEnergy ha center corner F hdet hF v
    (smooth_periodicTerminalAnnularVelocity _ _).continuous χ hχ hχ₁ hCell U hU
  exact hNorm.trans (mul_le_mul_of_nonneg_left hE (by positivity))

/-- The same first-hit interval carries the actual affine cutoff path and
    its uniform collar bound in any chart fitting the retained slice in one cell. -/
theorem AnnularCoreFirstHit.exists_cutoffPath_on_paidInterval {T ν origin C : ℝ} {u₀ : Space → Space}
    {u : Velocity} {p : Pressure} {base : Space} (w : AnnularCoreFirstHit (T := T) (ν := ν) u base)
    (hu : SolvesOn (before T) ν u₀ u p) (scale : ℝˣ) (hscale : 0 < (scale : ℝ))
    (center corner : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space)
    (χ : V → ℝ) (hχ : Continuous χ) (hc : HasCompactSupport χ) (hχ₁ : ∀ y, |χ y| ≤ 1) :
    let a := normalizedTime scale origin w.paid.left
    let b := normalizedTime scale origin w.paid.right
    let J := Icc a b
    let clock := physicalTime scale origin
    let O := periodicDyadicBandModes w.band
    let field (t : ℝ) (y : V) := χ y • ((scale : ℝ)⁻¹ • spatialTranspose (F t).toContinuousLinearMap
      (periodicTerminalAnnularVelocity O (fun x => u (x, clock t))
        (affinePosition scale (center t) (F t) (chart y))))
    ContinuousOn center J → ContinuousOn (fun t => (F t).toContinuousLinearMap) J →
    (∀ t ∈ J, LinearMap.det (F t).toLinearEquiv.toLinearMap = 1) →
    (∀ t ∈ J, ‖spatialTranspose (F t).toContinuousLinearMap‖ ≤ C) →
    (∀ t ∈ J, tsupport (fun y : Space => χ (chart.symm y)) ⊆ affinePosition scale (center t) (F t) ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner t i) (corner t i + 1)}) →
    ∃ U : ℝ → Packet, ContinuousOn U J ∧
      (∀ t ∈ J, ∀ᵐ y ∂(volume : Measure V), U t y = complexAffineVelocity (field t y)) ∧
      ∀ t ∈ J, ‖U t‖ ^ 2 ≤ 3 * C ^ 2 * (((scale : ℝ) / w.paid.scale) * (annularFourierFrontier ν) ^ 2) := by
  intro a b J clock O field hcenter hF hdet hnorm hcell
  have hab : a ≤ b := normalizedTime_monotone scale origin w.paid.leftLtRight.le
  have htime (t : ℝ) (ht : t ∈ J) : clock t ∈ Icc w.reset w.paid.right := by
    refine ⟨w.resetLtLeft.le.trans ?_, ?_⟩
    · exact (physicalTime_normalizedTime hscale.ne' origin w.paid.left).symm.trans_le
        (physicalTime_monotone scale origin ht.1)
    · exact (physicalTime_monotone scale origin ht.2).trans_eq
        (physicalTime_normalizedTime hscale.ne' origin w.paid.right)
  have hreg : MapsTo clock J (Ico 0 T) := fun t ht =>
    ⟨w.resetNonneg.trans (htime t ht).1, (htime t ht).2.trans_lt w.paid.rightLtTerminal⟩
  obtain ⟨_, U, hU, hrep⟩ := hu.exists_periodicTerminalAnnular_cutoff_L2 hab scale O χ hχ hc
    center F hreg hcenter hF
  exact ⟨U, hU, hrep, fun t ht => w.norm_sq_cutoffSlice_le_on_prefix hu (htime t ht) hscale
    (center t) (corner t) (F t) (hdet t ht) (hnorm t ht) χ hχ hχ₁ (hcell t ht) (U t) (hrep t ht)⟩

end NavierStokes
