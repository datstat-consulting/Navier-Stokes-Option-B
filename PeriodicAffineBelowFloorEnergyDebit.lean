import PeriodicAffineCellEnergyPairing
import PeriodicAffineSourceRegistry

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace NavierStokes

set_option maxHeartbeats 1000000 in
/-- The exact affine low-frequency trace is controlled by physical cell energy
    and the chart receiver's first spatial derivative. -/
theorem SolvesOn.abs_parabolicAffineLowSourceTrace_le_cellEnergy
    {T ν origin M t ε B : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (scale : ℝˣ)
    (hscale : 0 < (scale : ℝ)) (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space)
    (hdet : LinearMap.det (e t).toLinearEquiv.toLinearMap = 1) (corner : Space)
    (ht : physicalTime scale origin t ∈ Ico 0 T) (hε : 0 ≤ ε)
    {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) (hΨc : HasCompactSupport Ψ)
    (hcore : tsupport Ψ ⊆ affinePosition scale (center t) (e t) ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    (hB : Real.sqrt (∫ y, (‖(e t).toContinuousLinearMap‖ * ‖Ψ y‖ + ‖fderiv ℝ Ψ y‖) ^ 2) ≤ B) :
    let w (x : Space) := u (x, physicalTime scale origin t)
    let U := periodicLowFrequencyVelocity M w
    ‖fderiv ℝ U (center t)‖ ≤ ε * (scale : ℝ) ^ 2 →
    (∀ y ∈ tsupport Ψ,
      ‖spatialAffineRemainder U (center t) ((scale : ℝ)⁻¹ • (e t) y)‖ ≤ ε * (scale : ℝ)) →
    |parabolicAffineLowSourceTrace scale origin M u center e Ψ t| ≤
      3 * (Real.sqrt (scale : ℝ) * Real.sqrt (cellEnergy corner u₀) *
        (ε * ‖(e t).symm.toContinuousLinearMap‖ * ‖(e t).toContinuousLinearMap‖ * B)) := by
  intro w U hA hR
  let a : ℝ := scale
  let Φ := parabolicAffineLowReceiver a (e t) U (center t) Ψ
  let g (y : Space) := ‖(e t).toContinuousLinearMap‖ * ‖Ψ y‖ + ‖fderiv ℝ Ψ y‖
  let K := a⁻¹ * (ε * ‖(e t).symm.toContinuousLinearMap‖ * ‖(e t).toContinuousLinearMap‖)
  have hU : ContDiff ℝ 1 U := by
    apply contDiff_pi.mpr
    intro i
    exact Complex.reCLM.contDiff.comp ((smooth_scalarPolynomial (annularCutoffModes M)
      (fun n => velocityFourierCoeff w n i)).of_le (by simp))
  have hΦ := continuous_parabolicAffineLowReceiver a (e t) hU hΨ (center t)
  have hΦc := hasCompactSupport_parabolicAffineLowReceiver a (e t) U (center t) hΨc
  have hΦsupp : tsupport Φ ⊆ tsupport Ψ := by
    refine (closure_mono ?_).trans (tsupport_parabolicAffineLowAdjoint_subset a (e t) U (center t) Ψ)
    intro y hy hz
    exact hy (by simp [Φ, parabolicAffineLowReceiver, hz])
  have hg : Continuous g := (continuous_const.mul hΨ.continuous.norm).add
    (hΨ.continuous_fderiv one_ne_zero).norm
  have hgc : HasCompactSupport g := ((hΨc.comp_left norm_zero).mul_left).add
    ((hΨc.fderiv (𝕜 := ℝ)).comp_left norm_zero)
  have hK : 0 ≤ K := mul_nonneg (inv_nonneg.mpr hscale.le)
    (mul_nonneg (mul_nonneg hε (norm_nonneg _)) (norm_nonneg _))
  have hpoint (y : Space) : ‖Φ y‖ ≤ K * g y := by
    calc
      _ ≤ a⁻¹ * (‖(e t).toContinuousLinearMap‖ * ‖parabolicAffineLowAdjoint a (e t) U (center t) Ψ y‖) := by
        change ‖a⁻¹ • (e t) (parabolicAffineLowAdjoint a (e t) U (center t) Ψ y)‖ ≤ _
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hscale.le)]
        exact mul_le_mul_of_nonneg_left ((e t).toContinuousLinearMap.le_opNorm _) (inv_nonneg.mpr hscale.le)
      _ ≤ a⁻¹ * (‖(e t).toContinuousLinearMap‖ * ((ε * ‖(e t).symm.toContinuousLinearMap‖) * g y)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (norm_parabolicAffineLowAdjoint_le scale (e t) hscale U (center t) Ψ hA hR y)
          (norm_nonneg _)) (inv_nonneg.mpr hscale.le)
      _ = _ := by dsimp only [K]; ring
  have hsquares : (∫ y, ‖Φ y‖ ^ 2) ≤ K ^ 2 * ∫ y, g y ^ 2 := by
    have hΦ₂ : Integrable (fun y => ‖Φ y‖ ^ 2) :=
      (hΦ.norm.pow 2).integrable_of_hasCompactSupport (hΦc.comp_left (g := fun z : Space => ‖z‖ ^ 2) (by simp))
    have hg₂ : Integrable (fun y => g y ^ 2) :=
      (hg.pow 2).integrable_of_hasCompactSupport (hgc.comp_left (g := fun z : ℝ => z ^ 2) (by simp))
    rw [← integral_const_mul]
    apply integral_mono hΦ₂ (hg₂.const_mul (K ^ 2))
    intro y
    change ‖Φ y‖ ^ 2 ≤ K ^ 2 * g y ^ 2
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hpoint y) 2
  have hL2 : Real.sqrt (∫ y, ‖Φ y‖ ^ 2) ≤ K * B := by
    refine (Real.sqrt_le_sqrt hsquares).trans ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hK]
    exact mul_le_mul_of_nonneg_left hB hK
  have htrace : parabolicAffineLowSourceTrace scale origin M u center e Ψ t =
      ∫ y, dotVelocity (Φ y) (w (affinePosition a (center t) (e t) y)) :=
    integral_parabolicAffineLowSource_eq_receiver scale (e t) (hu.smoothPeriodicSolenoidal_slice ht)
      hU (hu.periodicLowFrequencyVelocity_divergence_zero ht) hΨ hΨc (center t)
  have hwork := abs_integral_affinePosition_dotVelocity_le_cellEnergy hscale (e t) hdet (center t) corner
    hΦ (hu.smoothPeriodicSolenoidal_slice ht).1.continuous (hΦsupp.trans hcore)
  have hscale' : 0 < a := hscale
  have hroot : Real.sqrt (a ^ 3) * a⁻¹ = Real.sqrt a := by
    rw [show a ^ 3 = a ^ 2 * a by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hscale'.le]
    calc
      _ = (a * a⁻¹) * Real.sqrt a := by ring
      _ = _ := by rw [mul_inv_cancel₀ hscale'.ne', one_mul]
  rw [htrace]
  refine hwork.trans ?_
  have hE := Real.sqrt_le_sqrt (cellEnergy_le_initial hu hν ht corner)
  calc
    _ ≤ 3 * (Real.sqrt (a ^ 3) * Real.sqrt (cellEnergy corner u₀) * (K * B)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul
        (mul_le_mul_of_nonneg_left hE (Real.sqrt_nonneg _)) hL2 (Real.sqrt_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (by norm_num)
    _ = 3 * ((Real.sqrt (a ^ 3) * a⁻¹) * Real.sqrt (cellEnergy corner u₀) *
        (ε * ‖(e t).symm.toContinuousLinearMap‖ * ‖(e t).toContinuousLinearMap‖ * B)) := by
      dsimp only [K]
      ring
    _ = _ := by
      rw [hroot]

set_option maxHeartbeats 1500000 in
/-- The original below-floor trace decays on the recurrent cutoff scale.
    The receiver and frame factors belong to the same chart and period cell. -/
theorem SolvesOn.exists_parabolicAffineLowSourceTrace_le_recurrent_scale
    {T ν cutCap R : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hcutCap : 0 ≤ cutCap) :
    ∃ C ≥ (0 : ℝ), ∀ {origin M t B : ℝ} (scale : ℝˣ), 1 ≤ (scale : ℝ) →
      1 ≤ M → M ≤ cutCap * (scale : ℝ) ^ (5 / 9 : ℝ) →
      ∀ (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space),
      LinearMap.det (e t).toLinearEquiv.toLinearMap = 1 → ∀ corner : Space,
      physicalTime scale origin t ∈ Ico 0 T →
      ∀ (Ψ : Space → Space), ContDiff ℝ 1 Ψ → HasCompactSupport Ψ →
      tsupport Ψ ⊆ affinePosition scale (center t) (e t) ⁻¹'
        {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)} →
      (∀ y ∈ tsupport Ψ, ‖e t y‖ ≤ R) →
      Real.sqrt (∫ y, (‖(e t).toContinuousLinearMap‖ * ‖Ψ y‖ + ‖fderiv ℝ Ψ y‖) ^ 2) ≤ B →
      |parabolicAffineLowSourceTrace scale origin M u center e Ψ t| ≤
        C * (scale : ℝ) ^ (-(1 / 9) : ℝ) * Real.sqrt (cellEnergy corner u₀) *
          ‖(e t).symm.toContinuousLinearMap‖ * ‖(e t).toContinuousLinearMap‖ * B := by
  obtain ⟨C, hC, hlow⟩ := hu.exists_periodicLowFrequencyVelocity_affine_bounds hν
  let G := C * cutCap ^ (5 / 2 : ℝ)
  let L := C * cutCap ^ (7 / 2 : ℝ) * R ^ 2
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  refine ⟨3 * (G + L), by positivity, ?_⟩
  intro origin M t B scale hscale hM hcut center e hdet corner ht Ψ hΨ hΨc hcore hRcore hB
  let a : ℝ := scale
  have ha : 0 < a := zero_lt_one.trans_le hscale
  let ε := (G + L) * a ^ (-(11 / 18) : ℝ)
  have hε : 0 ≤ ε := by dsimp only [ε]; positivity
  let U := periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t))
  obtain ⟨hderiv, hTaylor⟩ := hlow (physicalTime scale origin t) ht M hM (center t)
  have hpow (p : ℝ) (hp : 0 ≤ p) : M ^ p ≤ cutCap ^ p * a ^ ((5 / 9) * p) := by
    refine (Real.rpow_le_rpow (zero_le_one.trans hM) hcut hp).trans_eq ?_
    rw [Real.mul_rpow hcutCap (Real.rpow_nonneg ha.le _), ← Real.rpow_mul ha.le]
  have hGrad : ‖fderiv ℝ U (center t)‖ ≤ ε * a ^ 2 := by
    calc
      _ ≤ C * M ^ (5 / 2 : ℝ) := hderiv
      _ ≤ C * (cutCap ^ (5 / 2 : ℝ) * a ^ ((5 / 9) * (5 / 2) : ℝ)) :=
        mul_le_mul_of_nonneg_left (hpow _ (by norm_num)) hC
      _ = G * a ^ (25 / 18 : ℝ) := by norm_num [G, mul_assoc]
      _ ≤ (G + L) * a ^ (25 / 18 : ℝ) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hL) (Real.rpow_nonneg ha.le _)
      _ = ε * a ^ 2 := by
        rw [show (25 / 18 : ℝ) = -(11 / 18) + 2 by norm_num, Real.rpow_add ha, Real.rpow_two]
        simp only [ε, mul_assoc]
  have hRem : ∀ y ∈ tsupport Ψ,
      ‖spatialAffineRemainder U (center t) (a⁻¹ • e t y)‖ ≤ ε * a := by
    intro y hy
    let η := a⁻¹ • e t y
    have hη : ‖η‖ ≤ a⁻¹ * R := by
      rw [show ‖η‖ = a⁻¹ * ‖e t y‖ by
        simp only [η, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]]
      exact mul_le_mul_of_nonneg_left (hRcore y hy) (inv_nonneg.mpr ha.le)
    have hcalc : ‖spatialAffineRemainder U (center t) η‖ ≤ C * M ^ (7 / 2 : ℝ) * ‖η‖ ^ 2 := by
      simpa only [spatialAffineRemainder, add_sub_cancel_left] using hTaylor (center t + η)
    calc
      _ ≤ C * M ^ (7 / 2 : ℝ) * ‖η‖ ^ 2 := hcalc
      _ ≤ C * (cutCap ^ (7 / 2 : ℝ) * a ^ ((5 / 9) * (7 / 2) : ℝ)) * (a⁻¹ * R) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hpow _ (by norm_num)) hC)
          (pow_le_pow_left₀ (norm_nonneg _) hη 2) (sq_nonneg _) (by positivity)
      _ = L * a ^ (-(1 / 18) : ℝ) := by
        rw [mul_pow, inv_pow, ← Real.rpow_two, ← Real.rpow_neg ha.le]
        rw [show ((5 / 9) * (7 / 2) : ℝ) = 35 / 18 by norm_num,
          show (-(1 / 18) : ℝ) = 35 / 18 + (-2) by norm_num, Real.rpow_add ha]
        dsimp only [L]
        ring
      _ ≤ (G + L) * a ^ (7 / 18 : ℝ) :=
        mul_le_mul (le_add_of_nonneg_left hG) (Real.rpow_le_rpow_of_exponent_le hscale (by norm_num))
          (Real.rpow_nonneg ha.le _) (by positivity)
      _ = ε * a := by
        rw [show (7 / 18 : ℝ) = -(11 / 18) + 1 by norm_num, Real.rpow_add ha, Real.rpow_one]
        simp only [ε, mul_assoc]
  refine (hu.abs_parabolicAffineLowSourceTrace_le_cellEnergy (M := M) hν scale ha center e hdet corner ht hε
    hΨ hΨc hcore hB hGrad hRem).trans_eq ?_
  change 3 * (Real.sqrt a * Real.sqrt (cellEnergy corner u₀) *
    (ε * ‖(e t).symm.toContinuousLinearMap‖ * ‖(e t).toContinuousLinearMap‖ * B)) = _
  rw [Real.sqrt_eq_rpow, show (-(1 / 9) : ℝ) = 1 / 2 + -(11 / 18) by norm_num, Real.rpow_add ha]
  dsimp only [ε]
  ring

end NavierStokes

