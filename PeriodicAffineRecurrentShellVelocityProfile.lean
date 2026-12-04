import PeriodicAffineVelocityShellCoefficientBounds
import PeriodicAffineVelocityShellProfileEnergy
import PeriodicLowFrequencyHessian

open Filter MeasureTheory Set
open scoped ContDiff SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

private theorem opNorm_space_le_sum_basis {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : Space →L[ℝ] Y) : ‖L‖ ≤ ∑ i : Fin 3, ‖L (basis i)‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  intro v
  have hb : (∑ i : Fin 3, v i • basis i) = v := by
    ext j
    simp [basis, Finset.sum_apply, Pi.single_apply]
  have hL : L v = ∑ i : Fin 3, v i • L (basis i) := by
    calc
      _ = L (∑ i : Fin 3, v i • basis i) := congrArg L hb.symm
      _ = _ := by simp only [map_sum, map_smul]
  rw [hL]
  calc
    _ ≤ ∑ i : Fin 3, ‖v i • L (basis i)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin 3, ‖L (basis i)‖ * ‖v‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, mul_comm ‖v i‖]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) (norm_nonneg _)
    _ = _ := (Finset.sum_mul _ _ _).symm

set_option maxRecDepth 4096 in
set_option maxHeartbeats 11000000 in
/-- The recurrent heat-floor scale restriction gives one velocity-shell
    profile constant for the fixed cutoff, band, and frame class. -/
theorem SolvesOn.exists_periodicAffine_shellVelocity_profile_energy_le_packetNorm
    {T ν Eframe cutCap R K₀ r : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν)
    (hE : 0 ≤ Eframe) (hcut : 0 ≤ cutCap) (hR : 0 ≤ R) (hK₀ : 0 ≤ K₀)
    {K : Set V} (hK : IsCompact K) (hr : 0 ≤ r) (hball : K ⊆ Metric.closedBall (0 : V) r)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hχ₁ : ∀ y, |χ y| ≤ 1)
    (hχ' : ∀ i : Fin 3, ∀ y, |fderiv ℝ χ y (EuclideanSpace.basisFun (Fin 3) ℝ i)| ≤ K₀)
    (hsupp : tsupport χ ⊆ Metric.closedBall (0 : V) R) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ Ico 0 T, ∀ (scale : ℝˣ), 1 ≤ (scale : ℝ) →
      ∀ M ≥ 1, M ≤ cutCap * (scale : ℝ) ^ (5 / 9 : ℝ) →
      ∀ (e : Space ≃L[ℝ] Space), ‖e.toContinuousLinearMap‖ ≤ Eframe →
      ‖e.symm.toContinuousLinearMap‖ ≤ Eframe → ∀ center : Space,
      ∀ (w : Packet), w ∈ packetFourierBand K → ∀ (Ψ : V → C³), Continuous Ψ → Ψ =ᵐ[vol] (w : V → C³) →
      let χS := χ ∘ chart.symm
      let ΨS (x : Space) := complexPacketRealVelocity (Ψ (chart.symm x))
      let low := parabolicAffineRemainderDrift scale e
        (periodicLowFrequencyVelocity M (fun x => u (x, t))) center
      let Φ := affineCutoffShellVelocityDetector e ν χS low ΨS
      let φ (i : Fin 3) (x : Space) := e (Φ x) i
      (∑ i : Fin 3, (2 * (∫ x, ‖φ i x‖) ^ 2 + ∫ x, ‖φ i x‖ ^ 2)) ≤ C * ‖w‖ ^ 2 := by
  let χS := χ ∘ chart.symm
  have hχS : ContDiff ℝ ∞ χS := hχ.comp chart.symm.contDiff
  have hχc : HasCompactSupport χS := hc.comp_homeomorph chart.symm.toHomeomorph
  have hgrad : ContDiff ℝ ∞ (fderiv ℝ χS) := hχS.fderiv_right (by simp)
  have hess : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ χS)) := hgrad.fderiv_right (by simp)
  obtain ⟨G₀, hG₀⟩ := hχc.exists_bound_of_continuousOn hgrad.continuous.continuousOn
  let Hessian : Space → (Space →L[ℝ] (Space →L[ℝ] ℝ)) := fderiv ℝ (fderiv ℝ χS)
  have hHess : Continuous Hessian := hess.continuous
  let Hsize (x : Space) : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, ‖Hessian x (basis i) (basis j)‖
  have hHcont : Continuous Hsize := by
    apply continuous_finset_sum
    intro i _
    apply continuous_finset_sum
    intro j _
    exact ((hHess.clm_apply continuous_const).clm_apply continuous_const).norm
  obtain ⟨H₀, hHraw⟩ := hχc.exists_bound_of_continuousOn hHcont.continuousOn
  have hH₀ (x : Space) (hx : x ∈ tsupport χS) : ‖fderiv ℝ (fderiv ℝ χS) x‖ ≤ H₀ := by
    change ‖Hessian x‖ ≤ H₀
    calc
      _ ≤ ∑ i : Fin 3, ‖Hessian x (basis i)‖ := opNorm_space_le_sum_basis _
      _ ≤ Hsize x := Finset.sum_le_sum fun i _ => opNorm_space_le_sum_basis _
      _ = ‖Hsize x‖ := (Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)).symm
      _ ≤ _ := hHraw x hx
  let Gcut := max G₀ 0
  let Hcut := max H₀ 0
  have hGcut : 0 ≤ Gcut := le_max_right _ _
  have hHcut : 0 ≤ Hcut := le_max_right _ _
  obtain ⟨h, hh, hhess⟩ := hu.exists_euclideanParabolicLowVelocity_hessian_bound (L := Eframe) hν hE
  let H := h * cutCap ^ (7 / 2 : ℝ)
  let Q := H * R ^ 2
  let Q' := H * R + K₀ * (H * R ^ 2)
  let A := Gcut * Q + ν * (3 * Hcut * Eframe ^ 2)
  let B := 2 * ν * Gcut * Eframe + 2 * Q
  let G := 2 * ν * Hcut * Eframe ^ 2 + (Gcut * Q + 2 * Q')
  let D := max Eframe 1
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hQ' : 0 ≤ Q' := by dsimp only [Q']; positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  obtain ⟨C, hC, hprofile⟩ := exists_affineShellVelocityDetector_profile_energy_le_packetNorm
    hK hr hball χ hχ hc hE hA hB hG (D := D)
  refine ⟨C, hC, ?_⟩
  intro t ht scale hscale M hM hMcut e he hei center w hw Ψ hΨ hrep
  let a : ℝ := scale
  let v (x : Space) := u (x, t)
  have ha : 0 < a := zero_lt_one.trans_le hscale
  have hMpow : M ^ (7 / 2 : ℝ) ≤ cutCap ^ (7 / 2 : ℝ) * (a ^ (5 / 9 : ℝ)) ^ (7 / 2 : ℝ) := by
    rw [← Real.mul_rpow hcut (by positivity)]
    exact Real.rpow_le_rpow (zero_le_one.trans hM) hMcut (by norm_num)
  have hpow : a⁻¹ ^ (3 : ℕ) * (a ^ (5 / 9 : ℝ)) ^ (7 / 2 : ℝ) = a ^ (-(19 / 18 : ℝ)) := by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg ha.le, ← Real.rpow_mul ha.le, ← Real.rpow_add ha]
    norm_num
  have hdecay : a ^ (-(19 / 18 : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg ha.le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hscale (by norm_num))
  have hhcut (y : V) (_ : y ∈ Metric.closedBall 0 R) : ‖fderiv ℝ (fderiv ℝ
      (euclideanParabolicLowVelocity a e (periodicLowFrequencyVelocity M v) center)) y‖ ≤ H := by
    calc
      _ ≤ h * (a⁻¹ ^ 3 * M ^ (7 / 2 : ℝ)) := hhess t ht a ha M hM e he hei center y
      _ ≤ h * (a⁻¹ ^ 3 * (cutCap ^ (7 / 2 : ℝ) * (a ^ (5 / 9 : ℝ)) ^ (7 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMpow (by positivity)) hh
      _ = H * a ^ (-(19 / 18 : ℝ)) := by rw [← hpow]; dsimp only [H]; ring
      _ ≤ _ := mul_le_of_le_one_right hH hdecay
  have hq := (hu.periodicLowCutoffTaylorCoefficients_bounds_of_hessian ht scale e center χ hχ hc
    hH hR hK₀ hχ₁ hχ' hsupp hhcut).1
  have hq' (i : Fin 3) (y : V) := periodicLowCutoffTaylorCoefficients_gradient_bound_of_hessian
    a M e center v χ hχ hc hH hR hK₀ hχ₁ hχ' hsupp hhcut i i y
  obtain ⟨ha', hb', hg', hd'⟩ := affineCutoffShellVelocity_coefficients_le_cutoffTaylor χ hχ hc hχ₁
    a M ν hν e center v hGcut hHcut hE hQ hQ' hei
    (fun x hx => (hG₀ x hx).trans (le_max_left _ _))
    (fun x hx => (hH₀ x hx).trans (le_max_left _ _)) hq hq'
  have hlow : ContDiff ℝ 1 (parabolicAffineRemainderDrift a e (periodicLowFrequencyVelocity M v) center) :=
    contDiff_parabolicAffineRemainderDrift a e ((smooth_periodicLowFrequencyVelocity M v).of_le (by simp)) center
  exact hprofile e he ν _ hlow ha' hb' hg' hd' w hw Ψ hΨ hrep

end NavierStokes
