import ShellConvection
import SourcePayment
import Restart

/-!
# Physical payment for high-input convection at a fixed output band

The output detector is a finite Fourier sum. Input frequencies are cut in
physical coordinates, and the pairing is integrated in the normalized clock.
The derivative gain at the high inputs gives the factor `ratio²` in the
physical payment.
-/

open Filter MeasureTheory Set
open scoped ContDiff ComplexConjugate

namespace NavierStokes

noncomputable def fourierOutputPairing (S : Finset WaveVector)
    (a z : WaveVector → ComplexVelocity) : ℂ := ∑ k ∈ S, ∑ i : Fin 3, a k i * conj (z k i)

theorem fourierOutputPairing_add (S : Finset WaveVector) (a b z : WaveVector → ComplexVelocity) :
    fourierOutputPairing S (a + b) z = fourierOutputPairing S a z + fourierOutputPairing S b z := by
  simp only [fourierOutputPairing, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem norm_fourierOutputPairing_le_sum {S : Finset WaveVector} (a z : WaveVector → ComplexVelocity) :
    ‖fourierOutputPairing S a z‖ ≤ ∑ k ∈ S, 3 * (‖a k‖ * ‖z k‖) := by
  have hcoord (k : WaveVector) : ‖∑ i : Fin 3, a k i * conj (z k i)‖ ≤ 3 * (‖a k‖ * ‖z k‖) := by
    calc
      _ ≤ ∑ i : Fin 3, ‖a k i * conj (z k i)‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin 3, ‖a k‖ * ‖z k‖ := Finset.sum_le_sum fun i _ => by
        rw [norm_mul, Complex.norm_conj]
        exact mul_le_mul (norm_le_pi_norm (a k) i) (norm_le_pi_norm (z k) i)
          (norm_nonneg _) (norm_nonneg _)
      _ = _ := by simp [nsmul_eq_mul]
  calc
    _ ≤ ∑ k ∈ S, ‖∑ i : Fin 3, a k i * conj (z k i)‖ := norm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum fun k _ => hcoord k

private theorem norm_fourierOutputPairing_le {S : Finset WaveVector} {a z : WaveVector → ComplexVelocity}
    {C : ℝ} (hC : ∀ k ∈ S, ‖a k‖ ≤ C) : ‖fourierOutputPairing S a z‖ ≤ (3 * C) * ∑ k ∈ S, ‖z k‖ := by
  calc
    _ ≤ ∑ k ∈ S, 3 * (‖a k‖ * ‖z k‖) := norm_fourierOutputPairing_le_sum a z
    _ ≤ ∑ k ∈ S, (3 * C) * ‖z k‖ := Finset.sum_le_sum fun k hk => by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hC k hk) (norm_nonneg _)) (by norm_num)
    _ = _ := (Finset.mul_sum _ _ _).symm

theorem norm_fourierOutputPairing_le_of_detector_bound {S : Finset WaveVector}
    {a z : WaveVector → ComplexVelocity} {C : ℝ} (hC : ∀ k ∈ S, ‖z k‖ ≤ C) :
    ‖fourierOutputPairing S a z‖ ≤ (3 * C) * ∑ k ∈ S, ‖a k‖ := by
  calc
    _ ≤ ∑ k ∈ S, 3 * (‖a k‖ * ‖z k‖) := norm_fourierOutputPairing_le_sum a z
    _ ≤ ∑ k ∈ S, (3 * C) * ‖a k‖ := Finset.sum_le_sum fun k hk => by
      rw [mul_assoc, mul_comm C]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC k hk) (norm_nonneg _)) (by norm_num)
    _ = _ := (Finset.mul_sum _ _ _).symm

noncomputable def normalizedHighInputPairing (S : Finset WaveVector) (scale origin ratio : ℝ)
    (u : Velocity) (G : ℝ → WaveVector → ComplexVelocity) (τ : ℝ) : ℂ :=
  fourierOutputPairing S
    (highInputConvection (ratio * scale) (velocityFourierCoeff (fun x => u (x, physicalTime scale origin τ)))) (G τ)

theorem norm_normalizedHighInputPairing_le {T ν scale origin ratio B K : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hscale : 0 < scale) (hratio : 0 < ratio) (hB : 0 ≤ B) (hsep : 2 * B ≤ ratio)
    (S : Finset WaveVector) (hS : ∀ k ∈ S, frequencyMagnitude k ≤ B * scale)
    (G : ℝ → WaveVector → ComplexVelocity) {τ : ℝ} (ht : physicalTime scale origin τ ∈ Ico 0 T)
    (hG : (∑ k ∈ S, ‖G τ k‖) ≤ K) (a : Space) :
    ‖normalizedHighInputPairing S scale origin ratio u G τ‖ ≤
      (144 * B * K / ratio ^ 2) * normalizedGradientIntegral scale origin a (fun _ => 0)
        (fun _ => ContinuousLinearEquiv.refl ℝ Space) u τ := by
  let w (x : Space) := u (x, physicalTime scale origin τ)
  let c := velocityFourierCoeff w
  let E := cellIntegral a (gradientSquared w)
  let R := ratio * scale
  have hw : SmoothPeriodicSolenoidal w := hu.smoothPeriodicSolenoidal_slice ht
  have ha : Summable (fun k => ‖c k‖) := by
    simpa only [c, waveWeight, pow_zero, one_mul] using summable_weighted_velocityFourierCoeff hw 0
  obtain ⟨hgrad, hE⟩ := modeGradientPower_of_velocity hw.1 hw.2.1 a
  have hEn : 0 ≤ E := integral_nonneg (gradientSquared_nonneg w)
  let C := (48 * (B * scale) / R ^ 2) * E
  have hC (k : WaveVector) (hk : k ∈ S) : ‖highInputConvection R c k‖ ≤ C := by
    have hk' : 2 * frequencyMagnitude k ≤ R := calc
      _ ≤ 2 * (B * scale) := mul_le_mul_of_nonneg_left (hS k hk) (by norm_num)
      _ = (2 * B) * scale := by ring
      _ ≤ R := mul_le_mul_of_nonneg_right hsep hscale.le
    calc
      _ ≤ (48 * frequencyMagnitude k / R ^ 2) * ∑' l, modeGradientPower c l :=
        norm_highInputConvection_le ha hgrad (mul_pos hratio hscale) hk'
      _ ≤ (48 * frequencyMagnitude k / R ^ 2) * E :=
        mul_le_mul_of_nonneg_left hE (div_nonneg (mul_nonneg (by norm_num) (frequencyMagnitude_nonneg _)) (sq_nonneg _))
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hS k hk) (by norm_num)) (sq_nonneg _)) hEn
  calc
    _ ≤ (3 * C) * ∑ k ∈ S, ‖G τ k‖ := norm_fourierOutputPairing_le hC
    _ ≤ (3 * C) * K := mul_le_mul_of_nonneg_left hG (by dsimp [C, R]; positivity)
    _ = (144 * B * K / ratio ^ 2) * (scale⁻¹ * E) := by
      dsimp only [C, R]
      field_simp [hscale.ne', hratio.ne']
      ring
    _ = _ := by
      rw [normalizedGradientIntegral_refl_eq hu.velocitySmooth hscale ht,
        dissipationDensity_slice (hu.velocitySmooth.differentiableOn (by simp)) ht, one_mul]

/-- The exact high-input part of a normalized periodic detector is bounded by physical
    dissipation with the inverse-square frequency-ratio gain. -/
theorem highInputCharge_le_physical_dissipation {T ν scale origin r s ratio B K : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hscale : 0 < scale) (hratio : 0 < ratio) (hB : 0 ≤ B) (hsep : 2 * B ≤ ratio)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (a : Space)
    (S : Finset WaveVector) (hS : ∀ k ∈ S, frequencyMagnitude k ≤ B * scale)
    (G : ℝ → WaveVector → ComplexVelocity) :
    let I := Ioc (normalizedTime scale origin r) (normalizedTime scale origin s)
    let H := normalizedHighInputPairing S scale origin ratio u G
    IntegrableOn H I → (∀ᵐ τ ∂volume.restrict I, (∑ k ∈ S, ‖G τ k‖) ≤ K) →
    ‖∫ τ in I, H τ‖ ≤
      (144 * B * K / ratio ^ 2) * scale * ((dissipationMeasure T ν a u (Ioc r s)).toReal / ν) := by
  intro I H hH hG
  let center : ℝ → Space := fun _ => 0
  let D := normalizedGradientIntegral scale origin a center (fun _ => ContinuousLinearEquiv.refl ℝ Space) u
  let C := 144 * B * K / ratio ^ 2
  have hD := normalizedGradientIntegral_integrableOn_refl (origin := origin) hu.velocitySmooth hscale hr hrs hs a center
  have hbound : (∫ τ in I, ‖H τ‖) ≤ ∫ τ in I, C * D τ := by
    apply integral_mono_ae hH.norm (hD.const_mul C)
    filter_upwards [hG, ae_restrict_mem (show MeasurableSet I from measurableSet_Ioc)] with τ hGτ hτ
    exact norm_normalizedHighInputPairing_le hu hscale hratio hB hsep S hS G
      (physicalTime_mem_Ico hscale.ne' hr hs (Ioc_subset_Icc_self hτ)) hGτ a
  calc
    _ ≤ ∫ τ in I, ‖H τ‖ := norm_integral_le_integral_norm _
    _ ≤ _ := hbound
    _ = _ := by
      rw [integral_const_mul, normalizedDissipation_integral_eq_refl hu.velocitySmooth hν hscale hr hrs hs a center]
      exact (mul_assoc _ _ _).symm

theorem amplified_payment_of_highInput_charge {T ν scale origin r s ratio B K d : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hscale : 0 < scale) (hratio : 0 < ratio) (hB : 0 < B) (hsep : 2 * B ≤ ratio)
    (hK : 0 < K) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (a : Space)
    (S : Finset WaveVector) (hS : ∀ k ∈ S, frequencyMagnitude k ≤ B * scale)
    (G : ℝ → WaveVector → ComplexVelocity) :
    let I := Ioc (normalizedTime scale origin r) (normalizedTime scale origin s)
    let H := normalizedHighInputPairing S scale origin ratio u G
    IntegrableOn H I → (∀ᵐ τ ∂volume.restrict I, (∑ k ∈ S, ‖G τ k‖) ≤ K) →
    d ≤ ‖∫ τ in I, H τ‖ →
    (ν * d * ratio ^ 2 / (144 * B * K)) * scale⁻¹ ≤ (dissipationMeasure T ν a u (Ioc r s)).toReal := by
  intro I H hH hG hcharge
  have h := hcharge.trans (highInputCharge_le_physical_dissipation hu hν hscale hratio hB.le hsep
    hr hrs hs a S hS G hH hG)
  let C := (144 * B * K / ratio ^ 2) * scale
  have hC : 0 < C := by dsimp [C]; positivity
  have hd : d / C ≤ (dissipationMeasure T ν a u (Ioc r s)).toReal / ν :=
    (div_le_iff₀ hC).mpr (h.trans_eq (mul_comm _ _))
  have hpay := (le_div_iff₀ hν).mp hd
  convert hpay using 1
  dsimp [C]
  field_simp [hratio.ne', hscale.ne', hB.ne', hK.ne']

noncomputable def normalizedConvectionPairing (S : Finset WaveVector) (scale origin : ℝ)
    (u : Velocity) (G : ℝ → WaveVector → ComplexVelocity) (τ : ℝ) : ℂ :=
  let c := velocityFourierCoeff (fun x => u (x, physicalTime scale origin τ))
  fourierOutputPairing S (fullProjectedConvection c c) (G τ)

noncomputable def normalizedLowInputPairing (S : Finset WaveVector) (scale origin ratio : ℝ)
    (u : Velocity) (G : ℝ → WaveVector → ComplexVelocity) (τ : ℝ) : ℂ :=
  let c := lowInputModes (ratio * scale) (velocityFourierCoeff (fun x => u (x, physicalTime scale origin τ)))
  fourierOutputPairing S (fullProjectedConvection c c) (G τ)

theorem normalizedConvectionPairing_eq_low_add_high {T ν scale origin ratio τ : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (ht : physicalTime scale origin τ ∈ Ico 0 T) (S : Finset WaveVector)
    (G : ℝ → WaveVector → ComplexVelocity) :
    normalizedConvectionPairing S scale origin u G τ =
      normalizedLowInputPairing S scale origin ratio u G τ +
        normalizedHighInputPairing S scale origin ratio u G τ := by
  let w (x : Space) := u (x, physicalTime scale origin τ)
  let c := velocityFourierCoeff w
  have hw : SmoothPeriodicSolenoidal w := hu.smoothPeriodicSolenoidal_slice ht
  have hc : Summable (fun k => ‖c k‖) := by
    simpa only [c, waveWeight, pow_zero, one_mul] using summable_weighted_velocityFourierCoeff hw 0
  let l := lowInputModes (ratio * scale) c
  let h := highInputConvection (ratio * scale) c
  have heq : fullProjectedConvection c c = fullProjectedConvection l l + h :=
    funext (fullProjectedConvection_eq_low_add_high hc (ratio * scale))
  change fourierOutputPairing S (fullProjectedConvection c c) (G τ) =
    fourierOutputPairing S (fullProjectedConvection l l) (G τ) + fourierOutputPairing S h (G τ)
  rw [heq, fourierOutputPairing_add]

/-- A small high-input budget preserves half of a full convection charge after truncating both
    inputs, with the same output detector and integration interval. -/
theorem lowInputCharge_of_small_high_payment {T ν scale origin r s ratio B K d : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hscale : 0 < scale) (hratio : 0 < ratio) (hB : 0 ≤ B) (hsep : 2 * B ≤ ratio)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (a : Space)
    (S : Finset WaveVector) (hS : ∀ k ∈ S, frequencyMagnitude k ≤ B * scale)
    (G : ℝ → WaveVector → ComplexVelocity) :
    let I := Ioc (normalizedTime scale origin r) (normalizedTime scale origin s)
    let F := normalizedConvectionPairing S scale origin u G
    let H := normalizedHighInputPairing S scale origin ratio u G
    let L := normalizedLowInputPairing S scale origin ratio u G
    IntegrableOn F I → IntegrableOn H I → (∀ᵐ τ ∂volume.restrict I, (∑ k ∈ S, ‖G τ k‖) ≤ K) →
    d ≤ ‖∫ τ in I, F τ‖ →
    (144 * B * K / ratio ^ 2) * scale * ((dissipationMeasure T ν a u (Ioc r s)).toReal / ν) ≤ d / 2 →
    d / 2 ≤ ‖∫ τ in I, L τ‖ := by
  intro I F H L hF hH hG hcharge hsmall
  have hsplit : ∀ᵐ τ ∂volume.restrict I, F τ = L τ + H τ := by
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Ioc)] with τ hτ
    exact normalizedConvectionPairing_eq_low_add_high hu
      (physicalTime_mem_Ico hscale.ne' hr hs (Ioc_subset_Icc_self hτ)) S G
  have hL : IntegrableOn L I := by
    apply (hF.sub hH).congr
    filter_upwards [hsplit] with τ heq
    change F τ - H τ = L τ
    rw [heq, add_sub_cancel_right]
  have hIntegral : (∫ τ in I, F τ) = (∫ τ in I, L τ) + ∫ τ in I, H τ :=
    (integral_congr_ae hsplit).trans (integral_add hL hH)
  have hhigh := (highInputCharge_le_physical_dissipation hu hν hscale hratio hB hsep
    hr hrs hs a S hS G hH hG).trans hsmall
  rw [hIntegral] at hcharge
  linarith [hcharge.trans (norm_add_le (∫ τ in I, L τ) (∫ τ in I, H τ))]

/-- Under a fixed payment budget, the retained physical input cutoff is
    `C * scale * Real.sqrt scale`. -/
theorem lowInputCharge_at_power_cutoff {T ν scale origin r s B K d C ε : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hscale : 1 ≤ scale) (hB : 0 < B) (hsep : 2 * B ≤ C) (hK : 0 < K)
    (hcut : 288 * B * K * ε ≤ d * ν * C ^ 2)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (a : Space)
    (S : Finset WaveVector) (hS : ∀ k ∈ S, frequencyMagnitude k ≤ B * scale)
    (G : ℝ → WaveVector → ComplexVelocity) :
    let I := Ioc (normalizedTime scale origin r) (normalizedTime scale origin s)
    let ratio := C * Real.sqrt scale
    let F := normalizedConvectionPairing S scale origin u G
    let H := normalizedHighInputPairing S scale origin ratio u G
    let L := normalizedLowInputPairing S scale origin ratio u G
    IntegrableOn F I → IntegrableOn H I → (∀ᵐ τ ∂volume.restrict I, (∑ k ∈ S, ‖G τ k‖) ≤ K) →
    d ≤ ‖∫ τ in I, F τ‖ → (dissipationMeasure T ν a u (Ioc r s)).toReal ≤ ε →
    d / 2 ≤ ‖∫ τ in I, L τ‖ := by
  intro I ratio F H L hF hH hG hcharge hphysical
  have hscalePos : 0 < scale := zero_lt_one.trans_le hscale
  have hC : 0 < C := (mul_pos (by norm_num) hB).trans_le hsep
  have hroot : 1 ≤ Real.sqrt scale :=
    (Real.le_sqrt zero_le_one hscalePos.le).mpr (by simpa using hscale)
  have hratio : 0 < ratio := mul_pos hC (Real.sqrt_pos.2 hscalePos)
  have hsep' : 2 * B ≤ ratio := hsep.trans (le_mul_of_one_le_right hC.le hroot)
  refine lowInputCharge_of_small_high_payment hu hν hscalePos hratio hB.le hsep'
    hr hrs hs a S hS G hF hH hG hcharge ?_
  let P := (dissipationMeasure T ν a u (Ioc r s)).toReal
  have hfactor : (144 * B * K / ratio ^ 2) * scale * (P / ν) = (144 * B * K * P) / (ν * C ^ 2) := by
    dsimp only [ratio]
    rw [mul_pow, Real.sq_sqrt hscalePos.le]
    field_simp [hscalePos.ne', hν.ne', hC.ne']
  change (144 * B * K / ratio ^ 2) * scale * (P / ν) ≤ d / 2
  rw [hfactor]
  apply (div_le_iff₀ (mul_pos hν (sq_pos_of_pos hC))).mpr
  have hP := mul_le_mul_of_nonneg_left hphysical (show 0 ≤ 288 * B * K by positivity)
  nlinarith only [hcut, hP]

end NavierStokes
