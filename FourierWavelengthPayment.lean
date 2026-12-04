import FourierDetectorContinuity
import FourierLattice

/-!
# Wavelength payments for the actual Fourier crossings

The low-input estimate uses the mean-zero velocity and the
inverse-square lattice sum. The high-input estimate uses comparability
of the two inputs at a low output. Together they charge the complete
normalized detector against the physical dissipation.
-/

open Filter MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

noncomputable def fourierCrossingDissipationConstant : ℝ :=
  (36 * 768) * ((26 / (2 * Real.pi) ^ 2) * (1536 / (2 * Real.pi) + 1)) +
    144 * 768 * (1536 / (2 * Real.pi) + 3) ^ 3 / (1536 : ℝ) ^ 2

theorem fourierCrossingDissipationConstant_pos : 0 < fourierCrossingDissipationConstant := by
  unfold fourierCrossingDissipationConstant
  positivity

theorem SolvesOn.velocityFourierCoeff_zero_eq_initial {T ν t : ℝ} {u₀ : Space → Space}
    {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (ht : t ∈ Ico 0 T) :
    velocityFourierCoeff (fun x => u (x, t)) 0 = velocityFourierCoeff u₀ 0 := by
  have h := hu.velocityFourierCoeff_duhamel (r := 0) hν le_rfl ht.1 ht.2 0
  have hzero (c : WaveVector → ComplexVelocity) : fullProjectedConvection c c 0 = 0 := by
    simp only [fullProjectedConvection, convectionSummand, waveDot_zero_mode, zero_smul,
      tsum_zero, smul_zero, lerayMode_zero]
  have hh : heatFactor ν t 0 = 1 := by simp [heatFactor, viscousRate, waveLengthSq]
  have h₁ (v : ComplexVelocity) : (1 : ℝ) • v = v := by
    funext i
    change (1 : ℝ) • v i = v i
    rw [Complex.real_smul, Complex.ofReal_one, one_mul]
  have h₀ (b : ℝ) : b • (0 : ComplexVelocity) = 0 := by
    funext i
    change b • (0 : ℂ) = 0
    simp [Complex.real_smul]
  simp only [hzero, hh, h₁, h₀, intervalIntegral.integral_zero, sub_zero,
    show (fun x => u (x, 0)) = u₀ from funext hu.initial] at h
  exact h

private theorem norm_normalizedLowInputPairing_le_gradient {T ν scale origin τ : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀) (hmean : spatialMean u₀ = 0)
    (hscale : 0 < scale) (hscaleOne : 1 ≤ scale) (ht : physicalTime scale origin τ ∈ Ico 0 T)
    (a : Space) (S : Finset WaveVector) (hS : ∀ k ∈ S, frequencyMagnitude k ≤ 768 * scale)
    (G : ℝ → WaveVector → ComplexVelocity) (hG : ∀ k ∈ S, ‖G τ k‖ ≤ (scale ^ 3)⁻¹) :
    ‖normalizedLowInputPairing S scale origin 1536 u G τ‖ ≤
      (36 * 768) * ((26 / (2 * Real.pi) ^ 2) * (1536 / (2 * Real.pi) + 1)) *
        normalizedGradientIntegral scale origin a (fun _ => 0) (fun _ => ContinuousLinearEquiv.refl ℝ Space) u τ := by
  let w (x : Space) := u (x, physicalTime scale origin τ)
  let c := velocityFourierCoeff w
  let R := 1536 * scale
  let l := lowInputModes R c
  let E := cellIntegral a (gradientSquared w)
  let A := 26 / (2 * Real.pi) ^ 2
  let C := A * (1536 / (2 * Real.pi) + 1)
  have hw : SmoothPeriodicSolenoidal w := hu.smoothPeriodicSolenoidal_slice ht
  have hc0 : c 0 = 0 := by
    rw [show c 0 = velocityFourierCoeff u₀ 0 from hu.velocityFourierCoeff_zero_eq_initial hν ht,
      velocityFourierCoeff_zero hu₀, hmean, map_zero]
  have hc : Summable (fun k => ‖c k‖) := by
    simpa only [c, waveWeight, pow_zero, one_mul] using summable_weighted_velocityFourierCoeff hw 0
  have hl : Summable (fun k => ‖l k‖) :=
    hc.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => by
      dsimp only [l, lowInputModes]
      split <;> simp
  have hR : 0 ≤ R / (2 * Real.pi) := by dsimp [R]; positivity
  have hceil : (⌈R / (2 * Real.pi)⌉₊ : ℝ) ≤ (1536 / (2 * Real.pi) + 1) * scale := calc
    _ ≤ R / (2 * Real.pi) + 1 := (Nat.ceil_lt_add_one hR).le
    _ = (1536 / (2 * Real.pi)) * scale + 1 := by dsimp [R]; ring
    _ ≤ _ := by rw [add_mul, one_mul]; exact add_le_add le_rfl hscaleOne
  have hE : 0 ≤ E := integral_nonneg (gradientSquared_nonneg w)
  have hmass : fourierMass l ^ 2 ≤ (C * scale) * E := by
    refine (lowInput_fourierMass_sq_le_gradient hw.1 hw.2.1 hc0 R a).trans ?_
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hceil (show 0 ≤ A by dsimp [A]; positivity)).trans_eq (by dsimp [C]; ring)) hE
  have hconv : (∑ k ∈ S, ‖fullProjectedConvection l l k‖) ≤ 12 * (768 * scale) * fourierMass l ^ 2 := by
    simpa only [norm_real_smul_complexVelocity, abs_one, one_mul, sq] using
      sum_norm_smul_fullProjectedConvection_le hl hl S (fun _ => (1 : ℝ))
        (C := 768 * scale) (by positivity) (fun k hk => by simpa only [abs_one, one_mul] using hS k hk)
  have hD :
      normalizedGradientIntegral scale origin a (fun _ => 0) (fun _ => ContinuousLinearEquiv.refl ℝ Space) u τ =
        scale⁻¹ * E := by
    rw [normalizedGradientIntegral_refl_eq hu.velocitySmooth hscale ht,
      dissipationDensity_slice (hu.velocitySmooth.differentiableOn (by simp)) ht, one_mul]
  rw [hD]
  calc
    _ ≤ (3 * (scale ^ 3)⁻¹) * ∑ k ∈ S, ‖fullProjectedConvection l l k‖ :=
      norm_fourierOutputPairing_le_of_detector_bound hG
    _ ≤ (3 * (scale ^ 3)⁻¹) * (12 * (768 * scale) * fourierMass l ^ 2) :=
      mul_le_mul_of_nonneg_left hconv (by positivity)
    _ ≤ (3 * (scale ^ 3)⁻¹) * (12 * (768 * scale) * ((C * scale) * E)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmass (by positivity)) (by positivity)
    _ = _ := by
      dsimp only [C, A]
      field_simp [hscale.ne', Real.pi_pos.ne']
      ring

theorem SolvesOn.wavelength_payment_of_fourier_crossing_detector {T ν scale origin r s d : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀) (hmean : spatialMean u₀ = 0)
    (hscaleOne : 1 ≤ scale) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (a : Space)
    (S : Finset WaveVector) (hS : ∀ k ∈ S, frequencyMagnitude k ≤ 768 * scale)
    (G : ℝ → WaveVector → ComplexVelocity) :
    let l := normalizedTime scale origin r
    let b := normalizedTime scale origin s
    (∀ k, Continuous (fun τ => G τ k)) →
    (∀ τ ∈ Icc l b, ∀ k ∈ S, ‖G τ k‖ ≤ (scale ^ 3)⁻¹) →
    (∀ τ ∈ Icc l b, (∑ k ∈ S, ‖G τ k‖) ≤ (1536 / (2 * Real.pi) + 3) ^ 3) →
    d ≤ ‖∫ τ in Ioc l b, normalizedConvectionPairing S scale origin u G τ‖ →
    (ν * d / fourierCrossingDissipationConstant) * scale⁻¹ ≤
      (dissipationMeasure T ν a u (Ioc r s)).toReal := by
  intro l b hG hmode hsum hcharge
  let I := Ioc l b
  let F := normalizedConvectionPairing S scale origin u G
  let D := normalizedGradientIntegral scale origin a (fun _ => 0)
    (fun _ => ContinuousLinearEquiv.refl ℝ Space) u
  let C := fourierCrossingDissipationConstant
  have hscale : 0 < scale := zero_lt_one.trans_le hscaleOne
  have hF := (hu.integrableOn_normalizedConvectionPairings (origin := origin) (ratio := 1536)
    hscale.ne' hr hs S G (fun k _ => (hG k).continuousOn)).1
  have hD := normalizedGradientIntegral_integrableOn_refl (origin := origin) hu.velocitySmooth hscale hr hrs hs a (fun _ => 0)
  have hpoint : ∀ᵐ τ ∂volume.restrict I, ‖F τ‖ ≤ C * D τ := by
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Ioc)] with τ hτ
    have ht := physicalTime_mem_Ico hscale.ne' hr hs (Ioc_subset_Icc_self hτ)
    have hlow := norm_normalizedLowInputPairing_le_gradient hu hν hu₀ hmean hscale hscaleOne ht a S hS G
      (hmode τ (Ioc_subset_Icc_self hτ))
    have hhigh := norm_normalizedHighInputPairing_le hu hscale (by norm_num : (0 : ℝ) < 1536)
      (by norm_num : (0 : ℝ) ≤ 768) (by norm_num) S hS G ht (hsum τ (Ioc_subset_Icc_self hτ)) a
    change ‖normalizedConvectionPairing S scale origin u G τ‖ ≤ C * D τ
    rw [normalizedConvectionPairing_eq_low_add_high (ratio := 1536) hu ht S G]
    exact ((norm_add_le _ _).trans (add_le_add hlow hhigh)).trans_eq (by dsimp [C, D, fourierCrossingDissipationConstant]; ring)
  have hscaled : d ≤ C * scale * ((dissipationMeasure T ν a u (Ioc r s)).toReal / ν) := calc
    _ ≤ ‖∫ τ in I, F τ‖ := hcharge
    _ ≤ ∫ τ in I, ‖F τ‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ τ in I, C * D τ := integral_mono_ae hF.norm (hD.const_mul C) hpoint
    _ = _ := by
      rw [integral_const_mul, normalizedDissipation_integral_eq_refl hu.velocitySmooth hν hscale hr hrs hs a (fun _ => 0)]
      exact (mul_assoc _ _ _).symm
  have hpos : 0 < C * scale := mul_pos fourierCrossingDissipationConstant_pos hscale
  have hpay := (le_div_iff₀ hν).mp ((div_le_iff₀ hpos).mpr (hscaled.trans_eq (mul_comm _ _)))
  convert hpay using 1
  field_simp [hscale.ne', fourierCrossingDissipationConstant_pos.ne', show C ≠ 0 from fourierCrossingDissipationConstant_pos.ne']
  ring

end NavierStokes
