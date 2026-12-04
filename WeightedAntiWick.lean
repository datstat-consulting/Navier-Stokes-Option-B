import AffineBesselTime
import Mathlib.Topology.UniformSpace.Ascoli

/-!
# Weighted short-time Fourier analysis

The Sobolev weight at the center frequency is controlled by the
Sobolev weight at the signal frequency times a polynomial window
moment. This estimate is independent of a frequency cutoff.
-/

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace NNReal SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev phaseVolume := (volume : Measure V).prod (volume : Measure V)

private theorem weight_mul_opposite (s : ℝ) (ξ : V) :
    annularSobolevWeight s ξ * annularSobolevWeight (-s) ξ = 1 := by
  rw [← annularSobolevWeight_add, add_neg_cancel, annularSobolevWeight_zero]

private theorem exists_stft_weight_ratio_le (s : ℝ) :
    ∃ (m : ℕ) (A : ℝ), 0 ≤ A ∧ ∀ ξ η : V,
      annularSobolevWeight s ξ ≤ A * (1 + ‖η - ξ‖ ^ m) * annularSobolevWeight s η := by
  by_cases hs : 0 ≤ s
  · obtain ⟨m, hm⟩ := annularSobolevWeight_le_pow s
    refine ⟨m, 2 ^ (s / 2) * 2 ^ m, by positivity, fun ξ η => ?_⟩
    rw [norm_sub_rev]
    exact (div_le_iff₀ (annularSobolevWeight_pos s η)).mp (annularSobolevWeight_ratio_le hs m hm ξ η)
  · have hs' : 0 ≤ -s := neg_nonneg.mpr (le_of_not_ge hs)
    obtain ⟨m, hm⟩ := annularSobolevWeight_le_pow (-s)
    refine ⟨m, 2 ^ (-s / 2) * 2 ^ m, by positivity, fun ξ η => ?_⟩
    apply (div_le_iff₀ (annularSobolevWeight_pos s η)).mp
    have hr : annularSobolevWeight s ξ / annularSobolevWeight s η =
        annularSobolevWeight (-s) η / annularSobolevWeight (-s) ξ := by
      apply (div_eq_div_iff (annularSobolevWeight_pos s η).ne'
        (annularSobolevWeight_pos (-s) ξ).ne').2
      rw [weight_mul_opposite s ξ, mul_comm, weight_mul_opposite s η]
    rw [hr]
    exact annularSobolevWeight_ratio_le hs' m hm η ξ

private theorem eLpNorm_two_phase_eq {G : Type*} [NormedAddCommGroup G] (g : V × V → G) :
    eLpNorm g 2 phaseVolume = (∫⁻ x, ‖g x‖ₑ ^ (2 : ℕ) ∂phaseVolume) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by finiteness)]
  have h : (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) := by norm_num
  simp only [h, ENNReal.rpow_natCast]
  rfl

private theorem lintegral_sq_norm_signal (z : SignalL2 V) :
    (∫⁻ η, ‖z η‖ₑ ^ (2 : ℕ)) = ENNReal.ofReal ‖z‖ ^ (2 : ℕ) := by
  rw [ofReal_norm, Lp.enorm_def, eLpNorm_two_cutoff_eq, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private theorem enorm_sq_of_real_mul {c : ℝ} (hc : 0 ≤ c) (z : ℂ) :
    ‖(c : ℂ) * z‖ₑ ^ (2 : ℕ) = ENNReal.ofReal c ^ (2 : ℕ) * ‖z‖ₑ ^ (2 : ℕ) := by
  rw [← ofReal_norm, norm_mul, Complex.norm_of_nonneg hc, ENNReal.ofReal_mul hc, ofReal_norm, mul_pow]

private noncomputable def windowMoment (φ : 𝓢(V, ℂ)) (m : ℕ) (z : V) : ℝ :=
  (1 + ‖z‖ ^ m) * ‖φ z‖

private theorem continuous_windowMoment (φ : 𝓢(V, ℂ)) (m : ℕ) : Continuous (windowMoment φ m) :=
  (continuous_const.add (continuous_norm.pow m)).mul φ.continuous.norm

private theorem memLp_windowMoment (φ : 𝓢(V, ℂ)) (m : ℕ) :
    MemLp (windowMoment φ m) 2 (volume : Measure V) := by
  let B := SchwartzMap.seminorm ℂ 0 0 φ + SchwartzMap.seminorm ℂ m 0 φ
  have hB : 0 ≤ B := add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
  have hpos (z : V) : 0 ≤ windowMoment φ m z := by unfold windowMoment; positivity
  have hbound (z : V) : windowMoment φ m z ≤ B := by
    simpa only [windowMoment, add_mul, one_mul, B] using
      add_le_add (φ.norm_le_seminorm ℂ z) (φ.norm_pow_mul_le_seminorm ℂ m z)
  have hI : Integrable (windowMoment φ m) (volume : Measure V) := by
    refine ((φ.integrable (μ := (volume : Measure V))).norm.add
      (φ.integrable_pow_mul volume m)).congr (Eventually.of_forall fun x => ?_)
    change ‖φ x‖ + ‖x‖ ^ m * ‖φ x‖ = windowMoment φ m x
    rw [windowMoment, add_mul, one_mul]
  have hm := (continuous_windowMoment φ m).aestronglyMeasurable (μ := (volume : Measure V))
  apply (memLp_two_iff_integrable_sq_norm hm).2
  refine ((hI.const_mul B).norm).mono' ((continuous_windowMoment φ m).norm.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (hpos z),
    Real.norm_of_nonneg (mul_nonneg hB (hpos z)), pow_two]
  exact mul_le_mul_of_nonneg_right (hbound z) (hpos z)

private theorem lintegral_sq_windowMoment (φ : 𝓢(V, ℂ)) (m : ℕ) :
    (∫⁻ z, ‖windowMoment φ m z‖ₑ ^ (2 : ℕ)) =
      ENNReal.ofReal (eLpNorm (windowMoment φ m) 2 volume).toReal ^ (2 : ℕ) := by
  rw [ENNReal.ofReal_toReal (memLp_windowMoment φ m).eLpNorm_lt_top.ne, eLpNorm_two_cutoff_eq,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private theorem lintegral_sq_weighted_shortTimeFourier (ψ f : 𝓢(V, ℂ)) (s : ℝ) :
    (∫⁻ z, ‖(annularSobolevWeight s z.2 : ℂ) * shortTimeFourier ψ f z‖ₑ ^ (2 : ℕ) ∂phaseVolume) =
      ∫⁻ η : V, ‖(𝓕 f : 𝓢(V, ℂ)) η‖ₑ ^ (2 : ℕ) *
        ∫⁻ ξ : V, ENNReal.ofReal (annularSobolevWeight s ξ) ^ (2 : ℕ) *
          ‖(𝓕 ψ : 𝓢(V, ℂ)) (η - ξ)‖ₑ ^ (2 : ℕ) := by
  let w (ξ : V) := ENNReal.ofReal (annularSobolevWeight s ξ) ^ (2 : ℕ)
  let p (η : V) := ‖(𝓕 f : 𝓢(V, ℂ)) η‖ₑ ^ (2 : ℕ)
  let q (z : V) := ‖(𝓕 ψ : 𝓢(V, ℂ)) z‖ₑ ^ (2 : ℕ)
  let g (z : V × V) := (annularSobolevWeight s z.2 : ℂ) * shortTimeFourier ψ f z
  have hg : Measurable g := (Complex.continuous_ofReal.measurable.comp
    ((continuous_annularSobolevWeight s).measurable.comp measurable_snd)).mul (measurable_shortTimeFourier ψ f)
  have hw : Measurable w := ((continuous_annularSobolevWeight s).measurable.ennreal_ofReal).pow_const _
  have hp : Measurable p := ((𝓕 f : 𝓢(V, ℂ)).continuous.measurable.enorm).pow_const _
  have hq : Measurable q := ((𝓕 ψ : 𝓢(V, ℂ)).continuous.measurable.enorm).pow_const _
  change (∫⁻ z, ‖g z‖ₑ ^ (2 : ℕ) ∂phaseVolume) = ∫⁻ η, p η * ∫⁻ ξ, w ξ * q (η - ξ)
  rw [lintegral_prod_symm _ (hg.enorm.pow_const _).aemeasurable]
  calc
    _ = ∫⁻ ξ : V, w ξ * ∫⁻ η : V, p η * q (η - ξ) := by
      apply lintegral_congr
      intro ξ
      have ht : Measurable (fun y : V => ‖shortTimeFourier ψ f (y, ξ)‖ₑ ^ (2 : ℕ)) :=
        (((measurable_shortTimeFourier ψ f).comp (measurable_id.prodMk measurable_const)).enorm).pow_const _
      rw [← lintegral_sq_shortTimeFourier_frequencyFiber]
      exact (lintegral_congr (fun y => enorm_sq_of_real_mul (annularSobolevWeight_pos _ _).le _)).trans
        (lintegral_const_mul (w ξ) ht)
    _ = ∫⁻ ξ : V, ∫⁻ η : V, p η * (w ξ * q (η - ξ)) := by
      apply lintegral_congr
      intro ξ
      have ht : Measurable (fun η : V => p η * q (η - ξ)) :=
        hp.mul (hq.comp (measurable_id.sub measurable_const))
      exact (lintegral_const_mul (w ξ) ht).symm.trans (lintegral_congr fun η => by ac_rfl)
    _ = ∫⁻ η : V, ∫⁻ ξ : V, p η * (w ξ * q (η - ξ)) :=
      lintegral_lintegral_swap ((hp.comp measurable_snd).mul
        ((hw.comp measurable_fst).mul (hq.comp (measurable_snd.sub measurable_fst)))).aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro η
      have ht : Measurable (fun ξ : V => w ξ * q (η - ξ)) :=
        hw.mul (hq.comp (measurable_const.sub measurable_id))
      exact lintegral_const_mul (p η) ht

/-- Weighted analysis of a Schwartz signal is bounded by its Bessel
    coordinate in the same order. Both positive and negative orders use
    a fixed polynomial moment of the window spectrum. -/
theorem exists_weighted_shortTimeFourier_bound (ψ : 𝓢(V, ℂ)) (s : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ (f : 𝓢(V, ℂ)) (z : SignalL2 V),
      RepresentsFourierSobolev s (f.toLp 2 volume) z →
      ∃ G : PhaseL2 V,
        (G : V × V → ℂ) =ᵐ[phaseVolume]
          (fun p => (annularSobolevWeight s p.2 : ℂ) * shortTimeFourier ψ f p) ∧
        ‖G‖ ≤ C * ‖z‖ := by
  obtain ⟨m, A, hA, hratio⟩ := exists_stft_weight_ratio_le s
  let φ : 𝓢(V, ℂ) := 𝓕 ψ
  let B := (eLpNorm (windowMoment φ m) 2 (volume : Measure V)).toReal
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  let C := A * B
  have hC : 0 ≤ C := mul_nonneg hA hB
  refine ⟨C, hC, fun f z hz => ?_⟩
  let g (p : V × V) := (annularSobolevWeight s p.2 : ℂ) * shortTimeFourier ψ f p
  let w (ξ : V) := ENNReal.ofReal (annularSobolevWeight s ξ) ^ (2 : ℕ)
  have hb (η : V) : (∫⁻ ξ : V, w ξ * ‖φ (η - ξ)‖ₑ ^ (2 : ℕ)) ≤ ENNReal.ofReal C ^ (2 : ℕ) * w η := by
    have hm := (continuous_windowMoment φ m).measurable.enorm.pow_const (2 : ℕ)
    calc
      _ ≤ ∫⁻ ξ : V, (ENNReal.ofReal A ^ (2 : ℕ) * w η) * ‖windowMoment φ m (η - ξ)‖ₑ ^ (2 : ℕ) := by
        apply lintegral_mono
        intro ξ
        have h := mul_le_mul_of_nonneg_right (hratio ξ η) (norm_nonneg (φ (η - ξ)))
        have h' : annularSobolevWeight s ξ * ‖φ (η - ξ)‖ ≤
            A * annularSobolevWeight s η * windowMoment φ m (η - ξ) :=
          h.trans_eq (by unfold windowMoment; ring)
        have hs := pow_le_pow_left' (ENNReal.ofReal_le_ofReal h') 2
        have hn : 0 ≤ windowMoment φ m (η - ξ) := by unfold windowMoment; positivity
        simpa only [w, ENNReal.ofReal_mul (annularSobolevWeight_pos _ _).le,
          ENNReal.ofReal_mul (mul_nonneg hA (annularSobolevWeight_pos _ _).le),
          ENNReal.ofReal_mul hA, ← ofReal_norm, Real.norm_of_nonneg hn, mul_pow] using hs
      _ = (ENNReal.ofReal A ^ (2 : ℕ) * w η) * ENNReal.ofReal B ^ (2 : ℕ) := by
        have ht : Measurable (fun ξ : V => ‖windowMoment φ m (η - ξ)‖ₑ ^ (2 : ℕ)) :=
          hm.comp (measurable_const.sub measurable_id)
        rw [lintegral_const_mul _ ht]
        congr 1
        exact (((volume : Measure V).measurePreserving_sub_left η).lintegral_comp hm).trans
          (lintegral_sq_windowMoment φ m)
      _ = _ := by unfold C; rw [ENNReal.ofReal_mul hA, mul_pow]; ac_rfl
  have hZ : (z : V → ℂ) =ᵐ[volume]
      fun η => (annularSobolevWeight s η : ℂ) * (𝓕 f : 𝓢(V, ℂ)) η := by
    have hf := (𝓕 f : 𝓢(V, ℂ)).coeFn_toLp 2 (volume : Measure V)
    rw [← SchwartzMap.toLp_fourier_eq f] at hf
    filter_upwards [hz, hf] with η hzη hfη
    simpa only [Complex.real_smul, hfη] using hzη
  have hmass : (∫⁻ p, ‖g p‖ₑ ^ (2 : ℕ) ∂phaseVolume) ≤ ENNReal.ofReal (C * ‖z‖) ^ (2 : ℕ) := by
    rw [lintegral_sq_weighted_shortTimeFourier ψ f s]
    calc
      _ ≤ ∫⁻ η : V, ENNReal.ofReal C ^ (2 : ℕ) *
          (w η * ‖(𝓕 f : 𝓢(V, ℂ)) η‖ₑ ^ (2 : ℕ)) := by
        apply lintegral_mono
        intro η
        exact (mul_le_mul_right (hb η) _).trans_eq (by ac_rfl)
      _ = ∫⁻ η : V, ENNReal.ofReal C ^ (2 : ℕ) * ‖z η‖ₑ ^ (2 : ℕ) := by
        apply lintegral_congr_ae
        filter_upwards [hZ] with η hη
        rw [hη, enorm_sq_of_real_mul (annularSobolevWeight_pos _ _).le]
      _ = _ := by
        calc
          _ = ENNReal.ofReal C ^ (2 : ℕ) * ∫⁻ η : V, ‖z η‖ₑ ^ (2 : ℕ) :=
            lintegral_const_mul' _ _ (by finiteness)
          _ = _ := by rw [lintegral_sq_norm_signal, ENNReal.ofReal_mul hC, mul_pow]
  have hgNorm : eLpNorm g 2 phaseVolume ≤ ENNReal.ofReal (C * ‖z‖) := by
    rw [eLpNorm_two_phase_eq]
    refine (ENNReal.rpow_le_rpow hmass (by norm_num)).trans_eq ?_
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hgm : AEStronglyMeasurable g phaseVolume := ((Complex.continuous_ofReal.measurable.comp
    ((continuous_annularSobolevWeight s).measurable.comp measurable_snd)).mul
      (measurable_shortTimeFourier ψ f)).aestronglyMeasurable
  have hg : MemLp g 2 phaseVolume := ⟨hgm, hgNorm.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hg.toLp g, hg.coeFn_toLp, ?_⟩
  rw [Lp.norm_toLp]
  simpa only [ENNReal.toReal_ofReal (mul_nonneg hC (norm_nonneg _))] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hgNorm

end NavierStokes
