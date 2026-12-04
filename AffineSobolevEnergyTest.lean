import AntiWickFrequencyTail
import AffineEnergyResidual

/-!
# Sobolev control of the affine energy test

The weighted Fourier spectrum is an isometric coordinate for the Bessel
test space. A time bound in order zero and a square-integrable bound in
order at least twice the test order give the fourth-power time estimate
needed to pair the energy test with the residual.
-/

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "L²" F:max => Lp F 2 (volume : Measure V)

theorem annularSobolevWeight_pos (s : ℝ) (ξ : V) : 0 < annularSobolevWeight s ξ := by
  unfold annularSobolevWeight
  positivity

theorem annularSobolevWeight_add (s t : ℝ) (ξ : V) :
    annularSobolevWeight (s + t) ξ = annularSobolevWeight s ξ * annularSobolevWeight t ξ := by
  unfold annularSobolevWeight
  rw [show (s + t) / 2 = s / 2 + t / 2 by ring, Real.rpow_add (by positivity)]

theorem annularSobolevWeight_mono {s t : ℝ} (h : s ≤ t) (ξ : V) :
    annularSobolevWeight s ξ ≤ annularSobolevWeight t ξ :=
  Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg _))
    (div_le_div_of_nonneg_right h (by norm_num))

@[simp]
theorem annularSobolevWeight_zero (ξ : V) : annularSobolevWeight 0 ξ = 1 := by
  simp [annularSobolevWeight]

section FourierCoordinates

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- A coordinate `z` represents the physical field `u` in order `s` when
    it is the `L²` class of the Bessel-weighted Fourier spectrum. -/
def RepresentsFourierSobolev (s : ℝ) (u z : L² F) : Prop :=
  (z : V → F) =ᵐ[volume] fun ξ => annularSobolevWeight s ξ • (𝓕 u) ξ

theorem RepresentsFourierSobolev.unique {s : ℝ} {u z w : L² F}
    (hz : RepresentsFourierSobolev s u z) (hw : RepresentsFourierSobolev s u w) :
    z = w :=
  Lp.ext (hz.trans hw.symm)

/-- Changing the Fourier coordinate to a lower Sobolev order is a
    contraction. -/
noncomputable def lowerFourierSobolev (s m : ℝ) (hsm : s ≤ m) : L² F →L[ℝ] L² F := by
  let A (ξ : V) := annularSobolevWeight (s - m) ξ • ContinuousLinearMap.id ℝ F
  have hA : AEStronglyMeasurable A volume :=
    ((continuous_annularSobolevWeight (s - m)).smul continuous_const).aestronglyMeasurable
  have hnorm : ∀ᵐ ξ ∂(volume : Measure V), ‖A ξ‖ ≤ 1 := by
    refine Eventually.of_forall fun ξ => ?_
    have hw := (annularSobolevWeight_mono (sub_nonpos.mpr hsm) ξ).trans_eq (annularSobolevWeight_zero ξ)
    dsimp only [A]
    rw [norm_smul, Real.norm_of_nonneg (annularSobolevWeight_pos _ _).le]
    calc
      _ ≤ annularSobolevWeight (s - m) ξ * 1 :=
        mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (annularSobolevWeight_pos _ _).le
      _ ≤ _ := by simpa only [mul_one] using hw
  exact pointwiseL2Operator A hA zero_le_one hnorm

omit [CompleteSpace F] in
theorem coeFn_lowerFourierSobolev (s m : ℝ) (hsm : s ≤ m) (z : L² F) :
    (lowerFourierSobolev s m hsm z : V → F) =ᵐ[volume]
      fun ξ => annularSobolevWeight (s - m) ξ • z ξ := by
  unfold lowerFourierSobolev
  exact coeFn_pointwiseL2Operator _ _ _ z

theorem RepresentsFourierSobolev.lower {s m : ℝ} {u z : L² F} (hsm : s ≤ m)
    (hz : RepresentsFourierSobolev m u z) :
    RepresentsFourierSobolev s u (lowerFourierSobolev s m hsm z) := by
  filter_upwards [coeFn_lowerFourierSobolev s m hsm z, hz] with ξ hξ hrep
  change (lowerFourierSobolev s m hsm z) ξ = annularSobolevWeight s ξ • (𝓕 u) ξ
  rw [hξ, hrep, smul_smul, ← annularSobolevWeight_add, sub_add_cancel]

/-- Realize the Bessel coordinate as a physical `L²` field by undoing
    the Fourier weight. -/
noncomputable def physicalFourierSobolev (s : ℝ) (hs : 0 ≤ s) (z : L² F) : L² F :=
  𝓕⁻ (lowerFourierSobolev 0 s hs z)

theorem fourier_physicalFourierSobolev (s : ℝ) (hs : 0 ≤ s) (z : L² F) :
    𝓕 (physicalFourierSobolev s hs z) = lowerFourierSobolev 0 s hs z :=
  (Lp.fourierTransformₗᵢ V F).apply_symm_apply _

theorem represents_physicalFourierSobolev (s : ℝ) (hs : 0 ≤ s) (z : L² F) :
    RepresentsFourierSobolev s (physicalFourierSobolev s hs z) z := by
  filter_upwards [coeFn_lowerFourierSobolev 0 s hs z] with ξ hξ
  change z ξ = annularSobolevWeight s ξ • (𝓕 (physicalFourierSobolev s hs z)) ξ
  rw [fourier_physicalFourierSobolev, hξ, smul_smul, ← annularSobolevWeight_add,
    show s + (0 - s) = 0 by ring, annularSobolevWeight_zero, one_smul]

theorem RepresentsFourierSobolev.eq_physical {s : ℝ} (hs : 0 ≤ s) {u z : L² F}
    (hu : RepresentsFourierSobolev s u z) : u = physicalFourierSobolev s hs z := by
  have heq : (𝓕 u : L² F) = 𝓕 (physicalFourierSobolev s hs z) := by
    apply Lp.ext
    filter_upwards [hu, represents_physicalFourierSobolev s hs z] with ξ huξ hzξ
    exact (smul_right_injective F (annularSobolevWeight_pos s ξ).ne') (huξ.symm.trans hzξ)
  exact (Lp.fourierTransformₗᵢ V F).injective heq

theorem physicalFourierSobolev_injective (s : ℝ) (hs : 0 ≤ s) :
    Function.Injective (physicalFourierSobolev (F := F) s hs) := by
  intro z w h
  exact (represents_physicalFourierSobolev s hs z).unique (h.symm ▸ represents_physicalFourierSobolev s hs w)

/-- For nonnegative order every square-integrable Fourier coordinate
    represents a unique physical field of that Sobolev class. -/
theorem exists_unique_field_of_fourierSobolev (s : ℝ) (hs : 0 ≤ s) (z : L² F) :
    ∃! u : L² F, RepresentsFourierSobolev s u z :=
  ⟨physicalFourierSobolev s hs z, represents_physicalFourierSobolev s hs z,
    fun _ hv => hv.eq_physical hs⟩

theorem norm_sq_lowerFourierSobolev_le {s m : ℝ} {u z : L² F} (hs : 0 ≤ s) (hm : 2 * s ≤ m)
    (hz : RepresentsFourierSobolev m u z) :
    ‖lowerFourierSobolev s m (by linarith) z‖ ^ 2 ≤ ‖u‖ * ‖z‖ := by
  have hsm : s ≤ m := by linarith
  let w := lowerFourierSobolev s m hsm z
  have hw : RepresentsFourierSobolev s u w := hz.lower hsm
  let v : L² F := 𝓕 u
  have hpoint : ∀ᵐ ξ ∂(volume : Measure V), ‖w ξ‖ ^ 2 ≤ ‖v ξ‖ * ‖z ξ‖ := by
    filter_upwards [hw, hz] with ξ hwξ hzξ
    have hWs : 0 ≤ annularSobolevWeight s ξ := (annularSobolevWeight_pos _ _).le
    have hWm : 0 ≤ annularSobolevWeight m ξ := (annularSobolevWeight_pos _ _).le
    have hweight : annularSobolevWeight s ξ ^ 2 ≤ annularSobolevWeight m ξ := by
      rw [pow_two, ← annularSobolevWeight_add, ← two_mul]
      exact annularSobolevWeight_mono hm ξ
    change ‖w ξ‖ ^ 2 ≤ ‖v ξ‖ * ‖z ξ‖
    rw [hwξ, hzξ, norm_smul, norm_smul, Real.norm_of_nonneg hWs, Real.norm_of_nonneg hWm, mul_pow]
    exact (mul_le_mul_of_nonneg_right hweight (sq_nonneg ‖v ξ‖)).trans_eq (by ring)
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all (volume : Measure V) fun ξ => norm_nonneg (v ξ))
    (ae_of_all (volume : Measure V) fun ξ => norm_nonneg (z ξ))
    (by simpa using (Lp.memLp v).norm) (by simpa using (Lp.memLp z).norm)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, integral_sq_norm_lp_eq,
    Real.sqrt_sq (norm_nonneg v), Real.sqrt_sq (norm_nonneg z)] at hcs
  change ‖w‖ ^ 2 ≤ _
  rw [← integral_sq_norm_lp_eq]
  refine (integral_mono_ae
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w)).mp (Lp.memLp w))
    ((Lp.memLp v).norm.integrable_mul (Lp.memLp z).norm) hpoint).trans ?_
  simpa only [v, Lp.norm_fourier_eq] using hcs

/-- Sobolev interpolation in space gives the fourth-power time bound from
    an essentially bounded `L²` field and a square-integrable upper-order
    Fourier coordinate. -/
theorem memLp_lowerFourierSobolev_four {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s m M : ℝ} (hs : 0 ≤ s) (hm : 2 * s ≤ m) (hM : 0 ≤ M)
    {u z : X → L² F} (hu : ∀ᵐ t ∂μ, ‖u t‖ ≤ M) (hz : MemLp z 2 μ)
    (hrep : ∀ᵐ t ∂μ, RepresentsFourierSobolev m (u t) (z t)) :
    let w (t : X) := lowerFourierSobolev s m (by linarith) (z t)
    MemLp w 4 μ ∧ eLpNorm w 4 μ ^ (2 : ℕ) ≤ ENNReal.ofReal M * eLpNorm z 2 μ := by
  have hsm : s ≤ m := by linarith
  let w (t : X) := lowerFourierSobolev s m hsm (z t)
  have hwm : AEStronglyMeasurable w μ :=
    (lowerFourierSobolev s m hsm).continuous.comp_aestronglyMeasurable hz.aestronglyMeasurable
  have hsq : ∀ᵐ t ∂μ, ‖‖w t‖ ^ (2 : ℕ)‖ ≤ ‖(M • (fun q => ‖z q‖)) t‖ := by
    filter_upwards [hu, hrep] with t ht hrt
    rw [Real.norm_of_nonneg (sq_nonneg _), Pi.smul_apply, norm_smul,
      Real.norm_of_nonneg hM, Real.norm_of_nonneg (norm_nonneg (z t))]
    exact (norm_sq_lowerFourierSobolev_le hs hm hrt).trans
      (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  have hLp : MemLp (fun t => ‖w t‖ ^ (2 : ℕ)) 2 μ :=
    (hz.norm.const_smul M).of_le (hwm.norm.pow 2) hsq
  have hexp : (4 : ℝ≥0∞) / 2 = 2 := by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num]
    exact ENNReal.mul_div_cancel_right (by norm_num) (by simp)
  have hw : MemLp w 4 μ := by
    apply (memLp_norm_rpow_iff (p := 4) (q := 2) hwm (by norm_num) (by simp)).mp
    simpa only [hexp, ENNReal.toReal_ofNat, Real.rpow_two] using hLp
  have heq : eLpNorm (fun t => ‖w t‖ ^ (2 : ℕ)) 2 μ = eLpNorm w 4 μ ^ (2 : ℕ) := by
    have hmul : (2 : ℝ≥0∞) * ENNReal.ofReal ((2 : ℕ) : ℝ) = 4 := by norm_num
    calc
      _ = eLpNorm (fun t => ‖w t‖ ^ ((2 : ℕ) : ℝ)) 2 μ :=
        congrArg (fun f : X → ℝ => eLpNorm f 2 μ) (funext fun t => (Real.rpow_natCast _ 2).symm)
      _ = eLpNorm w (2 * ENNReal.ofReal ((2 : ℕ) : ℝ)) μ ^ ((2 : ℕ) : ℝ) :=
        eLpNorm_norm_rpow (μ := μ) (p := 2) w (by norm_num)
      _ = _ := by rw [hmul]; exact ENNReal.rpow_natCast _ 2
  refine ⟨hw, ?_⟩
  change eLpNorm w 4 μ ^ (2 : ℕ) ≤ _
  rw [← heq]
  have hb := eLpNorm_mono_ae (p := (2 : ℝ≥0∞)) hsq
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hM, eLpNorm_norm] at hb
  exact hb

/-- At fixed localization, the residual acts on the Bessel coordinate of
    the energy test. A vanishing residual and the interpolated time bound
    make its energy work tend to zero. -/
theorem tendsto_energy_residual_fourierSobolev_zero {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s m M B : ℝ} (hs : 0 ≤ s) (hm : 2 * s ≤ m) (hM : 0 ≤ M)
    {u z : ℕ → X → L² F} {R : ℕ → X → L² F →L[ℝ] ℝ}
    (hu : ∀ n, ∀ᵐ t ∂μ, ‖u n t‖ ≤ M) (hz : ∀ n, MemLp (z n) 2 μ)
    (hrep : ∀ n, ∀ᵐ t ∂μ, RepresentsFourierSobolev m (u n t) (z n t))
    (hB : ∀ᶠ n in atTop, (eLpNorm (z n) 2 μ).toReal ≤ B)
    (hR : ∀ n, MemLp (R n) (4 / 3) μ)
    (hlim : Tendsto (fun n => (eLpNorm (R n) (4 / 3) μ).toReal) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ t, R n t (lowerFourierSobolev s m (by linarith) (z n t)) ∂μ) atTop (𝓝 0) := by
  have hsm : s ≤ m := by linarith
  let w (n : ℕ) (t : X) := lowerFourierSobolev s m hsm (z n t)
  have h4 n := memLp_lowerFourierSobolev_four hs hm hM (hu n) (hz n) (hrep n)
  refine tendsto_integral_energy_residual_zero (v := w) (C := Real.sqrt (M * B))
    hR (fun n => (h4 n).1) ?_ hlim
  filter_upwards [hB] with n hn
  have hfin : ENNReal.ofReal M * eLpNorm (z n) 2 μ ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hz n).eLpNorm_lt_top.ne
  have hnorm : (eLpNorm (w n) 4 μ).toReal ^ 2 ≤ M * (eLpNorm (z n) 2 μ).toReal := by
    simpa only [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofReal hM] using
      ENNReal.toReal_mono hfin (h4 n).2
  exact Real.le_sqrt_of_sq_le (hnorm.trans (mul_le_mul_of_nonneg_left hn hM))

end FourierCoordinates

/-- A frequency-supported anti-Wick mask gives a uniform upper Sobolev
    norm for the closure packet. The inner part is a bounded Fourier
    multiplier and the exterior part uses the frequency tail estimate. -/
theorem exists_fourierSobolevCoordinate_shortTimeAntiWick (ψ : 𝓢(V, ℂ)) {K : Set V}
    (hK : IsCompact K) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1) (s : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ (a : V × V → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
      (∀ z, z.2 ∉ K → a z = 0) → ∀ f : SignalL2 V,
        ∃ z : SignalL2 V, RepresentsFourierSobolev s (shortTimeAntiWick ψ hψ a ha ha₁ f) z ∧
          ‖z‖ ≤ C * ‖f‖ := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (continuous_id : Continuous (id : V → V)).continuousOn
  let P := max M 0 + 1
  have hP : 0 < P := by dsimp [P]; positivity
  let p (ξ : V) := max 0 (min 1 (P + 1 - ‖ξ‖))
  have hp : Continuous p :=
    continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm))
  have hpos (ξ : V) : 0 ≤ p ξ := le_max_left _ _
  have hle (ξ : V) : p ξ ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hpB (ξ : V) : |1 - p ξ| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (hle ξ))]
    exact sub_le_self _ (hpos ξ)
  have hpOne {ξ : V} (hξ : ‖ξ‖ ≤ P) : p ξ = 1 := by
    have h : 1 ≤ P + 1 - ‖ξ‖ := by linarith
    simp only [p, min_eq_left h, max_eq_right zero_le_one]
  have hpZero {ξ : V} (hξ : P + 1 ≤ ‖ξ‖) : p ξ = 0 := by
    have h := sub_nonpos.mpr hξ
    simp only [p, min_eq_right (h.trans zero_le_one), max_eq_left h]
  have hgap (ξ η : V) (hη : η ∈ K) (hξ : 1 - p ξ ≠ 0) : 1 ≤ ‖ξ - η‖ := by
    have hfar : P < ‖ξ‖ := lt_of_not_ge fun h => hξ (by rw [hpOne h, sub_self])
    have hηM : ‖η‖ ≤ max M 0 := (hM η hη).trans (le_max_left _ _)
    have htri : ‖ξ‖ ≤ ‖ξ - η‖ + ‖η‖ := by
      simpa only [sub_add_cancel] using norm_add_le (ξ - η) η
    dsimp [P] at hfar
    linarith
  obtain ⟨C, hC, htail⟩ := shortTimeAntiWick_fourier_tail ψ hK hψ zero_le_one 0 s
  obtain ⟨m, hm⟩ := annularSobolevWeight_le_pow s
  let D := (1 + (P + 1)) ^ m
  have hD : 0 < D := by dsimp [D]; positivity
  let b (ξ : V) := annularSobolevWeight s ξ * p ξ
  have hb : Continuous b := (continuous_annularSobolevWeight s).mul hp
  have hbD (ξ : V) : |b ξ| ≤ D := by
    by_cases hξ : P + 1 ≤ ‖ξ‖
    · simp only [b, hpZero hξ, mul_zero, abs_zero]
      exact hD.le
    have hw : 0 ≤ annularSobolevWeight s ξ := (annularSobolevWeight_pos _ _).le
    rw [abs_of_nonneg (show 0 ≤ b ξ from mul_nonneg hw (hpos ξ))]
    calc
      _ ≤ annularSobolevWeight s ξ := mul_le_of_le_one_right hw (hle ξ)
      _ ≤ (1 + ‖ξ‖) ^ m := hm ξ
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) m
  refine ⟨D + C, add_nonneg hD.le hC, fun a ha ha₁ haK f => ?_⟩
  let u := shortTimeAntiWick ψ hψ a ha ha₁ f
  let v : SignalL2 V := 𝓕 u
  let U := boundedRealL2Multiplier (μ := (volume : Measure V)) b hb.measurable hD hbD
  let g (ξ : V) := ((annularSobolevWeight s ξ * (1 - p ξ) : ℝ) : ℂ) * v ξ
  have hfar : MemLp g 2 (volume : Measure V) ∧ (eLpNorm g 2 volume).toReal ≤ C * ‖f‖ := by
    simpa only [pow_zero, mul_one] using htail 1 one_pos p hp hpB hgap a ha ha₁ haK f
  let far := hfar.1.toLp g
  have hu : ‖u‖ ≤ ‖f‖ := norm_antiWick_apply_le (shortTimeFourierIsometry ψ hψ) ha ha₁ f
  have hnear : ‖U v‖ ≤ D * ‖f‖ := by
    calc
      _ ≤ ‖U‖ * ‖v‖ := U.le_opNorm _
      _ ≤ D * ‖v‖ := mul_le_mul_of_nonneg_right (norm_boundedRealL2Multiplier_le b hb.measurable hD hbD) (norm_nonneg _)
      _ = D * ‖u‖ := by rw [show ‖v‖ = ‖u‖ from Lp.norm_fourier_eq u]
      _ ≤ _ := mul_le_mul_of_nonneg_left hu hD.le
  have hnormFar : ‖far‖ ≤ C * ‖f‖ := by
    simpa only [far, Lp.norm_toLp] using hfar.2
  refine ⟨U v + far, ?_, (norm_add_le _ _).trans ?_⟩
  · filter_upwards [Lp.coeFn_add (U v) far, coeFn_boundedRealL2Multiplier b hb.measurable hD hbD v,
      hfar.1.coeFn_toLp] with ξ hξ hnearξ hfarξ
    change (U v + far) ξ = annularSobolevWeight s ξ • v ξ
    rw [hξ, Pi.add_apply, show U v ξ = (b ξ : ℂ) * v ξ from hnearξ,
      show far ξ = g ξ from hfarξ, Complex.real_smul]
    simp only [b, g]
    push_cast
    ring
  · rw [add_mul]
    exact add_le_add hnear hnormFar

/-- If a measurable `L²` trajectory has Sobolev coordinates, those
    coordinates are measurable. Bounded Fourier multipliers approximate
    them in `L²` on an exhaustion of the frequency space. -/
theorem aestronglyMeasurable_fourierSobolevCoordinate {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : ℝ} {u z : X → SignalL2 V} (hu : AEStronglyMeasurable u μ)
    (hz : ∀ᵐ t ∂μ, RepresentsFourierSobolev s (u t) (z t)) :
    AEStronglyMeasurable z μ := by
  classical
  let S (n : ℕ) : Set V := {ξ | annularSobolevWeight s ξ ≤ (n : ℝ) + 1}
  have hS (n : ℕ) : MeasurableSet (S n) :=
    measurableSet_le (continuous_annularSobolevWeight s).measurable measurable_const
  let b (n : ℕ) := (S n).indicator (annularSobolevWeight s)
  have hb (n : ℕ) : Measurable (b n) := (continuous_annularSobolevWeight s).measurable.indicator (hS n)
  have hB (n : ℕ) : 0 < (n : ℝ) + 1 := by positivity
  have hbB (n : ℕ) (ξ : V) : |b n ξ| ≤ (n : ℝ) + 1 := by
    by_cases hξ : ξ ∈ S n
    · simpa only [b, Set.indicator_of_mem hξ, abs_of_nonneg (annularSobolevWeight_pos s ξ).le]
        using (show annularSobolevWeight s ξ ≤ (n : ℝ) + 1 from hξ)
    · simp only [b, Set.indicator_of_notMem hξ, abs_zero]
      exact (hB n).le
  let W (n : ℕ) := boundedRealL2Multiplier (μ := (volume : Measure V)) (b n) (hb n) (hB n) (hbB n)
  let T := Lp.fourierTransformₗᵢ V ℂ
  let v (n : ℕ) (t : X) := W n (T (u t))
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (W n).continuous.comp_aestronglyMeasurable (T.continuous.comp_aestronglyMeasurable hu)) ?_
  filter_upwards [hz] with t ht
  let G (ξ : V) := ‖z t ξ‖ ^ (2 : ℕ)
  let g (n : ℕ) := (S n)ᶜ.indicator G
  have hInt : Integrable G (volume : Measure V) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (z t))).mp (Lp.memLp (z t))
  have heq (n : ℕ) : ‖v n t - z t‖ ^ 2 = ∫ ξ, g n ξ := by
    rw [← integral_sq_norm_lp_eq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (v n t) (z t),
      coeFn_boundedRealL2Multiplier (b n) (hb n) (hB n) (hbB n) (T (u t)), ht] with ξ hsub hξ hzξ
    change (v n t - z t) ξ = v n t ξ - z t ξ at hsub
    change v n t ξ = (b n ξ : ℂ) * (𝓕 (u t)) ξ at hξ
    change z t ξ = annularSobolevWeight s ξ • (𝓕 (u t)) ξ at hzξ
    rw [Complex.real_smul] at hzξ
    rw [hsub, hξ]
    by_cases h : ξ ∈ S n
    · simp only [b, Set.indicator_of_mem h, ← hzξ, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
        g, Set.indicator_of_notMem (show ξ ∉ (S n)ᶜ from by simpa using h)]
    · simp only [b, Set.indicator_of_notMem h, Complex.ofReal_zero, zero_mul, zero_sub, norm_neg,
        g, Set.indicator_of_mem (show ξ ∈ (S n)ᶜ from h), G]
  have hlimit : Tendsto (fun n => ∫ ξ, g n ξ) atTop (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (l := atTop) (F := g)
      (f := fun _ : V => (0 : ℝ)) G
      (Eventually.of_forall fun n => hInt.aestronglyMeasurable.indicator (hS n).compl) ?_ hInt ?_
    · simpa only [integral_zero] using h
    · refine Eventually.of_forall fun n => Eventually.of_forall fun ξ => ?_
      by_cases hξ : ξ ∈ (S n)ᶜ
      · rw [show g n ξ = G ξ from Set.indicator_of_mem hξ _]
        exact le_of_eq (Real.norm_of_nonneg (sq_nonneg _))
      · rw [show g n ξ = 0 from Set.indicator_of_notMem hξ _, norm_zero]
        exact sq_nonneg _
    · refine Eventually.of_forall fun ξ => tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (annularSobolevWeight s ξ)
      refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
      have hcast : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
      have hx : ξ ∈ S n := by
        change annularSobolevWeight s ξ ≤ (n : ℝ) + 1
        linarith
      exact (Set.indicator_of_notMem (show ξ ∉ (S n)ᶜ from by simpa using hx) G).symm
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hsq : Tendsto (fun n => ‖v n t - z t‖ ^ 2) atTop (𝓝 0) :=
    hlimit.congr (fun n => (heq n).symm)
  have hroot := (Real.continuous_sqrt.tendsto 0).comp hsq
  have he : (Real.sqrt ∘ fun n => ‖v n t - z t‖ ^ 2) = fun n => ‖v n t - z t‖ :=
    funext fun n => Real.sqrt_sq (norm_nonneg _)
  rw [he, Real.sqrt_zero] at hroot
  exact hroot

theorem memLp_and_eLpNorm_fourierSobolevCoordinate_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {p : ℝ≥0∞} {s C : ℝ} (hC : 0 ≤ C) {u z f : X → SignalL2 V}
    (hu : AEStronglyMeasurable u μ) (hz : ∀ᵐ t ∂μ, RepresentsFourierSobolev s (u t) (z t))
    (hf : MemLp f p μ) (hbound : ∀ᵐ t ∂μ, ‖z t‖ ≤ C * ‖f t‖) :
    MemLp z p μ ∧ eLpNorm z p μ ≤ ENNReal.ofReal C * eLpNorm f p μ := by
  have hb : ∀ᵐ t ∂μ, ‖z t‖ ≤ ‖((C : ℂ) • f) t‖ := by
    filter_upwards [hbound] with t ht
    rw [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hC]
    exact ht
  refine ⟨(hf.const_smul (C : ℂ)).of_le (aestronglyMeasurable_fourierSobolevCoordinate hu hz) hb, ?_⟩
  have h := eLpNorm_mono_ae (p := p) hb
  rwa [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hC] at h

/-- The Sobolev bound for the closure packet lifts to time Bochner spaces
    of the same exponent once the packet is measurable in `L²`. -/
theorem exists_memLp_fourierSobolevCoordinate_shortTimeAntiWick
    (ψ : 𝓢(V, ℂ)) {K : Set V} (hK : IsCompact K)
    (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1) (s : ℝ)
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞}
    (a : X → V × V → ℝ) (ha : ∀ t, Measurable (a t)) (ha₁ : ∀ t z, |a t z| ≤ 1)
    (haK : ∀ t z, z.2 ∉ K → a t z = 0) {f : X → SignalL2 V}
    (hf : MemLp f p μ)
    (hu : AEStronglyMeasurable (fun t => shortTimeAntiWick ψ hψ (a t) (ha t) (ha₁ t) (f t)) μ) :
    ∃ C ≥ (0 : ℝ), ∃ z : X → SignalL2 V, MemLp z p μ ∧
      eLpNorm z p μ ≤ ENNReal.ofReal C * eLpNorm f p μ ∧
      ∀ t, RepresentsFourierSobolev s (shortTimeAntiWick ψ hψ (a t) (ha t) (ha₁ t) (f t)) (z t) := by
  classical
  obtain ⟨C, hC, h⟩ := exists_fourierSobolevCoordinate_shortTimeAntiWick ψ hK hψ s
  choose z hrep hnorm using fun t => h (a t) (ha t) (ha₁ t) (haK t) (f t)
  have hz := memLp_and_eLpNorm_fourierSobolevCoordinate_le hC hu (Eventually.of_forall hrep) hf
    (Eventually.of_forall hnorm)
  exact ⟨C, hC, z, hz.1, hz.2, hrep⟩

end NavierStokes
