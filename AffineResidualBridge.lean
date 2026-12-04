import AffineSobolevLocalization
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The localized residual in physical and Fourier coordinates

Opposite Bessel weights cancel in the Fourier duality pairing. This
identifies the residual work estimated in Sobolev coordinates with the
spatial pairing in the smooth cutoff energy identity.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "L²" F:max => Lp F 2 (volume : Measure V)

section ResidualDuality

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [IsScalarTower ℝ ℂ F]

/-- The real functional from a residual's negative Bessel coordinate. -/
noncomputable def realSobolevResidualPairing : L² F →L[ℝ] (L² F →L[ℝ] ℝ) := by
  letI : InnerProductSpace ℝ (L² F) := InnerProductSpace.complexToReal
  exact innerSL ℝ

omit [CompleteSpace F] [IsScalarTower ℝ ℂ F] in
theorem realSobolevResidualPairing_apply (r z : L² F) :
    realSobolevResidualPairing r z = (⟪r, z⟫_ℂ).re := rfl

omit [CompleteSpace F] [IsScalarTower ℝ ℂ F] in
theorem norm_realSobolevResidualPairing_apply_le (r : L² F) :
    ‖realSobolevResidualPairing r‖ ≤ ‖r‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro z
  rw [realSobolevResidualPairing_apply, Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm r z)

set_option maxHeartbeats 650000 in
omit [CompleteSpace F] [IsScalarTower ℝ ℂ F] in
theorem memLp_and_tendsto_eLpNorm_realSobolevResidualPairing {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {d : ℕ → X → L² F}
    (hd : ∀ n, MemLp (d n) (4 / 3) μ)
    (hlim : Tendsto (fun n => (eLpNorm (d n) (4 / 3) μ).toReal) atTop (𝓝 0)) :
    let res (n : ℕ) (t : X) := realSobolevResidualPairing (d n t)
    (∀ n, MemLp (res n) (4 / 3) μ) ∧
      Tendsto (fun n => (eLpNorm (res n) (4 / 3) μ).toReal) atTop (𝓝 0) := by
  intro res
  have hnorm (n : ℕ) : eLpNorm (res n) (4 / 3) μ ≤ eLpNorm (d n) (4 / 3) μ :=
    eLpNorm_mono_ae (f := res n) (g := d n)
      (Eventually.of_forall fun t => norm_realSobolevResidualPairing_apply_le (d n t))
  refine ⟨fun n => ⟨?_, (hnorm n).trans_lt (hd n).eLpNorm_lt_top⟩, ?_⟩
  · change AEStronglyMeasurable (fun t => realSobolevResidualPairing (d n t)) μ
    exact (realSobolevResidualPairing (F := F)).continuous.comp_aestronglyMeasurable
      (hd n).aestronglyMeasurable
  · exact squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
      (Eventually.of_forall fun n => ENNReal.toReal_mono (hd n).eLpNorm_lt_top.ne (hnorm n)) hlim

omit [CompleteSpace F] [IsScalarTower ℝ ℂ F] in
theorem tendsto_integral_realSobolevResidualPairing_zero {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {d v : ℕ → X → L² F} {C : ℝ}
    (hd : ∀ n, MemLp (d n) (4 / 3) μ)
    (hlim : Tendsto (fun n => (eLpNorm (d n) (4 / 3) μ).toReal) atTop (𝓝 0))
    (hv : ∀ n, MemLp (v n) 4 μ)
    (hBound : ∀ᶠ n in atTop, (eLpNorm (v n) 4 μ).toReal ≤ C) :
    Tendsto (fun n => ∫ t, (⟪d n t, v n t⟫_ℂ).re ∂μ) atTop (𝓝 0) := by
  obtain ⟨hres, hlimRes⟩ := memLp_and_tendsto_eLpNorm_realSobolevResidualPairing hd hlim
  simpa only [realSobolevResidualPairing_apply] using
    tendsto_integral_energy_residual_zero hres hv hBound hlimRes

/-- Pairing positive and negative Bessel coordinates gives the ordinary
    complex `L²` inner product of the underlying physical fields. -/
theorem inner_eq_of_opposite_fourierSobolevCoordinates {s : ℝ} {u r z d : L² F}
    (hu : RepresentsFourierSobolev s u z) (hr : RepresentsFourierSobolev (-s) r d) :
    ⟪d, z⟫_ℂ = ⟪r, u⟫_ℂ := by
  rw [← Lp.inner_fourier_eq r u, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu, hr] with ξ huξ hrξ
  change ⟪d ξ, z ξ⟫_ℂ = ⟪(𝓕 r) ξ, (𝓕 u) ξ⟫_ℂ
  rw [huξ, hrξ, RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
    inner_smul_left, inner_smul_right]
  change (starRingEnd ℂ) (Complex.ofReal (annularSobolevWeight (-s) ξ)) *
    (Complex.ofReal (annularSobolevWeight s ξ) * ⟪(𝓕 r) ξ, (𝓕 u) ξ⟫_ℂ) = _
  have hw : annularSobolevWeight (-s) ξ * annularSobolevWeight s ξ = 1 := by
    rw [← annularSobolevWeight_add, neg_add_cancel, annularSobolevWeight_zero]
  rw [Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, hw, Complex.ofReal_one, one_mul]

set_option maxHeartbeats 650000 in
/-- Construct the positive Bessel coordinate of the localized metric
    energy test and pair it with the negative coordinate of the residual. -/
theorem exists_localizedEnergyTest_realSobolevResidualPairing_zero {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (χ : 𝓢(V, ℂ)) {ρ : ℝ} (hρ : 1 ≤ ρ)
    {s m M D B : ℝ} (hs : 0 ≤ s) (hm : 2 * s ≤ m) (hM : 0 ≤ M) (hD : 0 ≤ D)
    {u z d : ℕ → X → L² F} {A : ℕ → X → F →L[ℂ] F}
    (hu : ∀ n, ∀ᵐ t ∂μ, ‖u n t‖ ≤ M)
    (hA : ∀ n, AEStronglyMeasurable (A n) μ) (hAb : ∀ n, ∀ᵐ t ∂μ, ‖A n t‖ ≤ D)
    (hz : ∀ n, MemLp (z n) 2 μ)
    (hrep : ∀ n, ∀ᵐ t ∂μ, RepresentsFourierSobolev m (u n t) (z n t))
    (hB : ∀ᶠ n in atTop, (eLpNorm (z n) 2 μ).toReal ≤ B)
    (hd : ∀ n, MemLp (d n) (4 / 3) μ)
    (hlim : Tendsto (fun n => (eLpNorm (d n) (4 / 3) μ).toReal) atTop (𝓝 0)) :
    ∃ test : ℕ → X → L² F,
      (∀ n, ∀ᵐ t ∂μ, RepresentsFourierSobolev s
        (affineLocalizedEnergyVelocity χ ρ (zero_lt_one.trans_le hρ).ne' (A n t) (u n t)) (test n t)) ∧
      Tendsto (fun n => ∫ t, (⟪d n t, test n t⟫_ℂ).re ∂μ) atTop (𝓝 0) := by
  obtain ⟨hres, hlimRes⟩ := memLp_and_tendsto_eLpNorm_realSobolevResidualPairing hd hlim
  simpa only [realSobolevResidualPairing_apply] using
    exists_localized_energyTest_residual_zero χ hρ hs hm hM hD hu hA hAb hz hrep hB hres hlimRes

set_option maxHeartbeats 650000 in
/-- Opposite Fourier weights give the physical residual work, which
    is integrable on each strip and tends to zero. -/
theorem integrable_and_tendsto_affineLocalizedEnergy_innerResidual_zero {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (χ : 𝓢(V, ℂ)) {ρ : ℝ} (hρ : 1 ≤ ρ)
    {s m M D B : ℝ} (hs : 0 ≤ s) (hm : 2 * s ≤ m) (hM : 0 ≤ M) (hD : 0 ≤ D)
    {u z r d : ℕ → X → L² F} {A : ℕ → X → F →L[ℂ] F}
    (hu : ∀ n, ∀ᵐ t ∂μ, ‖u n t‖ ≤ M)
    (hA : ∀ n, AEStronglyMeasurable (A n) μ) (hAb : ∀ n, ∀ᵐ t ∂μ, ‖A n t‖ ≤ D)
    (hz : ∀ n, MemLp (z n) 2 μ)
    (hrep : ∀ n, ∀ᵐ t ∂μ, RepresentsFourierSobolev m (u n t) (z n t))
    (hB : ∀ᶠ n in atTop, (eLpNorm (z n) 2 μ).toReal ≤ B)
    (hdrep : ∀ n, ∀ᵐ t ∂μ, RepresentsFourierSobolev (-s) (r n t) (d n t))
    (hd : ∀ n, MemLp (d n) (4 / 3) μ)
    (hlim : Tendsto (fun n => (eLpNorm (d n) (4 / 3) μ).toReal) atTop (𝓝 0)) :
    let work (n : ℕ) (t : X) := (⟪r n t,
      affineLocalizedEnergyVelocity χ ρ (zero_lt_one.trans_le hρ).ne' (A n t) (u n t)⟫_ℂ).re
    (∀ n, Integrable (work n) μ) ∧ Tendsto (fun n => ∫ t, work n t ∂μ) atTop (𝓝 0) := by
  intro work
  obtain ⟨hres, hlimRes⟩ := memLp_and_tendsto_eLpNorm_realSobolevResidualPairing hd hlim
  obtain ⟨test, htest, hint, hwork⟩ :=
    exists_localized_energyTest_residual_integrable_and_zero χ hρ hs hm hM hD hu hA hAb hz hrep hB hres hlimRes
  have heq (n : ℕ) : (fun t => realSobolevResidualPairing (d n t) (test n t)) =ᵐ[μ] work n := by
    filter_upwards [htest n, hdrep n] with t ht hdt
    rw [realSobolevResidualPairing_apply]
    exact congrArg Complex.re (inner_eq_of_opposite_fourierSobolevCoordinates ht hdt)
  exact ⟨fun n => (hint n).congr (heq n), hwork.congr fun n => integral_congr_ae (heq n)⟩

theorem tendsto_affineLocalizedEnergy_innerResidual_zero {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (χ : 𝓢(V, ℂ)) {ρ : ℝ} (hρ : 1 ≤ ρ)
    {s m M D B : ℝ} (hs : 0 ≤ s) (hm : 2 * s ≤ m) (hM : 0 ≤ M) (hD : 0 ≤ D)
    {u z r d : ℕ → X → L² F} {A : ℕ → X → F →L[ℂ] F}
    (hu : ∀ n, ∀ᵐ t ∂μ, ‖u n t‖ ≤ M)
    (hA : ∀ n, AEStronglyMeasurable (A n) μ) (hAb : ∀ n, ∀ᵐ t ∂μ, ‖A n t‖ ≤ D)
    (hz : ∀ n, MemLp (z n) 2 μ)
    (hrep : ∀ n, ∀ᵐ t ∂μ, RepresentsFourierSobolev m (u n t) (z n t))
    (hB : ∀ᶠ n in atTop, (eLpNorm (z n) 2 μ).toReal ≤ B)
    (hdrep : ∀ n, ∀ᵐ t ∂μ, RepresentsFourierSobolev (-s) (r n t) (d n t))
    (hd : ∀ n, MemLp (d n) (4 / 3) μ)
    (hlim : Tendsto (fun n => (eLpNorm (d n) (4 / 3) μ).toReal) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ t, (⟪r n t,
      affineLocalizedEnergyVelocity χ ρ (zero_lt_one.trans_le hρ).ne' (A n t) (u n t)⟫_ℂ).re ∂μ)
      atTop (𝓝 0) :=
  (integrable_and_tendsto_affineLocalizedEnergy_innerResidual_zero χ hρ hs hm hM hD
    hu hA hAb hz hrep hB hdrep hd hlim).2

end ResidualDuality

local notation "C³" => EuclideanSpace ℂ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

local instance complexAffineVelocityScalarTower : IsScalarTower ℝ ℂ C³ where
  smul_assoc a b v := by
    apply PiLp.ext
    intro i
    exact smul_assoc a b (v i)

/-- Real velocity components regarded as complex Fourier data. -/
noncomputable def complexAffineVelocity (w : Space) : C³ :=
  WithLp.toLp 2 fun i => (w i : ℂ)

theorem re_inner_complexAffineVelocity (r w : Space) :
    (⟪complexAffineVelocity r, complexAffineVelocity w⟫_ℂ).re = dotVelocity w r := by
  rw [PiLp.inner_apply]
  change Complex.reCLM (∑ i, ⟪(r i : ℂ), (w i : ℂ)⟫_ℂ) = ∑ i, w i * r i
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (⟪(r i : ℂ), (w i : ℂ)⟫_ℂ).re = w i * r i
  rw [RCLike.inner_apply', Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_comm _ _

private noncomputable abbrev complexAffineOperatorRealNormedSpace : NormedSpace ℝ (C³ →L[ℂ] C³) :=
  NormedSpace.complexToReal

attribute [local instance] complexAffineOperatorRealNormedSpace

/-- Extend a real coordinate operator to complex Euclidean velocity components. -/
noncomputable def complexAffineOperator : (Space →L[ℝ] Space) →L[ℝ] (C³ →L[ℂ] C³) :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    ((ContinuousLinearMap.proj j).comp
      (ContinuousLinearMap.apply ℝ Space (basis i))).smulRight
      ((EuclideanSpace.proj i : C³ →L[ℂ] ℂ).smulRight (complexAffineVelocity (basis j)))

set_option maxHeartbeats 500000 in
theorem complexAffineOperator_apply_real (L : Space →L[ℝ] Space) (v : Space) :
    complexAffineOperator L (complexAffineVelocity v) = complexAffineVelocity (L v) := by
  have hv : (∑ i : Fin 3, v i • basis i) = v := by
    ext j
    simp [basis, Pi.single_apply, Finset.sum_apply]
  apply PiLp.ext
  intro k
  let p := (EuclideanSpace.proj k : C³ →L[ℂ] ℂ)
  change p (complexAffineOperator L (complexAffineVelocity v)) = (L v k : ℂ)
  simp only [complexAffineOperator, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, ContinuousLinearMap.proj_apply,
    map_sum]
  change (∑ i : Fin 3, ∑ j : Fin 3, (L (basis i) j : ℂ) * ((v i : ℂ) * (basis j k : ℂ))) =
    (L v k : ℂ)
  have hL := congrArg (fun w : Space => L w k) hv
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hL
  calc
    _ = ∑ i : Fin 3, (L (basis i) k : ℂ) * (v i : ℂ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single k]
      · simp [basis]
      · intro j _ hj
        simp [basis, Ne.symm hj]
      · simp
    _ = _ := by
      exact_mod_cast (by simpa only [mul_comm] using hL :
        (∑ i : Fin 3, L (basis i) k * v i) = L v k)

set_option maxHeartbeats 500000 in
theorem norm_complexAffineOperator_affineSharp_le (e : Space ≃L[ℝ] Space) :
    ‖complexAffineOperator (affineSharp e)‖ ≤
      ‖complexAffineOperator‖ * ‖spatialTranspose‖ * ‖e.symm.toContinuousLinearMap‖ ^ 2 := by
  let G := e.symm.toContinuousLinearMap
  calc
    ‖complexAffineOperator (affineSharp e)‖ ≤ ‖complexAffineOperator‖ * ‖affineSharp e‖ :=
      complexAffineOperator.le_opNorm _
    _ ≤ ‖complexAffineOperator‖ * (‖G‖ * ‖spatialTranspose G‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le G (spatialTranspose G))
        (norm_nonneg complexAffineOperator)
    _ ≤ ‖complexAffineOperator‖ * (‖G‖ * (‖spatialTranspose‖ * ‖G‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (spatialTranspose.le_opNorm G) (norm_nonneg G))
        (norm_nonneg complexAffineOperator)
    _ = _ := by
      change _ = ‖complexAffineOperator‖ * ‖spatialTranspose‖ * ‖G‖ ^ 2
      ring

/-- A real cutoff transported to the Euclidean coordinates used by the Fourier transform. -/
noncomputable def realAffineCutoffSchwartz {χ : Space → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) : 𝓢(V, ℂ) :=
  ((hχc.comp_left Complex.ofReal_zero).comp_homeomorph chart.toHomeomorph).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (hχ.comp chart.toContinuousLinearMap.contDiff))

set_option maxHeartbeats 500000 in
/-- The real part of the localized Hilbert-space pairing equals the residual
    work in the cutoff energy identity. The extensions of the velocity and
    residual agree with their physical fields wherever the cutoff is nonzero. -/
theorem re_inner_affineLocalizedEnergyVelocity_eq_cutoffWork
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {frame : Space ≃L[ℝ] Space} {w R : Space → Space} {u r : L² C³}
    {A : C³ →L[ℂ] C³}
    (hA : ∀ v, A (complexAffineVelocity v) = complexAffineVelocity (affineSharp frame v))
    (hw : ∀ᵐ x ∂volume, χ (chart x) ≠ 0 → u x = complexAffineVelocity (w (chart x)))
    (hr : ∀ᵐ x ∂volume, χ (chart x) ≠ 0 → r x = complexAffineVelocity (R (chart x))) :
    (⟪r, affineLocalizedEnergyVelocity (realAffineCutoffSchwartz hχ hχc) 1 one_ne_zero A u⟫_ℂ).re =
      ∫ y, χ y ^ 2 * dotVelocity (affineSharp frame (w y)) (R y) := by
  let φ := realAffineCutoffSchwartz hχ hχc
  let test := affineLocalizedEnergyVelocity φ 1 one_ne_zero A u
  change (⟪r, test⟫_ℂ).re = _
  have hchart : MeasurePreserving (chart : V → Space) volume volume :=
    PiLp.volume_preserving_ofLp (Fin 3)
  let work (y : Space) := χ y ^ 2 * dotVelocity (affineSharp frame (w y)) (R y)
  change (⟪r, test⟫_ℂ).re = ∫ y, work y
  have hre : (∫ x, ⟪r x, test x⟫_ℂ).re = ∫ x, (⟪r x, test x⟫_ℂ).re := by
    have hi : Integrable (fun x => ⟪r x, test x⟫_ℂ) (volume : Measure V) :=
      L2.integrable_inner (𝕜 := ℂ) r test
    exact (integral_re (𝕜 := ℂ) hi).symm
  calc
    (⟪r, test⟫_ℂ).re = (∫ x, ⟪r x, test x⟫_ℂ).re :=
      congrArg Complex.re (L2.inner_def r test)
    _ = ∫ x, (⟪r x, test x⟫_ℂ).re := hre
    _ = ∫ y, work y := ?_
  rw [← hchart.integral_comp chart.toHomeomorph.measurableEmbedding work]
  apply integral_congr_ae
  filter_upwards [hw, hr, coeFn_affineLocalizedEnergyVelocity φ 1 one_ne_zero A u]
    with x hwx hrx htest
  have hφ : φ ((1 : ℝ)⁻¹ • x) = (χ (chart x) : ℂ) := by
    rw [inv_one, one_smul]
    rfl
  change (⟪r x, test x⟫_ℂ).re = χ (chart x) ^ 2 * dotVelocity (affineSharp frame (w (chart x))) (R (chart x))
  change test x = _ at htest
  rw [htest, hφ]
  by_cases hx : χ (chart x) = 0
  · simp [hx]
  · rw [hrx hx, hwx hx, hA, inner_smul_right, ← Complex.ofReal_pow, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, re_inner_complexAffineVelocity]

set_option maxHeartbeats 650000 in
/-- The signed residual pairing is the physical work on the cutoff strip
    whenever its two coordinates represent the force and the metric test. -/
theorem integral_affineCutoffResidualPairing_eq_work
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {a b s : ℝ} (hab : a ≤ b) (frame : ℝ → Space ≃L[ℝ] Space) (W R : Velocity)
    (u r z d : ℝ → L² C³) (A : ℝ → C³ →L[ℂ] C³)
    (hcompat : ∀ t v, A t (complexAffineVelocity v) = complexAffineVelocity (affineSharp (frame t) v)) :
    let μ := (volume : Measure ℝ).restrict (Ioc a b)
    (∀ᵐ t ∂μ, ∀ᵐ x ∂volume, χ (chart x) ≠ 0 → u t x = complexAffineVelocity (W (chart x, t))) →
    (∀ᵐ t ∂μ, ∀ᵐ x ∂volume, χ (chart x) ≠ 0 → r t x = complexAffineVelocity (R (chart x, t))) →
    (∀ᵐ t ∂μ, RepresentsFourierSobolev s
      (affineLocalizedEnergyVelocity (realAffineCutoffSchwartz hχ hχc) 1 one_ne_zero (A t) (u t)) (z t)) →
    (∀ᵐ t ∂μ, RepresentsFourierSobolev (-s) (r t) (d t)) →
    (∫ t, realSobolevResidualPairing (d t) (z t) ∂μ) =
      ∫ t in a..b, ∫ x, χ x ^ 2 * dotVelocity (affineSharp (frame t) (W (x, t))) (R (x, t)) := by
  intro μ hW hR hTest hForce
  rw [intervalIntegral.integral_of_le hab]
  apply integral_congr_ae
  filter_upwards [hW, hR, hTest, hForce] with t htW htR htTest htForce
  rw [realSobolevResidualPairing_apply]
  exact (congrArg Complex.re (@inner_eq_of_opposite_fourierSobolevCoordinates C³ _ _ _
    complexAffineVelocityScalarTower s _ (r t) (z t) (d t) htTest htForce)).trans
    (re_inner_affineLocalizedEnergyVelocity_eq_cutoffWork hχ hχc (hcompat t) htW htR)

set_option maxHeartbeats 650000 in
/-- Negative Sobolev convergence of residual extensions makes the residual
    work in the affine cutoff energy balance tend to zero. -/
theorem tendsto_affineCutoffResidualWork_zero_of_fourierSobolev
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {a b s m M D B : ℝ} (hab : a ≤ b)
    (hs : 0 ≤ s) (hm : 2 * s ≤ m) (hM : 0 ≤ M) (hD : 0 ≤ D)
    {frame : ℕ → ℝ → Space ≃L[ℝ] Space} {W R : ℕ → Velocity}
    {u z r d : ℕ → ℝ → L² C³} {A : ℕ → ℝ → C³ →L[ℂ] C³}
    (hcompat : ∀ n t v, A n t (complexAffineVelocity v) = complexAffineVelocity (affineSharp (frame n t) v)) :
    let μ := (volume : Measure ℝ).restrict (Ioc a b)
    (∀ n, ∀ᵐ t ∂μ, ∀ᵐ x ∂volume, χ (chart x) ≠ 0 → u n t x = complexAffineVelocity (W n (chart x, t))) →
    (∀ n, ∀ᵐ t ∂μ, ∀ᵐ x ∂volume, χ (chart x) ≠ 0 → r n t x = complexAffineVelocity (R n (chart x, t))) →
    (∀ n, ∀ᵐ t ∂μ, ‖u n t‖ ≤ M) →
    (∀ n, AEStronglyMeasurable (A n) μ) →
    (∀ n, ∀ᵐ t ∂μ, ‖A n t‖ ≤ D) →
    (∀ n, MemLp (z n) 2 μ) →
    (∀ n, ∀ᵐ t ∂μ, RepresentsFourierSobolev m (u n t) (z n t)) →
    (∀ᶠ n in atTop, (eLpNorm (z n) 2 μ).toReal ≤ B) →
    (∀ n, ∀ᵐ t ∂μ, RepresentsFourierSobolev (-s) (r n t) (d n t)) →
    (∀ n, MemLp (d n) (4 / 3) μ) →
    Tendsto (fun n => (eLpNorm (d n) (4 / 3) μ).toReal) atTop (𝓝 0) →
    Tendsto (fun n => ∫ t in a..b, ∫ x,
      χ x ^ 2 * dotVelocity (affineSharp (frame n t) (W n (x, t))) (R n (x, t))) atTop (𝓝 0) := by
  intro μ hW hR hu hA hAb hz hrep hB hdrep hd hlim
  have hwork := @tendsto_affineLocalizedEnergy_innerResidual_zero C³ _ _ _
    complexAffineVelocityScalarTower ℝ _ μ (realAffineCutoffSchwartz hχ hχc)
    1 le_rfl s m M D B hs hm hM hD u z r d A hu hA hAb hz hrep hB hdrep hd hlim
  refine hwork.congr fun n => ?_
  rw [intervalIntegral.integral_of_le hab]
  apply integral_congr_ae
  filter_upwards [hW n, hR n] with t htW htR
  exact re_inner_affineLocalizedEnergyVelocity_eq_cutoffWork hχ hχc (hcompat n t) htW htR

private noncomputable abbrev stripMeasure (a b : ℝ) : Measure ℝ :=
  (volume : Measure ℝ).restrict (Ioc a b)

/-- Sobolev control on a single cutoff and time strip. The weighted Fourier
    coordinates encode the norms of extensions of the physical fields. -/
structure AffineCutoffSobolevControl (χ : Space → ℝ) (a b : ℝ) (W R : ℕ → Velocity) where
  order : ℝ
  velocityOrder : ℝ
  order_nonneg : 0 ≤ order
  order_le : 2 * order ≤ velocityOrder
  velocity : ℕ → ℝ → L² C³
  velocityCoordinate : ℕ → ℝ → L² C³
  residual : ℕ → ℝ → L² C³
  residualCoordinate : ℕ → ℝ → L² C³
  velocityBound : ℝ
  coordinateBound : ℝ
  velocityBound_nonneg : 0 ≤ velocityBound
  velocity_eq : ∀ n, ∀ᵐ t ∂stripMeasure a b, ∀ᵐ x ∂volume,
    χ (chart x) ≠ 0 → velocity n t x = complexAffineVelocity (W n (chart x, t))
  residual_eq : ∀ n, ∀ᵐ t ∂stripMeasure a b, ∀ᵐ x ∂volume,
    χ (chart x) ≠ 0 → residual n t x = complexAffineVelocity (R n (chart x, t))
  norm_velocity_le : ∀ n, ∀ᵐ t ∂stripMeasure a b, ‖velocity n t‖ ≤ velocityBound
  velocityCoordinate_memLp : ∀ n, MemLp (velocityCoordinate n) 2 (stripMeasure a b)
  velocityCoordinate_represents : ∀ n, ∀ᵐ t ∂stripMeasure a b,
    RepresentsFourierSobolev velocityOrder (velocity n t) (velocityCoordinate n t)
  norm_velocityCoordinate_le : ∀ᶠ n in atTop,
    (eLpNorm (velocityCoordinate n) 2 (stripMeasure a b)).toReal ≤ coordinateBound
  residualCoordinate_represents : ∀ n, ∀ᵐ t ∂stripMeasure a b,
    RepresentsFourierSobolev (-order) (residual n t) (residualCoordinate n t)
  residualCoordinate_memLp : ∀ n, MemLp (residualCoordinate n) (4 / 3) (stripMeasure a b)
  residualCoordinate_tendsto : Tendsto
    (fun n => (eLpNorm (residualCoordinate n) (4 / 3) (stripMeasure a b)).toReal) atTop (𝓝 0)

/-- Passing to a subsequence preserves the cutoff estimates and the vanishing residual. -/
def AffineCutoffSobolevControl.subsequence {χ : Space → ℝ} {a b : ℝ} {W R : ℕ → Velocity}
    (h : AffineCutoffSobolevControl χ a b W R) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    AffineCutoffSobolevControl χ a b (W ∘ φ) (R ∘ φ) where
  order := h.order
  velocityOrder := h.velocityOrder
  order_nonneg := h.order_nonneg
  order_le := h.order_le
  velocity := h.velocity ∘ φ
  velocityCoordinate := h.velocityCoordinate ∘ φ
  residual := h.residual ∘ φ
  residualCoordinate := h.residualCoordinate ∘ φ
  velocityBound := h.velocityBound
  coordinateBound := h.coordinateBound
  velocityBound_nonneg := h.velocityBound_nonneg
  velocity_eq n := h.velocity_eq (φ n)
  residual_eq n := h.residual_eq (φ n)
  norm_velocity_le n := h.norm_velocity_le (φ n)
  velocityCoordinate_memLp n := h.velocityCoordinate_memLp (φ n)
  velocityCoordinate_represents n := h.velocityCoordinate_represents (φ n)
  norm_velocityCoordinate_le := hφ.eventually h.norm_velocityCoordinate_le
  residualCoordinate_represents n := h.residualCoordinate_represents (φ n)
  residualCoordinate_memLp n := h.residualCoordinate_memLp (φ n)
  residualCoordinate_tendsto := h.residualCoordinate_tendsto.comp hφ

set_option maxHeartbeats 650000 in
/-- The original real inverse frame determines a bounded measurable Fourier
    coefficient for the residual test on the strip. -/
theorem AffineCutoffSobolevControl.tendsto_residualWork_zero
    {χ : Space → ℝ} {a b M : ℝ} {W R : ℕ → Velocity}
    {F : ℕ → ℝ → Space ≃L[ℝ] Space}
    (h : AffineCutoffSobolevControl χ a b W R)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hab : a ≤ b) (hM : 0 ≤ M)
    (hInv : ∀ n, ContinuousOn (fun t => (F n t).symm.toContinuousLinearMap) (Icc a b))
    (hInvBound : ∀ n t, t ∈ Icc a b → ‖(F n t).symm.toContinuousLinearMap‖ ≤ M) :
    Tendsto (fun n => ∫ t in a..b, ∫ x,
      χ x ^ 2 * dotVelocity (affineSharp (F n t) (W n (x, t))) (R n (x, t))) atTop (𝓝 0) := by
  let A (n : ℕ) (t : ℝ) := complexAffineOperator (affineSharp (F n t))
  let D := ‖complexAffineOperator‖ * ‖spatialTranspose‖ * M ^ 2
  have hD : 0 ≤ D := by positivity
  have hA (n : ℕ) : AEStronglyMeasurable (A n) (stripMeasure a b) := by
    have hcont : ContinuousOn (A n) (Icc a b) :=
      complexAffineOperator.continuous.comp_continuousOn
        ((hInv n).clm_comp (spatialTranspose.continuous.comp_continuousOn (hInv n)))
    exact (hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hAb (n : ℕ) : ∀ᵐ t ∂stripMeasure a b, ‖A n t‖ ≤ D := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (norm_complexAffineOperator_affineSharp_le (F n t)).trans
      (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) hM).mpr
        (hInvBound n t (Ioc_subset_Icc_self ht))) (by positivity))
  exact tendsto_affineCutoffResidualWork_zero_of_fourierSobolev hχ hχc hab
    h.order_nonneg h.order_le h.velocityBound_nonneg hD (A := A)
    (fun n t v => complexAffineOperator_apply_real (affineSharp (F n t)) v)
    h.velocity_eq h.residual_eq h.norm_velocity_le hA hAb
    h.velocityCoordinate_memLp h.velocityCoordinate_represents h.norm_velocityCoordinate_le
    h.residualCoordinate_represents h.residualCoordinate_memLp h.residualCoordinate_tendsto

end NavierStokes
