import PeriodicAnnularReproducingRead
import RootAnnularRealReproducer
import RootAnnularReproducerCutoffTail

open Filter MeasureTheory Set
open scoped FourierTransform InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
local notation "Field" => 𝓢(V, C³)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

private theorem inner_normalizedWave_velocityFourierCoeff_zero
    {w : Space → Space} (hw : SmoothPeriodicSolenoidal w) (a : ℝ) (k : WaveVector) :
    ⟪affineFrequencyCovector (a⁻¹ • euclideanWaveVector k), WithLp.toLp 2 (velocityFourierCoeff w k)⟫_ℂ = 0 := by
  rw [PiLp.inner_apply]
  have hTerm (j : Fin 3) :
      ⟪affineFrequencyCovector (a⁻¹ • euclideanWaveVector k) j, (WithLp.toLp 2 (velocityFourierCoeff w k) : C³) j⟫_ℂ =
        (a⁻¹ : ℂ) * ((k j : ℂ) * velocityFourierCoeff w k j) := by
    change ⟪((a⁻¹ * (k j : ℝ) : ℝ) : ℂ), velocityFourierCoeff w k j⟫_ℂ = _
    rw [RCLike.inner_apply', Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_intCast]
    ring
  simp only [hTerm, ← Finset.mul_sum]
  change (a⁻¹ : ℂ) * waveDot k (velocityFourierCoeff w k) = 0
  rw [velocityFourierCoeff_solenoidal hw k, mul_zero]

private theorem norm_complexAffineVelocity_le_sqrt_three (x : Space) :
    ‖complexAffineVelocity x‖ ≤ Real.sqrt 3 * ‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  calc
    _ ≤ ∑ _j : Fin 3, ‖x‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      change ‖(x j : ℂ)‖ ^ 2 ≤ _
      rw [Complex.norm_real]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x j) 2
    _ = _ := by simp [nsmul_eq_mul]

set_option maxHeartbeats 2900000 in
/-- The expanding cutoff of the original annular first-hit section is read
    by one of three fixed real solenoidal Schwartz coordinates. No bound on
    the whole unprojected root state is needed for this L¹ cutoff debit. -/
theorem exists_annularSolenoidal_expandingCutoff_terminalRead
    (p η : 𝓢(V, ℂ)) (hη : HasCompactSupport (η : V → ℂ)) (hηzero : (0 : V) ∉ tsupport (η : V → ℂ))
    {K : Set V} (hK : IsCompact K) (hp : ∀ ξ ∉ K, p ξ = 0) (hBand : ∀ ξ, η ξ ≠ 1 → p ξ = 0)
    (hpHerm : ∀ ξ, star (p (-ξ)) = p ξ)
    (χ : 𝓢(V, ℂ)) (hχabs : ∀ y, |(χ y).re| ≤ 1) (hχone : ∀ y ∈ Metric.closedBall (0 : V) 1, χ y = 1)
    {c A : ℝ} (hc : 0 < c) (hA : 0 < A) :
    ∃ φ : Fin 3 → Field,
      (∀ i, (φ i).toLp 2 vol ∈ annularEuclideanSolenoidalBand K ∧
        ∀ y, φ i y = complexAffineVelocity (complexPacketRealVelocity (φ i y))) ∧
    ∃ Λ ≥ (1 : ℝ), ∀ a ≥ Λ, ∀ (S : Finset WaveVector), (∀ k, -k ∈ S ↔ k ∈ S) →
      (∀ k ∈ S, p (a⁻¹ • euclideanWaveVector k) = 1) →
      ∀ {w : Space → Space}, SmoothPeriodicSolenoidal w → ∀ center : Space,
      let v := periodicTerminalAnnularVelocity S w
      (∀ x, ‖v x‖ ≤ A * a) → c * a ≤ ‖v center‖ →
      ∀ U : Packet, (∀ᵐ y ∂vol, U y = complexAffineVelocity (((χ ((Real.sqrt a)⁻¹ • y)).re) •
        (a⁻¹ • v (center + a⁻¹ • chart y)))) →
      ∃ i, c / 2 ≤ |(⟪U, (φ i).toLp 2 vol⟫_ℂ).re| := by
  obtain ⟨φ, hφ, hRead⟩ := exists_real_annularSolenoidal_coordinate_reproducers p η hη hηzero hK hp hBand hpHerm
  let cap := Real.sqrt 3 * A
  have hcap : 0 < cap := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hA
  obtain ⟨Λ, hΛ, hTail⟩ := exists_sqrtRootCutoff_reproducer_read_error_lt χ hχabs hχone φ hcap (half_pos hc)
  refine ⟨φ, hφ, Λ, hΛ, ?_⟩
  intro a hLarge S hSym hpS w hw center v hV hPoint U hU
  have ha : 0 < a := zero_lt_one.trans_le (hΛ.trans hLarge)
  let f (y : V) := complexAffineVelocityCLM (a⁻¹ • v (center + a⁻¹ • chart y))
  have hf : Continuous f := complexAffineVelocityCLM.continuous.comp
    (((smooth_periodicTerminalAnnularVelocity _ _).continuous.comp
      (continuous_const.add (chart.continuous.const_smul _))).const_smul _)
  have hBound (y : V) : ‖f y‖ ≤ cap := by
    have h := norm_complexAffineVelocity_le_sqrt_three (a⁻¹ • v (center + a⁻¹ • chart y))
    refine h.trans ?_
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (hV _) (inv_nonneg.mpr ha.le)).trans_eq
      (by field_simp [ha.ne'])) (Real.sqrt_nonneg _)
  have hRep : ∀ᵐ y ∂vol, U y = ((χ ((Real.sqrt a)⁻¹ • y)).re : ℂ) • f y := by
    filter_upwards [hU] with y hy
    rw [hy]
    change complexAffineVelocityCLM (((χ ((Real.sqrt a)⁻¹ • y)).re) • (a⁻¹ • v (center + a⁻¹ • chart y))) = _
    rw [map_smul]
    apply PiLp.ext
    intro j
    exact Complex.real_smul
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3)) (fun i => |v center i|) Finset.univ_nonempty
  have hValue : c * a ≤ |v center i| := hPoint.trans ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
    fun j => by simpa only [Real.norm_eq_abs] using hi j (Finset.mem_univ j))
  have hExact := integral_inner_periodicAnnularVelocity_eq_center_of_reproducer a center S hSym hw (φ i) i
    (fun k hk => hRead i _ _ (hpS k hk) (inner_normalizedWave_velocityFourierCoeff_zero hw a k))
  have hRead : c ≤ |(∫ y : V, ⟪f y, φ i y⟫_ℂ ∂vol).re| := by
    change c ≤ |(∫ y : V, ⟪complexAffineVelocity (a⁻¹ • v (center + a⁻¹ • chart y)), φ i y⟫_ℂ ∂vol).re|
    rw [hExact, abs_mul, abs_of_nonneg (inv_nonneg.mpr ha.le), ← div_eq_inv_mul]
    exact (le_div_iff₀ ha).mpr hValue
  have hError := hTail a hLarge f hf hBound U hRep i
  have hAbs := abs_abs_sub_abs_le_abs_sub (∫ y : V, ⟪f y, φ i y⟫_ℂ ∂vol).re (⟪U, (φ i).toLp 2 vol⟫_ℂ).re
  rw [abs_sub_comm (∫ y : V, ⟪f y, φ i y⟫_ℂ ∂vol).re] at hAbs
  refine ⟨i, ?_⟩
  linarith only [hRead, hError, (le_abs_self _).trans hAbs]

#print axioms exists_annularSolenoidal_expandingCutoff_terminalRead

end NavierStokes
