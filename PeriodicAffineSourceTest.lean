import PeriodicLowFrequencyTransport
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Fourier tests from the compact affine source

The affine strain and Taylor remainder act on the compact receiver.
Expanding the resulting velocity pairing gives an exact Fourier test
whose tail can be truncated uniformly on a regular solution window.
-/

open MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

/-- Fourier coefficient of a real test integrated on the affine chart.
    The Fourier character is evaluated at the physical point. -/
noncomputable def affineFourierTestCoefficient (B : Space →L[ℝ] Space) (x : Space)
    (Ψ : Space → Space) (k : WaveVector) (i : Fin 3) : ℂ :=
  ∫ y, (Ψ y i : ℂ) * modeCharacter k (B y + x)

theorem norm_affineFourierTestCoefficient_le (B : Space →L[ℝ] Space) (x : Space)
    {Ψ : Space → Space} (hΨ : Continuous Ψ) (hΨc : HasCompactSupport Ψ) (k : WaveVector) (i : Fin 3) :
    ‖affineFourierTestCoefficient B x Ψ k i‖ ≤ ∫ y, ‖Ψ y‖ := by
  let g (y : Space) := (Ψ y i : ℂ) * modeCharacter k (B y + x)
  have hg : Continuous g :=
    (Complex.continuous_ofReal.comp ((continuous_apply i).comp hΨ)).mul
      ((smooth_modeCharacter k).continuous.comp (B.continuous.add continuous_const))
  have hgc : HasCompactSupport g := by
    apply hΨc.mono'
    intro y hy
    by_contra hn
    have hz : Ψ y = 0 := image_eq_zero_of_notMem_tsupport hn
    exact hy (by simp [g, hz])
  change ‖∫ y, g y‖ ≤ _
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono (hg.integrable_of_hasCompactSupport hgc).norm
      (hΨ.norm.integrable_of_hasCompactSupport (hΨc.comp_left norm_zero)) fun y => by
        rw [show g y = _ from rfl, norm_mul, norm_modeCharacter, mul_one, Complex.norm_real]
        exact norm_le_pi_norm (Ψ y) i)

set_option maxHeartbeats 950000 in
/-- A compact chart test pairs exactly with the full Fourier series of
    the physical velocity, including its mean mode. -/
theorem integral_dotVelocity_affine_eq_fourier {w : Space → Space} (hw : SmoothPeriodicSolenoidal w)
    (B : Space →L[ℝ] Space) (x : Space) {Ψ : Space → Space} (hΨ : Continuous Ψ) (hΨc : HasCompactSupport Ψ) :
    (∫ y, dotVelocity (Ψ y) (w (B y + x))) =
      ∑ i : Fin 3, (∑' k, velocityFourierCoeff w k i * affineFourierTestCoefficient B x Ψ k i).re := by
  let c := velocityFourierCoeff w
  have hc : Summable (fun k => ‖c k‖) := by
    simpa only [c, waveWeight, pow_zero, one_mul] using summable_weighted_velocityFourierCoeff hw 0
  have hcoord (i : Fin 3) : Integrable (fun y => Ψ y i * w (B y + x) i) := by
    have hcont : Continuous (fun y : Space => Ψ y i * w (B y + x) i) := ((continuous_apply i).comp hΨ).mul
      ((continuous_apply i).comp (hw.1.continuous.comp (B.continuous.add continuous_const)))
    have hcompact : HasCompactSupport (fun y : Space => Ψ y i * w (B y + x) i) := by
      apply hΨc.mono'
      intro y hy
      by_contra hn
      have hz : Ψ y = 0 := image_eq_zero_of_notMem_tsupport hn
      exact hy (by simp [hz])
    exact hcont.integrable_of_hasCompactSupport hcompact
  unfold dotVelocity
  rw [integral_finset_sum _ (fun i _ => hcoord i)]
  apply Finset.sum_congr rfl
  intro i _
  let f (k : WaveVector) (y : Space) := (Ψ y i : ℂ) * modeCharacter k (B y + x) * c k i
  let g (y : Space) := (Ψ y i * w (B y + x) i : ℝ)
  have hf (k : WaveVector) : Integrable (f k) := by
    have hcont : Continuous (f k) :=
      ((Complex.continuous_ofReal.comp ((continuous_apply i).comp hΨ)).mul
        ((smooth_modeCharacter k).continuous.comp (B.continuous.add continuous_const))).mul continuous_const
    have hsupport : HasCompactSupport (f k) := by
      apply hΨc.mono'
      intro y hy
      by_contra hn
      have hz : Ψ y = 0 := image_eq_zero_of_notMem_tsupport hn
      exact hy (by simp [f, hz])
    exact hcont.integrable_of_hasCompactSupport hsupport
  have hΨnorm : Integrable (fun y => ‖Ψ y‖) :=
    hΨ.norm.integrable_of_hasCompactSupport (hΨc.comp_left norm_zero)
  have hsum : Summable (fun k => ∫ y, ‖f k y‖) := by
    apply (hc.mul_right (∫ y, ‖Ψ y‖)).of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
    intro k
    rw [← integral_const_mul]
    apply integral_mono (hf k).norm (hΨnorm.const_mul _)
    intro y
    simp only [f, norm_mul, norm_modeCharacter, Complex.norm_real, mul_one]
    rw [mul_comm ‖c k‖]
    exact mul_le_mul (norm_le_pi_norm (Ψ y) i) (norm_le_pi_norm (c k) i) (norm_nonneg _) (norm_nonneg _)
  have hseries (y : Space) : (∑' k, f k y) = (g y : ℂ) := by
    have he (k : WaveVector) : f k y = (Ψ y i : ℂ) * (c k i * modeCharacter k (B y + x)) := by
      unfold f
      ring
    simp_rw [he]
    rw [tsum_mul_left]
    change (Ψ y i : ℂ) * velocityFourierSeries c (B y + x) i = _
    rw [velocityFourierSeries_initial hw]
    simp only [g, complexifyVelocity_apply, Complex.ofReal_mul]
  have hInt : Integrable (fun y => (g y : ℂ)) := Complex.ofRealCLM.integrable_comp (hcoord i)
  have hcoef (k : WaveVector) : (∫ y, f k y) = c k i * affineFourierTestCoefficient B x Ψ k i := by
    exact (integral_mul_const (c k i) (fun y => (Ψ y i : ℂ) * modeCharacter k (B y + x))).trans
      (mul_comm _ _)
  have he := integral_tsum_of_summable_integral_norm hf hsum
  simp_rw [hcoef, hseries] at he
  change (∫ y, g y) = (∑' k, c k i * affineFourierTestCoefficient B x Ψ k i).re
  calc
    _ = (∫ y, (g y : ℂ)).re := by simpa only [Complex.ofReal_re] using integral_re hInt
    _ = _ := congrArg Complex.re he.symm

set_option maxHeartbeats 720000 in
/-- Truncating a compact chart test costs only its integrated amplitude
    times the physical Fourier mass outside the retained modes. -/
theorem abs_integral_dotVelocity_affine_sub_fourierSum_le {w : Space → Space}
    (hw : SmoothPeriodicSolenoidal w)
    (B : Space →L[ℝ] Space) (x : Space) {Ψ : Space → Space}
    (hΨ : Continuous Ψ) (hΨc : HasCompactSupport Ψ) (S : Finset WaveVector) :
    |(∫ y, dotVelocity (Ψ y) (w (B y + x))) -
        ∑ i : Fin 3, (∑ k ∈ S, velocityFourierCoeff w k i * affineFourierTestCoefficient B x Ψ k i).re| ≤
      (3 * ∫ y, ‖Ψ y‖) * ∑' k : {k // k ∉ S}, ‖velocityFourierCoeff w k‖ := by
  let c := velocityFourierCoeff w
  let D := ∫ y, ‖Ψ y‖
  let g (i : Fin 3) (k : WaveVector) := c k i * affineFourierTestCoefficient B x Ψ k i
  have hD : 0 ≤ D := integral_nonneg fun _ => norm_nonneg _
  have hc : Summable (fun k => ‖c k‖) := by
    simpa only [c, waveWeight, pow_zero, one_mul] using summable_weighted_velocityFourierCoeff hw 0
  have hterm (i : Fin 3) (k : WaveVector) : ‖g i k‖ ≤ ‖c k‖ * D := by
    rw [show g i k = _ from rfl, norm_mul]
    exact mul_le_mul (norm_le_pi_norm (c k) i) (norm_affineFourierTestCoefficient_le B x hΨ hΨc k i)
      (norm_nonneg _) (norm_nonneg _)
  have hg (i : Fin 3) : Summable (fun k => ‖g i k‖) :=
    (hc.mul_right D).of_nonneg_of_le (fun _ => norm_nonneg _) (hterm i)
  let A := ∑' k : {k // k ∉ S}, ‖c k‖
  have hcoord (i : Fin 3) :
      |(∑' k, g i k).re - (∑ k ∈ S, g i k).re| ≤ D * A := by
    have hsplit := (hg i).of_norm.sum_add_tsum_subtype_compl S
    have he : (∑' k, g i k).re - (∑ k ∈ S, g i k).re =
        (∑' k : {k // k ∉ S}, g i k).re := by rw [← hsplit, Complex.add_re, add_sub_cancel_left]
    have ht := (hg i).comp_injective (i := (Subtype.val : {k // k ∉ S} → WaveVector)) Subtype.val_injective
    rw [he]
    calc
      _ ≤ ‖∑' k : {k // k ∉ S}, g i k‖ := Complex.abs_re_le_norm _
      _ ≤ ∑' k : {k // k ∉ S}, ‖g i k‖ := norm_tsum_le_tsum_norm ht
      _ ≤ ∑' k : {k // k ∉ S}, ‖c k‖ * D :=
        ht.tsum_le_tsum (fun k => hterm i k) ((hc.mul_right D).comp_injective Subtype.val_injective)
      _ = D * A := by rw [tsum_mul_right, mul_comm]
  rw [integral_dotVelocity_affine_eq_fourier hw B x hΨ hΨc, ← Finset.sum_sub_distrib]
  change |∑ i : Fin 3, ((∑' k, g i k).re - (∑ k ∈ S, g i k).re)| ≤ (3 * D) * A
  calc
    _ ≤ ∑ i : Fin 3, |(∑' k, g i k).re - (∑ k ∈ S, g i k).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin 3, D * A := Finset.sum_le_sum fun i _ => hcoord i
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

/-- The chart adjoint paired with the physical velocity after moving the
    transpose of the chart map off the velocity. -/
noncomputable def parabolicAffineLowReceiver (a : ℝ) (e : Space ≃L[ℝ] Space)
    (U : Space → Space) (x : Space) (Ψ : Space → Space) (y : Space) : Space :=
  (a⁻¹ • e.toContinuousLinearMap) (parabolicAffineLowAdjoint a e U x Ψ y)

theorem continuous_parabolicAffineLowReceiver (a : ℝ) (e : Space ≃L[ℝ] Space)
    {U Ψ : Space → Space} (hU : ContDiff ℝ 1 U) (hΨ : ContDiff ℝ 1 Ψ) (x : Space) :
    Continuous (parabolicAffineLowReceiver a e U x Ψ) :=
  (ContinuousLinearMap.continuous _).comp (continuous_parabolicAffineLowAdjoint a e hU hΨ x)

theorem hasCompactSupport_parabolicAffineLowReceiver (a : ℝ) (e : Space ≃L[ℝ] Space)
    (U : Space → Space) (x : Space) {Ψ : Space → Space} (hΨc : HasCompactSupport Ψ) :
    HasCompactSupport (parabolicAffineLowReceiver a e U x Ψ) := by
  have h : HasCompactSupport (parabolicAffineLowAdjoint a e U x Ψ) :=
    hΨc.of_isClosed_subset (isClosed_tsupport _) (tsupport_parabolicAffineLowAdjoint_subset a e U x Ψ)
  exact h.comp_left (map_zero (a⁻¹ • e.toContinuousLinearMap))

theorem integral_parabolicAffineLowSource_eq_receiver (scale : ℝˣ) (e : Space ≃L[ℝ] Space)
    {w U Ψ : Space → Space} (hw : SmoothPeriodicSolenoidal w) (hU : ContDiff ℝ 1 U)
    (hdiv : ∀ z, spatialDivergence U z = 0) (hΨ : ContDiff ℝ 1 Ψ) (hΨc : HasCompactSupport Ψ) (x : Space) :
    let a : ℝ := scale
    let B := a⁻¹ • e.toContinuousLinearMap
    let W : Velocity := fun z => spatialTranspose B (w (B z.1 + x))
    (∫ y, dotVelocity (Ψ y) (parabolicAffineLowSource a e (fderiv ℝ U x)
      (spatialAffineRemainder U x (B y)) W (y, 0))) =
        ∫ y, dotVelocity (parabolicAffineLowReceiver a e U x Ψ y) (w (B y + x)) := by
  intro a B W
  have hW : ContDiff ℝ 1 (fun y => W (y, 0)) :=
    (spatialTranspose B).contDiff.comp ((hw.1.of_le (by simp)).comp (B.contDiff.add contDiff_const))
  have h := integral_parabolicAffineLowSource_eq_adjoint scale e hU hdiv hΨ hΨc x W 0 hW
  change _ = ∫ y, dotVelocity (parabolicAffineLowAdjoint a e U x Ψ y)
    (spatialTranspose B (w (B y + x))) at h
  refine h.trans (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_))
  have hcomm (v z : Space) : dotVelocity v z = dotVelocity z v := by simp [dotVelocity, mul_comm]
  calc
    _ = dotVelocity (spatialTranspose B (w (B y + x))) (parabolicAffineLowAdjoint a e U x Ψ y) := hcomm _ _
    _ = dotVelocity (w (B y + x)) (parabolicAffineLowReceiver a e U x Ψ y) := dotVelocity_spatialTranspose B _ _
    _ = _ := hcomm _ _

/-- The chart source paired with a compact test has an exact Fourier
    expansion, with the derivatives on the receiver. -/
theorem integral_parabolicAffineLowSource_eq_fourier (scale : ℝˣ) (e : Space ≃L[ℝ] Space)
    {w U Ψ : Space → Space} (hw : SmoothPeriodicSolenoidal w) (hU : ContDiff ℝ 1 U)
    (hdiv : ∀ z, spatialDivergence U z = 0) (hΨ : ContDiff ℝ 1 Ψ) (hΨc : HasCompactSupport Ψ) (x : Space) :
    let a : ℝ := scale
    let B := a⁻¹ • e.toContinuousLinearMap
    let W : Velocity := fun z => spatialTranspose B (w (B z.1 + x))
    let Φ := parabolicAffineLowReceiver a e U x Ψ
    (∫ y, dotVelocity (Ψ y) (parabolicAffineLowSource a e (fderiv ℝ U x)
      (spatialAffineRemainder U x (B y)) W (y, 0))) =
      ∑ i : Fin 3, (∑' k, velocityFourierCoeff w k i * affineFourierTestCoefficient B x Φ k i).re := by
  intro a B W Φ
  exact (integral_parabolicAffineLowSource_eq_receiver scale e hw hU hdiv hΨ hΨc x).trans
    (integral_dotVelocity_affine_eq_fourier hw B x (continuous_parabolicAffineLowReceiver a e hU hΨ x)
      (hasCompactSupport_parabolicAffineLowReceiver a e U x hΨc))

theorem abs_parabolicAffineLowSource_sub_fourierSum_le (scale : ℝˣ) (e : Space ≃L[ℝ] Space)
    {w U Ψ : Space → Space} (hw : SmoothPeriodicSolenoidal w) (hU : ContDiff ℝ 1 U)
    (hdiv : ∀ z, spatialDivergence U z = 0) (hΨ : ContDiff ℝ 1 Ψ) (hΨc : HasCompactSupport Ψ)
    (x : Space) (S : Finset WaveVector) :
    let a : ℝ := scale
    let B := a⁻¹ • e.toContinuousLinearMap
    let W : Velocity := fun z => spatialTranspose B (w (B z.1 + x))
    let Φ := parabolicAffineLowReceiver a e U x Ψ
    |(∫ y, dotVelocity (Ψ y) (parabolicAffineLowSource a e (fderiv ℝ U x)
      (spatialAffineRemainder U x (B y)) W (y, 0))) -
      ∑ i : Fin 3, (∑ k ∈ S, velocityFourierCoeff w k i * affineFourierTestCoefficient B x Φ k i).re| ≤
      (3 * ∫ y, ‖Φ y‖) * ∑' k : {k // k ∉ S}, ‖velocityFourierCoeff w k‖ := by
  intro a B W Φ
  rw [integral_parabolicAffineLowSource_eq_receiver scale e hw hU hdiv hΨ hΨc x]
  exact abs_integral_dotVelocity_affine_sub_fourierSum_le hw B x
    (continuous_parabolicAffineLowReceiver a e hU hΨ x) (hasCompactSupport_parabolicAffineLowReceiver a e U x hΨc) S

set_option maxHeartbeats 1050000 in
/-- A single Fourier list approximates all low affine source pairings on
    a regular prefix for bounded charts and core tests. It is chosen
    before the root scale, the chart center, and the test. -/
theorem SolvesOn.exists_recurrent_affineLow_fourier_cutoff {T ν t₀ s θ R E L ε : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (ht₀ : t₀ ∈ Ico 0 T) (hs : s < T)
    (hθ₁ : (1 / 2 : ℝ) < θ) (hθ₂ : θ < 4 / 5)
    (hE : 1 ≤ E) (hL : 0 ≤ L) (hε : 0 < ε) :
    ∃ Λ ≥ (1 : ℝ), ∃ S : Finset WaveVector, ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) →
      let a : ℝ := scale
      let M := a ^ θ
      a * highVelocityEnergy (fun x => u (x, t₀)) M ≤ ε ∧
      ∀ t ∈ Icc 0 s, ∀ (e : Space ≃L[ℝ] Space), ‖e.toContinuousLinearMap‖ ≤ E →
        ‖e.symm.toContinuousLinearMap‖ ≤ E → ∀ (x : Space) (Ψ : Space → Space),
        ContDiff ℝ 1 Ψ → HasCompactSupport Ψ → (∀ y ∈ tsupport Ψ, ‖e y‖ ≤ R) →
        (∫ y, (‖Ψ y‖ + ‖fderiv ℝ Ψ y‖)) ≤ L →
        let w (y : Space) := u (y, t)
        let U := periodicLowFrequencyVelocity M w
        let B := a⁻¹ • e.toContinuousLinearMap
        let W : Velocity := fun z => spatialTranspose B (w (B z.1 + x))
        let Φ := parabolicAffineLowReceiver a e U x Ψ
        |(∫ y, dotVelocity (Ψ y) (parabolicAffineLowSource a e (fderiv ℝ U x)
          (spatialAffineRemainder U x (B y)) W (y, 0))) -
          ∑ i : Fin 3, (∑ k ∈ S, velocityFourierCoeff w k i * affineFourierTestCoefficient B x Φ k i).re| ≤ ε := by
  obtain ⟨Λ, hΛ, hsmall⟩ := hu.exists_recurrent_lowFrequency_affine_reset_scale (R := R) hν ht₀ hθ₁ hθ₂ hε
  let D := (ε * E ^ 3) * L
  let δ := ε / (3 * D + 1)
  have hE₀ : 0 ≤ E := zero_le_one.trans hE
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hden : 0 < 3 * D + 1 := by positivity
  have hδ : 0 < δ := div_pos hε hden
  obtain ⟨S, htail⟩ := hu.exists_small_weighted_tail_on_prefix hs 0 hδ
  refine ⟨Λ, hΛ, S, ?_⟩
  intro scale hscale a M
  obtain ⟨hreset, hlow⟩ := hsmall a hscale
  refine ⟨hreset, ?_⟩
  intro t ht e he hei x Ψ hΨ hΨc hcore htest w U B W Φ
  have ha₁ : 1 ≤ a := hΛ.trans hscale
  have ha : 0 < a := zero_lt_one.trans_le ha₁
  have ht' : t ∈ Ico 0 T := ⟨ht.1, ht.2.trans_lt hs⟩
  have hw : SmoothPeriodicSolenoidal w := hu.smoothPeriodicSolenoidal_slice ht'
  have hU : ContDiff ℝ 1 U := by
    apply contDiff_pi.mpr
    intro j
    exact Complex.reCLM.contDiff.comp ((smooth_scalarPolynomial (annularCutoffModes M)
      (fun k => velocityFourierCoeff w k j)).of_le (by simp))
  obtain ⟨_, hA, hR⟩ := hlow t ht' x
  have hdiv : ∀ z, spatialDivergence U z = 0 := hu.periodicLowFrequencyVelocity_divergence_zero ht'
  have hr (y : Space) (hy : y ∈ tsupport Ψ) : ‖spatialAffineRemainder U x (a⁻¹ • e y)‖ ≤ ε * a := by
    have hdist : ‖(x + a⁻¹ • e y) - x‖ ≤ R / a := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le), div_eq_mul_inv, mul_comm R]
      exact mul_le_mul_of_nonneg_left (hcore y hy) (inv_nonneg.mpr ha.le)
    simpa only [spatialAffineRemainder, add_sub_cancel_left] using hR (x + a⁻¹ • e y) hdist
  have hB : ‖B‖ ≤ E := by
    dsimp only [B]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ ha₁)).trans he
  have hΦ (y : Space) : ‖Φ y‖ ≤ (ε * E ^ 3) * (‖Ψ y‖ + ‖fderiv ℝ Ψ y‖) := by
    calc
      _ ≤ ‖B‖ * ‖parabolicAffineLowAdjoint a e U x Ψ y‖ := B.le_opNorm _
      _ ≤ E * ((ε * E) * (E * ‖Ψ y‖ + ‖fderiv ℝ Ψ y‖)) := by
        have hb := norm_parabolicAffineLowAdjoint_le scale e ha U x Ψ hA hr y
        refine mul_le_mul hB (hb.trans ?_) (norm_nonneg _) hE₀
        gcongr
      _ ≤ E * ((ε * E) * (E * ‖Ψ y‖ + E * ‖fderiv ℝ Ψ y‖)) := by
        gcongr
        exact le_mul_of_one_le_left (norm_nonneg _) hE
      _ = _ := by ring
  have hΨD : Integrable (fun y => ‖Ψ y‖ + ‖fderiv ℝ Ψ y‖) :=
    (hΨ.continuous.norm.add (hΨ.continuous_fderiv one_ne_zero).norm).integrable_of_hasCompactSupport
      ((hΨc.comp_left norm_zero).add ((hΨc.fderiv (𝕜 := ℝ)).comp_left norm_zero))
  have hbound : (∫ y, ‖Φ y‖) ≤ D := by
    have hi : Integrable (fun y => ‖Φ y‖) :=
      (continuous_parabolicAffineLowReceiver a e hU hΨ x).norm.integrable_of_hasCompactSupport
        ((hasCompactSupport_parabolicAffineLowReceiver a e U x hΨc).comp_left norm_zero)
    refine (integral_mono hi (hΨD.const_mul _) hΦ).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left htest (by positivity)
  have htail' : (∑' k : {k // k ∉ S}, ‖velocityFourierCoeff w k‖) < δ := by
    simpa only [w, waveWeight, pow_zero, one_mul] using htail t ht
  have h := abs_parabolicAffineLowSource_sub_fourierSum_le scale e hw hU hdiv hΨ hΨc x S
  refine h.trans ?_
  calc
    _ ≤ (3 * D) * δ := mul_le_mul
      (mul_le_mul_of_nonneg_left hbound (by norm_num)) htail'.le
      (tsum_nonneg fun _ => norm_nonneg _) (by positivity)
    _ ≤ ε := by
      dsimp only [δ]
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hden).mpr
      linarith only [show ε * (3 * D + 1) = 3 * D * ε + ε by ring, hε]

end NavierStokes
