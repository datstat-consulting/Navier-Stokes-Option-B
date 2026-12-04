import PeriodicAffineSourceTest

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

set_option maxHeartbeats 1500000 in
/-- The root threshold for the low affine source is chosen before the
    regular terminal prefix. The Fourier list may then be selected for
    that prefix, before the scale, chart, and test are chosen. -/
theorem SolvesOn.exists_recurrent_affineLow_cutoff_uniform_horizon
    {T ν t₀ θ R E L ε : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (ht₀ : t₀ ∈ Ico 0 T)
    (hθ₁ : (1 / 2 : ℝ) < θ) (hθ₂ : θ < 4 / 5)
    (hE : 1 ≤ E) (hL : 0 ≤ L) (hε : 0 < ε) :
    ∃ Λ ≥ (1 : ℝ), ∀ s < T, ∃ S : Finset WaveVector, ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) →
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
  refine ⟨Λ, hΛ, ?_⟩
  intro s hs
  let D := (ε * E ^ 3) * L
  let δ := ε / (3 * D + 1)
  have hE₀ : 0 ≤ E := zero_le_one.trans hE
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hden : 0 < 3 * D + 1 := by positivity
  have hδ : 0 < δ := div_pos hε hden
  obtain ⟨S, htail⟩ := hu.exists_small_weighted_tail_on_prefix hs 0 hδ
  refine ⟨S, ?_⟩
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
