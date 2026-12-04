import FourierCrossing
import FourierSourceDetector
import FourierWavelengthPayment
import Continuation

/-!
# Uniformly bounded detectors at a Fourier mass crossing

At level B the output frequencies occupy a cube of side proportional
to B divided by the viscosity. Weighting each coefficient by the
inverse cube of that scale gives a uniform coefficient sum while
the time normalization retains a fixed detector charge.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace NavierStokes

theorem SolvesOn.exists_uniform_fourierDetector_of_block_growth
    {T ν r s B : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hr : 0 ≤ r) (hrs : r ≤ s)
    (hs : s < T) (hBν : ν ≤ B) (origin : ℝ) (Q : Finset WaveVector)
    (hcard : (Q.card : ℝ) ≤ ((1536 / (2 * Real.pi)) * (B / ν) + 3) ^ 3)
    (hgrowth : let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t));
      B / 8 ≤ (∑ k ∈ Q, ‖c s k‖) - ∑ k ∈ Q, ‖c r k‖) :
    let scale := B / ν
    ∃ G : ℝ → WaveVector → ComplexVelocity, (∀ k, Continuous (fun τ => G τ k)) ∧
      (∀ τ ∈ Icc (normalizedTime scale origin r) (normalizedTime scale origin s),
        ∀ k, ‖G τ k‖ ≤ (scale ^ 3)⁻¹) ∧
      (∀ τ ∈ Icc (normalizedTime scale origin r) (normalizedTime scale origin s),
        (∑ k ∈ Q, ‖G τ k‖) ≤ (1536 / (2 * Real.pi) + 3) ^ 3) ∧
      ν / 8 ≤ (∫ τ in Ioc (normalizedTime scale origin r) (normalizedTime scale origin s),
        normalizedConvectionPairing Q scale origin u G τ).re := by
  intro scale
  have hB := hν.trans_le hBν
  have hscale : 0 < scale := div_pos hB hν
  have hscaleOne : 1 ≤ scale := (le_div_iff₀ hν).mpr (by simpa only [one_mul] using hBν)
  let weight := (scale ^ 3)⁻¹
  have hweight : 0 ≤ weight := inv_nonneg.mpr (pow_nonneg hscale.le _)
  obtain ⟨G, hG, hmode, hcharge⟩ := hu.exists_weighted_normalized_fourierDetector_of_block_growth
    hν hr hrs hs hscale hweight origin Q
  refine ⟨G, hG, hmode, ?_, ?_⟩
  · intro τ hτ
    let C := 1536 / (2 * Real.pi) + 3
    have hbox : (1536 / (2 * Real.pi)) * scale + 3 ≤ C * scale := by
      have hthree : 3 ≤ (3 : ℝ) * scale := le_mul_of_one_le_right (by norm_num) hscaleOne
      dsimp [C]
      linarith only [hthree]
    calc
      _ ≤ ∑ _k ∈ Q, weight := Finset.sum_le_sum fun k _ => hmode τ hτ k
      _ = weight * (Q.card : ℝ) := by simp [nsmul_eq_mul, mul_comm]
      _ ≤ weight * (C * scale) ^ 3 :=
        mul_le_mul_of_nonneg_left (hcard.trans (pow_le_pow_left₀ (by positivity) hbox 3)) hweight
      _ = C ^ 3 := by
        dsimp only [weight]
        rw [mul_pow, ← mul_assoc, mul_comm (scale ^ 3)⁻¹, mul_assoc,
          inv_mul_cancel₀ (pow_ne_zero _ hscale.ne'), mul_one]
  · have heq : (scale ^ 2 * weight) * (B / 8) = ν / 8 := by
      dsimp only [weight, scale]
      field_simp [hB.ne', hν.ne']
    exact heq.symm.le.trans
      ((mul_le_mul_of_nonneg_left hgrowth (mul_nonneg (sq_nonneg _) hweight)).trans hcharge)

theorem FiniteTerminalTime.exists_uniform_fourierDetector_at_first_crossing
    {T ν r B : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hT : FiniteTerminalTime ν u₀ T) (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hr : r ∈ Ico 0 T) (hBν : ν ≤ B) (origin : ℝ) (S : Finset WaveVector)
    (hS : (S.card : ℝ) * (1 + cellEnergy 0 u₀) ≤ B / 8) :
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    let scale := B / ν
    fourierMass (c r) ≤ B / 2 →
    ∃ s ∈ Ioo r T, fourierMass (c s) = B ∧ (∀ t ∈ Ico r s, fourierMass (c t) < B) ∧
      ∃ Q : Finset WaveVector, Disjoint Q S ∧
        (∀ k ∈ Q, frequencyMagnitude k < 768 * scale) ∧
        ∃ G : ℝ → WaveVector → ComplexVelocity, (∀ k, Continuous (fun τ => G τ k)) ∧
          (∀ τ ∈ Icc (normalizedTime scale origin r) (normalizedTime scale origin s),
            ∀ k, ‖G τ k‖ ≤ (scale ^ 3)⁻¹) ∧
          (∀ τ ∈ Icc (normalizedTime scale origin r) (normalizedTime scale origin s),
            (∑ k ∈ Q, ‖G τ k‖) ≤ (1536 / (2 * Real.pi) + 3) ^ 3) ∧
          ν / 8 ≤ (∫ τ in Ioc (normalizedTime scale origin r) (normalizedTime scale origin s),
            normalizedConvectionPairing Q scale origin u G τ).re := by
  intro c scale hstart
  have hB := hν.trans_le hBν
  obtain ⟨s, hs, hhit, hfirst, Q, hQS, hfreq, hcard, hgrowth⟩ :=
    hT.exists_first_bounded_fourierMass_crossing hu hν hr hB S hS hstart
  exact ⟨s, hs, hhit, hfirst, Q, hQS, hfreq,
    hu.exists_uniform_fourierDetector_of_block_growth hν hr.1 hs.1.le hs.2 hBν origin Q hcard hgrowth⟩

/-- A first Fourier mass crossing produces a paid interval past any given regular
    time. The scale can be prescribed from below while the payment coefficient stays fixed. -/
theorem FiniteTerminalTime.exists_paid_fourier_interval_after_reset
    {T ν r : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hT : FiniteTerminalTime ν u₀ T) (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀) (hmean : spatialMean u₀ = 0)
    (hr : r ∈ Ico 0 T) (a : Space) (q : ℝ) :
    ∃ w : PaidStoppingInterval (dissipationMeasure T ν a u) T
        (ν * (ν / 8) / fourierCrossingDissipationConstant),
      r < w.left ∧ q ≤ w.scale := by
  let r' := (r + T) / 2
  have hrr' : r < r' := by dsimp [r']; linarith [hr.2]
  have hr' : r' ∈ Ico 0 T := ⟨hr.1.trans hrr'.le, by dsimp [r']; linarith [hr.2]⟩
  let m := fourierMass (velocityFourierCoeff (fun x => u (x, r')))
  let B := max (ν * max 1 q) (2 * m)
  have hBν : ν ≤ B :=
    (le_mul_of_one_le_right hν.le (le_max_left 1 q)).trans (le_max_left _ _)
  have hB := hν.trans_le hBν
  have hm : m ≤ B / 2 := (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    ((mul_comm m 2).le.trans (le_max_right _ _))
  have hscaleOne : 1 ≤ B / ν := (le_div_iff₀ hν).mpr (by simpa only [one_mul] using hBν)
  have hq : q ≤ B / ν := (le_div_iff₀ hν).mpr
    ((mul_le_mul_of_nonneg_right (le_max_right 1 q) hν.le).trans ((mul_comm _ _).le.trans (le_max_left _ _)))
  have hS : ((∅ : Finset WaveVector).card : ℝ) * (1 + cellEnergy 0 u₀) ≤ B / 8 := by
    simpa using (show 0 ≤ B / 8 by positivity)
  obtain ⟨s, hs, _, _, Q, _, hfreq, G, hG, hmode, hsum, hcharge⟩ :=
    hT.exists_uniform_fourierDetector_at_first_crossing hu hν hr' hBν r' ∅ hS hm
  have hpay := hu.wavelength_payment_of_fourier_crossing_detector hν hu₀ hmean hscaleOne
    hr'.1 hs.1.le hs.2 a Q (fun k hk => (hfreq k hk).le) G hG (fun τ hτ k _ => hmode τ hτ k)
    hsum (hcharge.trans (Complex.re_le_norm _))
  exact ⟨⟨r', s, B / ν, hr'.1, hs.1, hs.2, div_pos hB hν, hpay⟩, hrr', hq⟩

theorem FiniteTerminalTime.exists_chronological_paid_fourier_intervals
    {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hT : FiniteTerminalTime ν u₀ T) (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀) (hmean : spatialMean u₀ = 0)
    (a : Space) :
    ∃ w : ℕ → PaidStoppingInterval (dissipationMeasure T ν a u) T
        (ν * (ν / 8) / fourierCrossingDissipationConstant),
      (∀ n, (w n).right < (w (n + 1)).left) ∧
      Tendsto (fun n => (w n).scale) atTop atTop ∧
      Tendsto (fun n => (w n).right) atTop (𝓝 T) ∧
      ∀ t₀ < T, Tendsto (fun n => (w n).scale ^ 2 * ((w n).right - t₀)) atTop atTop := by
  obtain ⟨w, hchrono, hscale, hleft⟩ := exists_chronological_paid_intervals hT.1
    (fun _ hr q => hT.exists_paid_fourier_interval_after_reset hu hν hu₀ hmean hr a q)
  have hright : Tendsto (fun n => (w n).right) atTop (𝓝 T) := by
    refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => Eventually.of_forall fun n => (w n).rightLtTerminal.trans hb⟩
    filter_upwards [(tendsto_order.1 hleft).1 b hb] with n hn
    exact hn.trans (w n).leftLtRight
  refine ⟨w, hchrono, hscale, hright, fun t₀ ht₀ => tendsto_atTop.2 fun b => ?_⟩
  let c := (T - t₀) / 2
  have hc : 0 < c := by dsimp [c]; linarith
  have ht₀c : t₀ + c < T := by dsimp [c]; linarith
  filter_upwards [(tendsto_order.1 hright).1 (t₀ + c) ht₀c,
    (tendsto_atTop.1 hscale) (max 1 (b / c))] with n hn hnscale
  have hscaleOne : 1 ≤ (w n).scale := (le_max_left _ _).trans hnscale
  have hb : b ≤ (w n).scale * c :=
    (div_le_iff₀ hc).mp ((le_max_right _ _).trans hnscale)
  calc
    b ≤ (w n).scale * c := hb
    _ ≤ (w n).scale ^ 2 * c := mul_le_mul_of_nonneg_right
      (by rw [sq]; exact le_mul_of_one_le_right (w n).scalePositive.le hscaleOne) hc.le
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)

theorem FiniteTerminalTime.exists_charged_fourier_scale_chain
    {T ν R : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hT : FiniteTerminalTime ν u₀ T) (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀) (hmean : spatialMean u₀ = 0)
    (a : Space) (hR : 1 < R) : Nonempty ChargedScaleChain := by
  obtain ⟨w, hchrono, hscale, _, _⟩ := hT.exists_chronological_paid_fourier_intervals hu hν hu₀ hmean a
  exact ⟨chargedScaleChain_of_chronological_intervals hu hν.le a hR
    (div_pos (mul_pos hν (by positivity)) fourierCrossingDissipationConstant_pos) w hchrono hscale⟩

end NavierStokes
