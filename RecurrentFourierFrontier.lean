import FourierCrossingDetector
import PeriodicPacketFrame

/-!
# Terminal Fourier energy at a paid crossing

The paid detector keeps an output band above a growing cutoff. Its terminal
energy has a scale-independent lower bound in the same normalization in
which the regular reset energy tends to zero.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NavierStokes

noncomputable def velocityModeEnergy (w : Space → Space) (k : WaveVector) : ℝ :=
  ∑ i : Fin 3, ‖velocityFourierCoeff w k i‖ ^ 2

theorem velocityModeEnergy_nonneg (w : Space → Space) (k : WaveVector) : 0 ≤ velocityModeEnergy w k :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem norm_velocityFourierCoeff_sq_le_modeEnergy (w : Space → Space) (k : WaveVector) :
    ‖velocityFourierCoeff w k‖ ^ 2 ≤ velocityModeEnergy w k := by
  apply (Real.le_sqrt (norm_nonneg _) (velocityModeEnergy_nonneg w k)).mp
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  apply (Real.le_sqrt (norm_nonneg _) (velocityModeEnergy_nonneg w k)).mpr
  exact Finset.single_le_sum (fun j _ => sq_nonneg (‖velocityFourierCoeff w k j‖)) (Finset.mem_univ i)

theorem velocityModeEnergy_hasSum {w : Space → Space} (hw : Continuous w)
    (hper : PeriodicField w) (a : Space) : HasSum (velocityModeEnergy w) (cellEnergy a w) := by
  let c (i : Fin 3) (x : Space) : ℂ := complexifyVelocity (w x) i
  have hc (i : Fin 3) : Continuous (c i) := (continuous_apply i).comp (complexifyVelocity.continuous.comp hw)
  have hp (i : Fin 3) (x : Space) (j : Fin 3) : c i (x + basis j) = c i x := by simp only [c, hper x j]
  have hcoeff (i : Fin 3) (k : WaveVector) : periodicFourierCoeff (c i) k = velocityFourierCoeff w k i :=
    periodicFourierCoeff_component (complexifyVelocity.continuous.comp hw)
      (fun x j => congrArg complexifyVelocity (hper x j)) k i
  have hsq (i : Fin 3) (x : Space) : ‖c i x‖ ^ 2 = (w x i) ^ 2 := by
    change ‖(w x i : ℂ)‖ ^ 2 = _
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hh (i : Fin 3) : HasSum (fun k => ‖velocityFourierCoeff w k i‖ ^ 2)
      (cellIntegral a (fun x => (w x i) ^ 2)) := by
    simpa only [hcoeff, hsq] using periodicFourierCoeff_hasSum_sq (hc i) (hp i) a
  have h := hasSum_sum (s := Finset.univ) (fun i _ => hh i)
  have he : (∑ i : Fin 3, cellIntegral a (fun x => (w x i) ^ 2)) = cellEnergy a w := by
    unfold cellEnergy squaredSpeed
    exact (cellIntegral_sum a _ (fun i => ((continuous_apply i).comp hw).pow 2)).symm
  simpa only [velocityModeEnergy, he] using h

theorem fourierMass_finset_sq_le_card_mul_modeEnergy (w : Space → Space) (S : Finset WaveVector) :
    (∑ k ∈ S, ‖velocityFourierCoeff w k‖) ^ 2 ≤ (S.card : ℝ) * (∑ k ∈ S, velocityModeEnergy w k) := by
  calc
    _ ≤ (S.card : ℝ) * (∑ k ∈ S, ‖velocityFourierCoeff w k‖ ^ 2) := by
      simpa [mul_comm] using Finset.sum_mul_sq_le_sq_mul_sq S
        (fun k => ‖velocityFourierCoeff w k‖) (fun _ => (1 : ℝ))
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun k _ => norm_velocityFourierCoeff_sq_le_modeEnergy w k) (Nat.cast_nonneg _)

private noncomputable def lowFrequencyBox (cutoff : ℝ) : Finset WaveVector :=
  waveBox ⌈cutoff / (2 * Real.pi)⌉₊

private theorem mem_lowFrequencyBox_of_le {cutoff : ℝ} {k : WaveVector}
    (hk : frequencyMagnitude k ≤ cutoff) : k ∈ lowFrequencyBox cutoff := by
  have hfreq : Real.sqrt (waveLengthSq k) ≤ cutoff / (2 * Real.pi) :=
    (le_div_iff₀ (show 0 < 2 * Real.pi by positivity)).mpr
      (by simpa only [frequencyMagnitude, mul_comm (2 * Real.pi)] using hk)
  exact mem_waveBox.mpr fun i => (wave_coordinate_le k i).trans (hfreq.trans (Nat.le_ceil _))

private theorem card_lowFrequencyBox_le {cutoff : ℝ} (hc : 1 ≤ cutoff) :
    ((lowFrequencyBox cutoff).card : ℝ) ≤ ((2 / (2 * Real.pi) + 3) * cutoff) ^ 3 := by
  have hceil := (Nat.ceil_lt_add_one (show 0 ≤ cutoff / (2 * Real.pi) by positivity)).le
  have hbase : 2 * (⌈cutoff / (2 * Real.pi)⌉₊ : ℝ) + 1 ≤ (2 / (2 * Real.pi) + 3) * cutoff := by
    have hc₃ : 3 ≤ 3 * cutoff := le_mul_of_one_le_right (by norm_num) hc
    calc
      _ ≤ 2 * (cutoff / (2 * Real.pi) + 1) + 1 := by linarith
      _ = (2 / (2 * Real.pi)) * cutoff + 3 := by ring
      _ ≤ (2 / (2 * Real.pi)) * cutoff + 3 * cutoff := add_le_add le_rfl hc₃
      _ = _ := by ring
  rw [lowFrequencyBox, waveBox_card_eq, Nat.cast_pow, Nat.cast_add, Nat.cast_mul]
  push_cast
  exact pow_le_pow_left₀ (by positivity) hbase 3

noncomputable def fourierFrontierEnergy (ν : ℝ) : ℝ :=
  (ν / 8) ^ 2 / (1536 / (2 * Real.pi) + 3) ^ 3

theorem fourierFrontierEnergy_pos {ν : ℝ} (hν : 0 < ν) : 0 < fourierFrontierEnergy ν := by
  unfold fourierFrontierEnergy
  positivity

private theorem fourierFrontierEnergy_le_of_mass {u : Velocity} {s ν scale : ℝ}
    (hν : 0 < ν) (hscale : 1 ≤ scale) {Q : Finset WaveVector}
    (hcard : (Q.card : ℝ) ≤ ((1536 / (2 * Real.pi)) * scale + 3) ^ 3)
    (hmass : ν * scale / 8 ≤ ∑ k ∈ Q, ‖velocityFourierCoeff (fun x => u (x, s)) k‖) :
    fourierFrontierEnergy ν ≤ scale * ∑ k ∈ Q, velocityModeEnergy (fun x => u (x, s)) k := by
  let C : ℝ := 1536 / (2 * Real.pi) + 3
  let E := ∑ k ∈ Q, velocityModeEnergy (fun x => u (x, s)) k
  have hE : 0 ≤ E := Finset.sum_nonneg fun k _ => velocityModeEnergy_nonneg _ k
  have hC : 0 < C := by dsimp [C]; positivity
  have hsp : 0 < scale := zero_lt_one.trans_le hscale
  have hc : (Q.card : ℝ) ≤ C ^ 3 * scale ^ 3 := calc
    _ ≤ ((1536 / (2 * Real.pi)) * scale + 3) ^ 3 := hcard
    _ ≤ (C * scale) ^ 3 := by
      have h3 : 3 ≤ 3 * scale := le_mul_of_one_le_right (by norm_num) hscale
      apply pow_le_pow_left₀ (by positivity)
      dsimp [C]
      linarith
    _ = _ := mul_pow ..
  have hsq : (ν * scale / 8) ^ 2 ≤ C ^ 3 * scale ^ 3 * E :=
    ((pow_le_pow_left₀ (by positivity) hmass 2).trans (fourierMass_finset_sq_le_card_mul_modeEnergy _ Q)).trans
      (mul_le_mul_of_nonneg_right hc hE)
  change (ν / 8) ^ 2 / C ^ 3 ≤ scale * E
  apply (div_le_iff₀ (pow_pos hC _)).mpr
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hsp)).mp
  convert hsq using 1 <;> ring

/-- A paid interval together with the terminal spectral witness required in a
    recurrent block. The auxiliary parameter fixes the scale and the reset cutoff. -/
structure FourierFrontierInterval {T ν : ℝ} (u : Velocity) (a : Space) where
  paid : PaidStoppingInterval (dissipationMeasure T ν a u) T (ν * (ν / 8) / fourierCrossingDissipationConstant)
  parameter : ℝ
  parameterGeOne : 1 ≤ parameter
  scaleEq : paid.scale = parameter ^ 5
  output : Finset WaveVector
  aboveResetCutoff : ∀ k ∈ output, parameter ^ 3 < frequencyMagnitude k
  belowOutputCutoff : ∀ k ∈ output, frequencyMagnitude k < 768 * paid.scale
  terminalEnergy : fourierFrontierEnergy ν ≤
    paid.scale * ∑ k ∈ output, velocityModeEnergy (fun x => u (x, paid.right)) k

theorem FiniteTerminalTime.exists_fourierFrontierInterval_after_reset
    {T ν r : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hT : FiniteTerminalTime ν u₀ T) (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀) (hmean : spatialMean u₀ = 0)
    (hr : r ∈ Ico 0 T) (a : Space) (q : ℝ) :
    ∃ w : FourierFrontierInterval (T := T) (ν := ν) u a, r < w.paid.left ∧ q ≤ w.paid.scale := by
  let r' := (r + T) / 2
  have hrr' : r < r' := by dsimp [r']; linarith [hr.2]
  have hr' : r' ∈ Ico 0 T := ⟨hr.1.trans hrr'.le, by dsimp [r']; linarith [hr.2]⟩
  let m := fourierMass (velocityFourierCoeff (fun x => u (x, r')))
  let E := cellEnergy 0 u₀
  let C := (2 / (2 * Real.pi) + 3) ^ 3
  let ρ := max 1 (max q (max (2 * m / ν) (C * E / (ν / 8) ^ 2)))
  let scale := ρ ^ 5
  let B := ν * scale
  let S := lowFrequencyBox (ρ ^ 3)
  have hρ : 1 ≤ ρ := le_max_left _ _
  have hρp : 0 < ρ := zero_lt_one.trans_le hρ
  have hρscale : ρ ≤ scale := by
    change ρ ≤ ρ ^ 5
    simpa using pow_le_pow_right₀ hρ (show 1 ≤ 5 by norm_num)
  have hscale : 1 ≤ scale := hρ.trans hρscale
  have hBν : ν ≤ B := le_mul_of_one_le_right hν.le hscale
  have hB := hν.trans_le hBν
  have hscale' : B / ν = scale := by dsimp only [B]; field_simp [hν.ne']
  have hq : q ≤ scale := ((le_max_left _ _).trans (le_max_right _ _)).trans hρscale
  have hm : m ≤ B / 2 := by
    have hh : 2 * m / ν ≤ ρ := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have h := (div_le_iff₀ hν).mp (hh.trans hρscale)
    dsimp only [B]
    linarith only [h, mul_comm scale ν]
  have hexcl (t : ℝ) (ht : t ∈ Ico 0 T) :
      (∑ k ∈ S, ‖velocityFourierCoeff (fun x => u (x, t)) k‖) ≤ B / 8 := by
    let w (x : Space) := u (x, t)
    have hw := hu.smoothPeriodicSolenoidal_slice ht
    have hsum := velocityModeEnergy_hasSum hw.1.continuous hw.2.1 0
    have hsE : (∑ k ∈ S, velocityModeEnergy w k) ≤ E :=
      (hsum.summable.sum_le_tsum S (fun k _ => velocityModeEnergy_nonneg w k)).trans
        (hsum.tsum_eq.trans_le (cellEnergy_le_initial hu hν.le ht 0))
    have hcard : (S.card : ℝ) ≤ C * ρ ^ 9 := by
      have hp : 1 ≤ ρ ^ 3 := one_le_pow₀ hρ
      have hc := card_lowFrequencyBox_le hp
      convert hc using 1
      dsimp only [C]
      ring
    have htarget : C * E ≤ (ν / 8) ^ 2 * ρ := by
      have hlarge : C * E / (ν / 8) ^ 2 ≤ ρ :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      have hprod := (div_le_iff₀ (sq_pos_of_pos (by positivity : 0 < ν / 8))).mp hlarge
      simpa only [mul_comm ρ] using hprod
    apply (le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by positivity : 0 ≤ B / 8))
    calc
      (∑ k ∈ S, ‖velocityFourierCoeff w k‖) ^ 2 ≤ (S.card : ℝ) * ∑ k ∈ S, velocityModeEnergy w k :=
        fourierMass_finset_sq_le_card_mul_modeEnergy w S
      _ ≤ (C * ρ ^ 9) * E := mul_le_mul hcard hsE
        (Finset.sum_nonneg fun k _ => velocityModeEnergy_nonneg w k) (by dsimp [C]; positivity)
      _ = (C * E) * ρ ^ 9 := by ring
      _ ≤ ((ν / 8) ^ 2 * ρ) * ρ ^ 9 := mul_le_mul_of_nonneg_right htarget (by positivity)
      _ = (B / 8) ^ 2 := by dsimp only [B, scale]; ring
  obtain ⟨s, hs, _, _, Q, hQS, hfreq, hcard, hgrowth⟩ :=
    hT.exists_first_bounded_fourierMass_crossing_of_excluded_mass_le hu hν hr' hB S hexcl hm
  have habove (k : WaveVector) (hk : k ∈ Q) : ρ ^ 3 < frequencyMagnitude k :=
    lt_of_not_ge fun hk' => (Finset.disjoint_left.mp hQS hk) (mem_lowFrequencyBox_of_le hk')
  have hmass : ν * scale / 8 ≤ ∑ k ∈ Q, ‖velocityFourierCoeff (fun x => u (x, s)) k‖ := by
    have h0 : 0 ≤ ∑ k ∈ Q, ‖velocityFourierCoeff (fun x => u (x, r')) k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith only [hgrowth, h0]
  have hterminal := fourierFrontierEnergy_le_of_mass hν hscale (by simpa only [hscale'] using hcard) hmass
  obtain ⟨G, hG, hmode, hsum, hcharge⟩ :=
    hu.exists_uniform_fourierDetector_of_block_growth hν hr'.1 hs.1.le hs.2 hBν r' Q hcard hgrowth
  have hpay := hu.wavelength_payment_of_fourier_crossing_detector hν hu₀ hmean
    (show 1 ≤ B / ν by rwa [hscale']) hr'.1 hs.1.le hs.2 a Q (fun k hk => (hfreq k hk).le)
    G hG (fun τ hτ k _ => hmode τ hτ k) hsum (hcharge.trans (Complex.re_le_norm _))
  rw [hscale'] at hpay
  exact ⟨⟨⟨r', s, scale, hr'.1, hs.1, hs.2, zero_lt_one.trans_le hscale, hpay⟩, ρ, hρ, rfl,
    Q, habove, fun k hk => by simpa only [hscale'] using hfreq k hk, hterminal⟩, hrr', hq⟩

noncomputable def highVelocityEnergy (w : Space → Space) (cutoff : ℝ) : ℝ :=
  ∑' k, if cutoff ≤ frequencyMagnitude k then velocityModeEnergy w k else 0

private theorem highVelocityEnergy_nonneg (w : Space → Space) (cutoff : ℝ) :
    0 ≤ highVelocityEnergy w cutoff :=
  tsum_nonneg fun k => by split <;> simp only [velocityModeEnergy_nonneg, le_rfl]

private theorem summable_highVelocityEnergy {w : Space → Space} (hw : Continuous w)
    (hper : PeriodicField w) (cutoff : ℝ) :
    Summable fun k => if cutoff ≤ frequencyMagnitude k then velocityModeEnergy w k else 0 :=
  (velocityModeEnergy_hasSum hw hper 0).summable.of_nonneg_of_le
    (fun k => by split <;> simp only [velocityModeEnergy_nonneg, le_rfl])
    (fun k => by split <;> simp only [velocityModeEnergy_nonneg, le_rfl])

theorem velocityModeEnergy_sum_le_highVelocityEnergy {w : Space → Space} (hw : Continuous w)
    (hper : PeriodicField w) {cutoff : ℝ} (Q : Finset WaveVector)
    (hQ : ∀ k ∈ Q, cutoff ≤ frequencyMagnitude k) :
    (∑ k ∈ Q, velocityModeEnergy w k) ≤ highVelocityEnergy w cutoff := by
  calc
    _ = ∑ k ∈ Q, if cutoff ≤ frequencyMagnitude k then velocityModeEnergy w k else 0 :=
      Finset.sum_congr rfl fun k hk => (if_pos (hQ k hk)).symm
    _ ≤ _ := (summable_highVelocityEnergy hw hper cutoff).sum_le_tsum Q fun k _ => by
      split <;> simp only [velocityModeEnergy_nonneg, le_rfl]

theorem frequency_sq_mul_velocityModeEnergy_hasSum {w : Space → Space} (hw : ContDiff ℝ ∞ w)
    (hper : PeriodicField w) (a : Space) :
    HasSum (fun k => frequencyMagnitude k ^ 2 * velocityModeEnergy w k) (cellIntegral a (gradientSquared w)) := by
  let A (k : WaveVector) (i : Fin 3) := ‖gradientAmplitude w (k, i)‖ ^ 2
  have h := gradientAmplitude_hasSum_sq hw hper a
  have hh : Summable fun k => ∑ i, A k i := by simpa only [A, tsum_fintype] using h.summable.prod
  have htotal : (∑' k, ∑ i, A k i) = cellIntegral a (gradientSquared w) := by
    rw [← h.tsum_eq, h.summable.tsum_prod]
    simp only [A, tsum_fintype]
  have he (k : WaveVector) : (∑ i, A k i) = frequencyMagnitude k ^ 2 * velocityModeEnergy w k := by
    simp only [A, gradientAmplitude, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (frequencyMagnitude_nonneg _), mul_pow, velocityModeEnergy, Finset.mul_sum]
  rw [← htotal]
  simpa only [he] using hh.hasSum

theorem highVelocityEnergy_le_gradient {w : Space → Space} (hw : ContDiff ℝ ∞ w)
    (hper : PeriodicField w) {cutoff : ℝ} (hcutoff : 0 < cutoff) (a : Space) :
    highVelocityEnergy w cutoff ≤ (cutoff ^ 2)⁻¹ * cellIntegral a (gradientSquared w) := by
  have hs := frequency_sq_mul_velocityModeEnergy_hasSum hw hper a
  let g (k : WaveVector) := (cutoff ^ 2)⁻¹ * (frequencyMagnitude k ^ 2 * velocityModeEnergy w k)
  have hg : Summable g := hs.summable.mul_left _
  calc
    _ ≤ ∑' k, g k := by
      apply (summable_highVelocityEnergy hw.continuous hper cutoff).tsum_le_tsum _ hg
      intro k
      split
      · rename_i hk
        dsimp only [g]
        have hp : cutoff ^ 2 ≤ frequencyMagnitude k ^ 2 := pow_le_pow_left₀ hcutoff.le hk 2
        calc
          _ = (cutoff ^ 2)⁻¹ * (cutoff ^ 2 * velocityModeEnergy w k) := by
            rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hcutoff.ne'), one_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hp (velocityModeEnergy_nonneg w k)) (by positivity)
      · exact mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (velocityModeEnergy_nonneg w k))
    _ = _ := by simp only [g, tsum_mul_left, hs.tsum_eq]

/-- Polynomial suppression at a fixed regular reset is sufficient for this
    cutoff. The bound is uniform over all masks supported above the cutoff. -/
theorem scaled_highVelocityEnergy_reset_le {w : Space → Space} (hw : ContDiff ℝ ∞ w)
    (hper : PeriodicField w) {ρ : ℝ} (hρ : 0 < ρ) (a : Space) :
    ρ ^ 5 * highVelocityEnergy w (ρ ^ 3) ≤ ρ⁻¹ * cellIntegral a (gradientSquared w) := by
  calc
    _ ≤ ρ ^ 5 * (((ρ ^ 3) ^ 2)⁻¹ * cellIntegral a (gradientSquared w)) :=
      mul_le_mul_of_nonneg_left (highVelocityEnergy_le_gradient hw hper (pow_pos hρ _) a) (by positivity)
    _ = _ := by field_simp [hρ.ne']

/-- Rebase the terminal frontier on the lower edge of a relative shell. -/
theorem FourierFrontierInterval.shell_terminal_energy {T ν : ℝ} {u : Velocity} {a : Space}
    (w : FourierFrontierInterval (T := T) (ν := ν) u a) {u₀ : Space → Space} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) {base R cutoff : ℝ} (hR : 0 < R)
    (hband : w.paid.scale ≤ R * base) (hcutoff : cutoff ≤ w.parameter ^ 3) :
    fourierFrontierEnergy ν / R ≤ base * highVelocityEnergy (fun x => u (x, w.paid.right)) cutoff := by
  let f (x : Space) := u (x, w.paid.right)
  have ht : w.paid.right ∈ Ico 0 T :=
    ⟨w.paid.leftNonneg.trans w.paid.leftLtRight.le, w.paid.rightLtTerminal⟩
  have hf := hu.smoothPeriodicSolenoidal_slice ht
  have htail := velocityModeEnergy_sum_le_highVelocityEnergy hf.1.continuous hf.2.1 w.output
    (fun k hk => hcutoff.trans (w.aboveResetCutoff k hk).le)
  apply (div_le_iff₀ hR).mpr
  calc
    _ ≤ w.paid.scale * ∑ k ∈ w.output, velocityModeEnergy f k := w.terminalEnergy
    _ ≤ w.paid.scale * highVelocityEnergy f cutoff := mul_le_mul_of_nonneg_left htail w.paid.scalePositive.le
    _ ≤ (R * base) * highVelocityEnergy f cutoff := mul_le_mul_of_nonneg_right hband (highVelocityEnergy_nonneg _ _)
    _ = _ := by ring

theorem FiniteTerminalTime.exists_chronological_fourierFrontier_intervals
    {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hT : FiniteTerminalTime ν u₀ T) (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀) (hmean : spatialMean u₀ = 0) (a : Space) :
    ∃ w : ℕ → FourierFrontierInterval (T := T) (ν := ν) u a,
      (∀ n, (w n).paid.right < (w (n + 1)).paid.left) ∧
      Tendsto (fun n => (w n).paid.scale) atTop atTop ∧
      Tendsto (fun n => (w n).paid.left) atTop (𝓝 T) := by
  obtain ⟨w, hw, hchrono, hscale, hleft⟩ := exists_chronological_paid_intervals_with hT.1
    (fun p => ∃ I : FourierFrontierInterval (T := T) (ν := ν) u a, I.paid = p) (fun r hr q => by
      obtain ⟨v, hv⟩ := hT.exists_fourierFrontierInterval_after_reset hu hν hu₀ hmean hr a q
      exact ⟨v.paid, ⟨v, rfl⟩, hv⟩)
  choose v hv using hw
  refine ⟨v, fun n => ?_, ?_, ?_⟩
  · simpa only [hv] using hchrono n
  · simpa only [hv] using hscale
  · simpa only [hv] using hleft

/-- Relative shells with diverging occupation have arbitrarily many visits
    after a fixed reset. Each visit has the same normalized terminal frontier
    while the corresponding high-frequency reset energy tends to zero. -/
theorem recurrent_shell_frontier_after_fixed_reset {T ν : ℝ} {u₀ : Space → Space} {u : Velocity}
    {p : Pressure} {a : Space} (hu : SolvesOn (before T) ν u₀ u p)
    (w : ℕ → FourierFrontierInterval (T := T) (ν := ν) u a)
    (hscale : Tendsto (fun n => (w n).paid.scale) atTop atTop)
    (hleft : Tendsto (fun n => (w n).paid.left) atTop (𝓝 T))
    {R : ℝ} (hR : 1 < R) (roots shell : ℕ → ℕ) (hroots : StrictMono roots)
    (hvisit : Tendsto (fun k => shellOccupation (fun n => (w n).paid.scale) R (roots k) (shell k))
      atTop atTop) {t₀ ε : ℝ} (ht₀ : t₀ ∈ Ico 0 T) (hε : 0 < ε) (N : ℕ) :
    let scale (n : ℕ) := (w n).paid.scale
    let Λ (k : ℕ) := R ^ shell k * scale (roots k)
    let cutoff (k : ℕ) := (Λ k ^ (1 / 5 : ℝ)) ^ (3 : ℕ)
    ∀ᶠ k in atTop,
      N ≤ shellOccupation scale R (roots k) (shell k) ∧
      Λ k * highVelocityEnergy (fun x => u (x, t₀)) (cutoff k) < ε ∧
      ∀ j ∈ RelativeShell scale R (roots k) (shell k),
        t₀ < (w j).paid.left ∧ fourierFrontierEnergy ν / R ≤
          Λ k * highVelocityEnergy (fun x => u (x, (w j).paid.right)) (cutoff k) := by
  intro scale Λ cutoff
  let ρ (k : ℕ) := Λ k ^ (1 / 5 : ℝ)
  have hRpos := zero_lt_one.trans hR
  have hΛpos (k : ℕ) : 0 < Λ k := mul_pos (pow_pos hRpos _) (w (roots k)).paid.scalePositive
  have hΛ (k : ℕ) : scale (roots k) ≤ Λ k :=
    le_mul_of_one_le_left (w (roots k)).paid.scalePositive.le (one_le_pow₀ hR.le)
  have hΛlim : Tendsto Λ atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [tendsto_atTop.mp (hscale.comp hroots.tendsto_atTop) b] with k hk
    exact hk.trans (hΛ k)
  have hρpos (k : ℕ) : 0 < ρ k := Real.rpow_pos_of_pos (hΛpos k) _
  have hρpow (k : ℕ) : ρ k ^ 5 = Λ k := by
    dsimp only [ρ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hΛpos k).le]
    norm_num
  have hρlim : Tendsto ρ atTop atTop := (tendsto_rpow_atTop (by norm_num : 0 < (1 / 5 : ℝ))).comp hΛlim
  let f₀ (x : Space) := u (x, t₀)
  have hf₀ := hu.smoothPeriodicSolenoidal_slice ht₀
  have hreset (k : ℕ) : Λ k * highVelocityEnergy f₀ (cutoff k) ≤
      (ρ k)⁻¹ * cellIntegral a (gradientSquared f₀) := by
    rw [← hρpow k]
    exact scaled_highVelocityEnergy_reset_le hf₀.1 hf₀.2.1 (hρpos k) a
  have hsmall : ∀ᶠ k in atTop, (ρ k)⁻¹ * cellIntegral a (gradientSquared f₀) < ε := by
    have h := (tendsto_inv_atTop_zero.comp hρlim).mul_const (cellIntegral a (gradientSquared f₀))
    rw [zero_mul] at h
    exact (tendsto_order.mp h).2 _ hε
  obtain ⟨J, hJ⟩ := eventually_atTop.mp ((tendsto_order.mp hleft).1 t₀ ht₀.2)
  filter_upwards [tendsto_atTop.mp hvisit N, hsmall, tendsto_atTop.mp hroots.tendsto_atTop J] with k hk hs hroot
  refine ⟨hk, (hreset k).trans_lt hs, fun j hj => ⟨hJ j (hroot.trans hj.1), ?_⟩⟩
  have hbase : Λ k ≤ scale j := hj.2.1
  have hbound : scale j ≤ R * Λ k := by
    simpa only [Λ, pow_succ', mul_assoc] using hj.2.2.le
  have hcut : cutoff k ≤ (w j).parameter ^ 3 := by
    change ρ k ^ 3 ≤ _
    apply pow_le_pow_left₀ (hρpos k).le
    apply le_of_pow_le_pow_left₀ (by norm_num : (5 : ℕ) ≠ 0)
      (zero_le_one.trans (w j).parameterGeOne)
    rw [hρpow k, ← (w j).scaleEq]
    exact hbase
  exact (w j).shell_terminal_energy hu hRpos hbound hcut

/-- A uniform fresh payment after every regular reset forces the stated
    finite-prefix bound against the physical Leray budget. A finite
    collection of payments may be enclosed in its physical interval. -/
theorem leray_budget_of_uniform_fresh_payments {T ν floor : ℝ} {u₀ : Space → Space} {u : Velocity}
    {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p) (hT : 0 < T) (hν : 0 ≤ ν)
    (a : Space) (hfloor : 0 < floor)
    (hfresh : ∀ r ∈ Ico 0 T, ∃ t ∈ Ioo r T, floor ≤ (dissipationMeasure T ν a u (Ioc r t)).toReal) :
    ∀ N : ℕ, (N : ℝ) * floor ≤ cellEnergy a u₀ / 2 := by
  let μ := dissipationMeasure T ν a u
  let P (w : PaidStoppingInterval μ T floor) := floor ≤ (μ (Ioc w.left w.right)).toReal
  have hnext (r : ℝ) (hr : r ∈ Ico 0 T) (q : ℝ) :
      ∃ w : PaidStoppingInterval μ T floor, P w ∧ r < w.left ∧ q ≤ w.scale := by
    let r' := (r + T) / 2
    have hrr' : r < r' := by dsimp [r']; linarith [hr.2]
    have hr' : r' ∈ Ico 0 T := ⟨hr.1.trans hrr'.le, by dsimp [r']; linarith [hr.2]⟩
    obtain ⟨t, ht, hp⟩ := hfresh r' hr'
    let scale := max 1 q
    have hs : 1 ≤ scale := le_max_left _ _
    have hi : scale⁻¹ ≤ 1 := by simpa only [inv_one] using inv_anti₀ zero_lt_one hs
    have hpay : floor * scale⁻¹ ≤ (μ (Ioc r' t)).toReal :=
      (mul_le_of_le_one_right hfloor.le hi).trans hp
    exact ⟨⟨r', t, scale, hr'.1, ht.1, ht.2, zero_lt_one.trans_le hs, hpay⟩, hp, hrr', le_max_right _ _⟩
  obtain ⟨w, hP, hchrono, hscale, _⟩ := exists_chronological_paid_intervals_with hT P hnext
  let c := chargedScaleChain_of_chronological_intervals hu hν a (R := 2) (by norm_num) hfloor w hchrono hscale
  intro N
  have hpay : (∑ j ∈ Finset.range N, floor) ≤ ∑ j ∈ Finset.range N, c.payment j :=
    Finset.sum_le_sum fun j _ => hP j
  have h := hpay.trans (c.prefixBudget N)
  change (∑ j ∈ Finset.range N, floor) ≤ ((1 : ℕ) : ℝ) * (cellEnergy a u₀ / 2) at h
  simpa [nsmul_eq_mul] using h

noncomputable def periodicVelocityComponent {w : Space → Space} (hw : Continuous w)
    (hper : PeriodicField w) (i : Fin 3) : C(PacketTorus, ℂ) :=
  ⟨periodicTorusLift (fun x => complexifyVelocity (w x) i),
    continuous_periodicTorusLift
      (fun x j => congrArg (fun u => complexifyVelocity u i) (hper x j))
      ((continuous_apply i).comp (complexifyVelocity.continuous.comp hw))⟩

private theorem periodicModePower_velocityComponent {w : Space → Space} (hw : Continuous w)
    (hper : PeriodicField w) (i : Fin 3) (n : WaveVector) :
    periodicModePower (periodicContinuousSignal (periodicVelocityComponent hw hper i)) n =
      ‖velocityFourierCoeff w n i‖ₑ ^ (2 : ℕ) := by
  rw [periodicModePower_periodicContinuousSignal]
  have h : UnitAddTorus.mFourierCoeff (periodicVelocityComponent hw hper i) n = velocityFourierCoeff w n i :=
    periodicFourierCoeff_component (complexifyVelocity.continuous.comp hw)
      (fun x j => congrArg complexifyVelocity (hper x j)) n i
  rw [h]

/-- Any mask with a high-frequency floor is bounded by the corresponding
    physical energy tail. The bound is independent of the active hull. -/
theorem lintegral_periodicMultiscaleMask_le_highVelocityEnergy {w : Space → Space} (hw : Continuous w)
    (hper : PeriodicField w) (i : Fin 3) (cutoff : ℝ)
    (g : ℤ → C(PacketTorus, ℂ)) (S : ℤ → Finset WaveVector) (p : ℤ → WaveVector → ℝ)
    (hg : ∀ k, (∫⁻ y : PacketTorus, ‖g k y‖ₑ ^ (2 : ℕ) ∂periodicTorusMeasure) = 1)
    (hp : ∀ n, (∑' k : ℤ, periodicBandWeight (S k) (p k) n) ≤ 1)
    {a : ℤ × (PacketTorus × WaveVector) → ℝ≥0∞} (ha : Measurable a) (ha₁ : ∀ z, a z ≤ 1)
    (A : Set ℤ) (hvanish : ∀ k ∉ A, ∀ z, a (k, z) = 0)
    (hband : ∀ k ∈ A, ∀ n, frequencyMagnitude n < cutoff → periodicBandWeight (S k) (p k) n = 0) :
    let f := periodicContinuousSignal (periodicVelocityComponent hw hper i)
    (∫⁻ z, a z * ‖periodicMultiscaleTransform g S p f z‖ₑ ^ (2 : ℕ)
      ∂periodicMultiscaleMeasure) ≤ ENNReal.ofReal (highVelocityEnergy w cutoff) := by
  intro f
  have htail : (∑' n, if cutoff ≤ frequencyMagnitude n then periodicModePower f n else 0) ≤
      ENNReal.ofReal (highVelocityEnergy w cutoff) := by
    unfold highVelocityEnergy
    have hnonneg (n : WaveVector) : 0 ≤ if cutoff ≤ frequencyMagnitude n then velocityModeEnergy w n else 0 := by
      split <;> simp only [velocityModeEnergy_nonneg, le_rfl]
    rw [ENNReal.ofReal_tsum_of_nonneg hnonneg (summable_highVelocityEnergy hw hper cutoff)]
    apply ENNReal.tsum_le_tsum
    intro n
    by_cases hn : cutoff ≤ frequencyMagnitude n
    · rw [if_pos hn, if_pos hn, periodicModePower_velocityComponent, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal
        (Finset.single_le_sum (fun j _ => sq_nonneg (‖velocityFourierCoeff w n j‖)) (Finset.mem_univ i))
    · simp [hn]
  exact (lintegral_periodicMultiscaleMask_le_highEnergy g S p hg hp f ha ha₁ A cutoff hvanish hband).trans htail

/-- On a regular reset slice, the actual periodic multiscale mask has a
    hull-independent normalized bound on each physical velocity component. -/
theorem scaled_periodicMultiscaleMask_reset_le {w : Space → Space} (hw : ContDiff ℝ ∞ w)
    (hper : PeriodicField w) (i : Fin 3) {ρ : ℝ} (hρ : 0 < ρ) (c : Space)
    (g : ℤ → C(PacketTorus, ℂ)) (S : ℤ → Finset WaveVector) (p : ℤ → WaveVector → ℝ)
    (hg : ∀ k, (∫⁻ y : PacketTorus, ‖g k y‖ₑ ^ (2 : ℕ) ∂periodicTorusMeasure) = 1)
    (hp : ∀ n, (∑' k : ℤ, periodicBandWeight (S k) (p k) n) ≤ 1)
    {a : ℤ × (PacketTorus × WaveVector) → ℝ≥0∞} (ha : Measurable a) (ha₁ : ∀ z, a z ≤ 1)
    (A : Set ℤ) (hvanish : ∀ k ∉ A, ∀ z, a (k, z) = 0)
    (hband : ∀ k ∈ A, ∀ n, frequencyMagnitude n < ρ ^ 3 → periodicBandWeight (S k) (p k) n = 0) :
    let f := periodicContinuousSignal (periodicVelocityComponent hw.continuous hper i)
    ENNReal.ofReal (ρ ^ 5) * (∫⁻ z, a z * ‖periodicMultiscaleTransform g S p f z‖ₑ ^ (2 : ℕ)
      ∂periodicMultiscaleMeasure) ≤ ENNReal.ofReal (ρ⁻¹ * cellIntegral c (gradientSquared w)) := by
  intro f
  calc
    _ ≤ ENNReal.ofReal (ρ ^ 5) * ENNReal.ofReal (highVelocityEnergy w (ρ ^ 3)) :=
      mul_le_mul_right (lintegral_periodicMultiscaleMask_le_highVelocityEnergy hw.continuous hper i (ρ ^ 3)
        g S p hg hp ha ha₁ A hvanish hband) _
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (scaled_highVelocityEnergy_reset_le hw hper hρ c)

end NavierStokes
