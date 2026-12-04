import PeriodicRecurrentTerminalRetention

/-!
# Reset and terminal energy of a recurrent mask

The Fourier frontier fixes the terminal detector before the hull is chosen.
The same lower shell cutoff controls the reset energy of every enlargement
of the paired soft union. Both estimates use the padded section that
appears in the periodic mask energy equation.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

local notation "Phase" => PeriodicFramePhase
local notation "PacketPoint" => PacketTorus × WaveVector

set_option maxHeartbeats 650000 in
theorem sum_periodicDyadicAmbientAntiWick_le_highVelocityEnergy_of_floor
    {w : Space → Space} (hw : Continuous w) (hper : PeriodicField w) (M : ℝ)
    (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (K : Finset ℤ) (hK : ∀ k ∈ K, M ≤ periodicDyadicScale k)
    (a : Phase → ℝ) (ha : Measurable a) (ha₀ : ∀ z, 0 ≤ a z) (ha₁ : ∀ z, |a z| ≤ 1)
    (haK : ∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) :
    let f (i : Fin 3) := periodicModeSynthesis E (fun n => velocityFourierCoeff w n i)
    ∑ i : Fin 3, (⟪periodicDyadicAmbientAntiWick a ha ha₁ (f i), f i⟫_ℂ).re ≤ highVelocityEnergy w M := by
  intro f
  let g (k : ℤ) := periodicGaussianWindow (periodicDyadicScale k)
  have hg (k : ℤ) := lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k)
  have hw₁ (n : WaveVector) :
      (∑' k, periodicBandWeight (periodicDyadicBandModes k) (periodicDyadicBand k) n) ≤ 1 := by
    by_cases hn : n = 0
    · simp [hn, periodicBandWeight, periodicDyadicBandModes_zero_notMem]
    · rw [tsum_periodicDyadicBandWeight_eq_one hn]
  have hband (k : ℤ) (hk : k ∈ (↑K : Set ℤ)) (n : WaveVector) (hn : frequencyMagnitude n < M) :
      periodicBandWeight (periodicDyadicBandModes k) (periodicDyadicBand k) n = 0 := by
    have hnot : n ∉ periodicDyadicBandModes k := fun hn' =>
      (not_lt_of_ge ((hK k hk).trans (mem_periodicDyadicBandModes.mp hn').1.le)) hn
    simp only [periodicBandWeight, if_neg hnot]
  let b (i : Fin 3) (n : WaveVector) := if M ≤ frequencyMagnitude n then ‖velocityFourierCoeff w n i‖ ^ 2 else 0
  have hb₀ (i : Fin 3) (n : WaveVector) : 0 ≤ b i n := by
    dsimp only [b]
    split <;> positivity
  have hb (i : Fin 3) : Summable (b i) := (velocityModeEnergy_hasSum hw hper 0).summable.of_nonneg_of_le
    (hb₀ i) (fun n => by
      dsimp only [b]
      split
      · change ‖velocityFourierCoeff w n i‖ ^ 2 ≤ ∑ j : Fin 3, ‖velocityFourierCoeff w n j‖ ^ 2
        exact Finset.single_le_sum (fun j _ => sq_nonneg ‖velocityFourierCoeff w n j‖) (Finset.mem_univ i)
      · exact velocityModeEnergy_nonneg w n)
  have hterm (i : Fin 3) : (⟪periodicDyadicAmbientAntiWick a ha ha₁ (f i), f i⟫_ℂ).re ≤ ∑' n, b i n := by
    let F : PeriodicMeanZeroL2 := ⟨f i, (mem_periodicMeanZero _).mpr
      (by dsimp only [f]; rw [mFourierCoeff_periodicModeSynthesis, if_neg hE₀])⟩
    let v := (⟪periodicDyadicAmbientAntiWick a ha ha₁ (f i), f i⟫_ℂ).re
    have hv : 0 ≤ v := periodicAmbientAntiWick_quadratic_nonneg g periodicDyadicBandModes periodicDyadicBand
      hg (fun _ hn => tsum_periodicDyadicBandWeight_eq_one hn) a ha ha₁ ha₀ F
    have hform : ENNReal.ofReal v =
        ∫⁻ z, ENNReal.ofReal (a z) * ‖periodicMultiscaleTransform g periodicDyadicBandModes periodicDyadicBand (f i) z‖ₑ ^ (2 : ℕ)
          ∂periodicMultiscaleMeasure :=
      periodicAmbientAntiWick_quadratic_lintegral g periodicDyadicBandModes periodicDyadicBand
        hg (fun _ hn => tsum_periodicDyadicBandWeight_eq_one hn) a ha ha₁ ha₀ F
    have hbound := lintegral_periodicMultiscaleMask_le_highEnergy g periodicDyadicBandModes periodicDyadicBand
      hg hw₁ (f i) (ENNReal.measurable_ofReal.comp ha)
      (fun z => ENNReal.ofReal_le_one.mpr ((le_abs_self _).trans (ha₁ z))) (↑K : Set ℤ) M
      (fun k hk z => by
        change ENNReal.ofReal (a (k, z)) = 0
        rw [haK k hk z, ENNReal.ofReal_zero]) hband
    have htail : (∑' n, if M ≤ frequencyMagnitude n then periodicModePower (f i) n else 0) ≤
        ENNReal.ofReal (∑' n, b i n) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (hb₀ i) (hb i)]
      apply ENNReal.tsum_le_tsum
      intro n
      by_cases hn : M ≤ frequencyMagnitude n
      · simp only [hn, if_pos, b, periodicModePower, f, mFourierCoeff_periodicModeSynthesis]
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
        split <;> simp
      · simp [hn, b]
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hform.le.trans (hbound.trans htail))
    simpa only [ENNReal.toReal_ofReal hv, ENNReal.toReal_ofReal (tsum_nonneg (hb₀ i))] using h
  calc
    _ ≤ ∑ i : Fin 3, ∑' n, b i n := Finset.sum_le_sum fun i _ => hterm i
    _ = _ := by
      rw [← Summable.tsum_finsetSum (s := Finset.univ) (f := b) (fun i _ => hb i)]
      unfold highVelocityEnergy
      apply tsum_congr
      intro n
      by_cases hn : M ≤ frequencyMagnitude n <;> simp [b, hn, velocityModeEnergy]

set_option maxHeartbeats 700000 in
/-- A terminal visit supplies one stable hull with small normalized reset
    energy and positive normalized terminal energy. The section can be
    padded after the amplitude is fixed. -/
theorem FourierFrontierInterval.exists_pairedSoftUnion_endpoint_bounds
    {T ν : ℝ} {u : Velocity} {base : Space} (w : FourierFrontierInterval (T := T) (ν := ν) u base)
    {u₀ : Space → Space} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) {r M R scale ε : ℝ} (hr : r ∈ Ico 0 T)
    (hR : 0 < R) (hscale : 0 < scale) (hband : w.paid.scale ≤ R * scale)
    (hfloor : 4 * M ≤ w.parameter ^ 3) (hreset : scale * highVelocityEnergy (fun x => u (x, r)) M ≤ ε) :
    ∃ K : Finset ℤ, (∀ k ∈ K, M ≤ periodicDyadicScale k) ∧
      (∀ n ∈ w.output, ∀ k, n ∈ periodicDyadicBandModes k → k ∈ K) ∧
      ∀ {ι : Type*} (H : ℤ → Finset ι) (ρ : ℤ → ι → PacketPoint → ℝ) (L : ℝ),
      (∀ k ∈ K, ∀ j ∈ H k, Measurable (ρ k j)) → (∀ k ∈ K, (H k).Nonempty) →
      ∃ A : ℝ, ∃ hA : 0 ≤ A, ∀ (K' : Finset ℤ), K ⊆ K' →
      (∀ k ∈ K', M ≤ periodicDyadicScale k) → ∀ (H' : ℤ → Finset ι), (∀ k ∈ K, H k ⊆ H' k) →
      ∀ hρ' : ∀ k ∈ K', ∀ j ∈ H' k, Measurable (ρ k j),
      ∀ (A' : ℝ) (hA' : A ≤ A') (E : Finset WaveVector), w.output ⊆ E → (0 : WaveVector) ∉ E →
      let a := periodicPairedSoftUnionMask K' H' ρ A' L
      let ha := periodicPairedSoftUnionMask_measurable K' H' ρ A' L hρ'
      let ha₁ := periodicPairedSoftUnionMask_abs_le_one K' H' ρ (L := L) (hA.trans hA')
      let Q := periodicDyadicAmbientAntiWick a ha ha₁
      let f (t : ℝ) (i : Fin 3) := periodicModeSynthesis E (fun n => velocityFourierCoeff (fun x => u (x, t)) n i)
      scale * ∑ i : Fin 3, (⟪Q (f r i), f r i⟫_ℂ).re ≤ ε ∧
        fourierFrontierEnergy ν / R / 4 ≤ scale * ∑ i : Fin 3, (⟪Q (f w.paid.right i), f w.paid.right i⟫_ℂ).re := by
  let v (x : Space) := u (x, w.paid.right)
  let S := w.output
  have hterm : w.paid.right ∈ Ico 0 T := ⟨w.paid.leftNonneg.trans w.paid.leftLtRight.le, w.paid.rightLtTerminal⟩
  have hv := hu.smoothPeriodicSolenoidal_slice hterm
  have hv₀ := hu.smoothPeriodicSolenoidal_slice hr
  have hS₀ : (0 : WaveVector) ∉ S := by
    intro h
    have habove := w.aboveResetCutoff 0 h
    simp only [frequencyMagnitude, waveLengthSq_zero, Real.sqrt_zero, mul_zero] at habove
    exact (not_lt_of_ge (pow_nonneg (zero_le_one.trans w.parameterGeOne) _)) habove
  have hcut (n : WaveVector) (hn : n ∈ S) : 4 * M ≤ frequencyMagnitude n :=
    hfloor.trans (w.aboveResetCutoff n hn).le
  have hcharge : fourierFrontierEnergy ν / R ≤ scale * ∑ n ∈ S, velocityModeEnergy v n := by
    apply (div_le_iff₀ hR).mpr
    exact w.terminalEnergy.trans ((mul_le_mul_of_nonneg_right hband
      (Finset.sum_nonneg fun _ _ => velocityModeEnergy_nonneg _ _)).trans_eq (by ring))
  obtain ⟨K, hK, hcover, hretain⟩ := exists_pairedSoftUnion_retains_terminal_fourier_support
    hv.1.continuous hv.2.1 S hS₀ hscale (div_pos (fourierFrontierEnergy_pos hν) hR) hcut hcharge
  refine ⟨K, hK, hcover, ?_⟩
  intro ι H ρ L hρ hH
  obtain ⟨A, hA, hterminal⟩ := hretain H ρ L hρ hH
  refine ⟨A, hA, ?_⟩
  intro K' hKK hK'M H' hHH hρ' A' hAA E hSE hE₀ a ha ha₁ Q f
  refine ⟨?_, hterminal K' hKK H' hHH hρ' A' hAA E hSE hE₀⟩
  have hA' := hA.trans hAA
  have ha₀ (z : Phase) : 0 ≤ a z := (periodicPairedSoftUnionMask_bounds K' H' ρ (L := L) hA' z).1
  have haK (k : ℤ) (hk : k ∉ K') (z : PacketPoint) : a (k, z) = 0 := by
    simp only [a, periodicPairedSoftUnionMask, periodicSoftUnionMask, if_neg hk]
  exact (mul_le_mul_of_nonneg_left
    (sum_periodicDyadicAmbientAntiWick_le_highVelocityEnergy_of_floor hv₀.1.continuous hv₀.2.1 M
      E hE₀ K' hK'M a ha ha₀ ha₁ haK) hscale.le).trans hreset

/-- At one regular reset, a large recurrent shell has a common floor with
    small normalized high-frequency energy. All its visits have terminal
    support separated from the floor by the factor needed for a complete cover. -/
theorem recurrent_shell_separated_floor_after_fixed_reset
    {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure} {base : Space}
    (hu : SolvesOn (before T) ν u₀ u p)
    (w : ℕ → FourierFrontierInterval (T := T) (ν := ν) u base)
    (hscale : Tendsto (fun n => (w n).paid.scale) atTop atTop)
    (hleft : Tendsto (fun n => (w n).paid.left) atTop (𝓝 T))
    {R : ℝ} (hR : 1 < R) (roots shell : ℕ → ℕ) (hroots : StrictMono roots)
    (hvisit : Tendsto (fun k => shellOccupation (fun n => (w n).paid.scale) R (roots k) (shell k))
      atTop atTop) {r ε θ : ℝ} (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 3 / 5) (hr : r ∈ Ico 0 T) (hε : 0 < ε) (N : ℕ) :
    let scale (n : ℕ) := (w n).paid.scale
    let lower (k : ℕ) := R ^ shell k * scale (roots k)
    let floor (k : ℕ) := lower k ^ θ / 4
    ∀ᶠ k in atTop,
      N ≤ shellOccupation scale R (roots k) (shell k) ∧
      0 < lower k ∧ lower k * highVelocityEnergy (fun x => u (x, r)) (floor k) < ε ∧
      ∀ j ∈ RelativeShell scale R (roots k) (shell k),
        r < (w j).paid.left ∧ scale j ≤ R * lower k ∧ 4 * floor k ≤ (w j).parameter ^ 3 := by
  intro scale lower floor
  have hRpos := zero_lt_one.trans hR
  have hpos (k : ℕ) : 0 < lower k := mul_pos (pow_pos hRpos _) (w (roots k)).paid.scalePositive
  have hroot (k : ℕ) : scale (roots k) ≤ lower k :=
    le_mul_of_one_le_left (w (roots k)).paid.scalePositive.le (one_le_pow₀ hR.le)
  have hlower : Tendsto lower atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [tendsto_atTop.mp (hscale.comp hroots.tendsto_atTop) b] with k hk
    exact hk.trans (hroot k)
  let f (x : Space) := u (x, r)
  let D := cellIntegral base (gradientSquared f)
  have hf := hu.smoothPeriodicSolenoidal_slice hr
  have hreset (k : ℕ) : lower k * highVelocityEnergy f (floor k) ≤ (16 * D) * lower k ^ (1 - 2 * θ) := by
    have hcut : 0 < floor k := div_pos (Real.rpow_pos_of_pos (hpos k) θ) (by norm_num)
    have hp : (lower k ^ θ) ^ (2 : ℕ) = lower k ^ (2 * θ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hpos k).le]
      norm_num [mul_comm θ]
    have hpower : (floor k ^ 2)⁻¹ = 16 * lower k ^ (-(2 * θ)) := by
      change ((lower k ^ θ / 4) ^ (2 : ℕ))⁻¹ = _
      rw [div_pow, inv_div, div_eq_mul_inv, hp, ← Real.rpow_neg (hpos k).le]
      norm_num
    calc
      _ ≤ lower k * ((floor k ^ 2)⁻¹ * D) := mul_le_mul_of_nonneg_left
        (highVelocityEnergy_le_gradient hf.1 hf.2.1 hcut base) (hpos k).le
      _ = (16 * D) * ((lower k) ^ (1 : ℝ) * lower k ^ (-(2 * θ))) := by rw [hpower, Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add (hpos k), sub_eq_add_neg]
  have hsmall : ∀ᶠ k in atTop, (16 * D) * lower k ^ (1 - 2 * θ) < ε := by
    have hpow := (tendsto_rpow_neg_atTop (show 0 < 2 * θ - 1 by linarith only [hθ₁])).comp hlower
    have h := hpow.const_mul (16 * D)
    rw [mul_zero] at h
    simpa only [neg_sub] using (tendsto_order.mp h).2 _ hε
  obtain ⟨J, hJ⟩ := eventually_atTop.mp ((tendsto_order.mp hleft).1 r hr.2)
  filter_upwards [tendsto_atTop.mp hvisit N, hsmall, tendsto_atTop.mp hroots.tendsto_atTop J] with k hk hs hJk
  refine ⟨hk, hpos k, (hreset k).trans_lt hs, fun j hj => ⟨hJ j (hJk.trans hj.1), ?_, ?_⟩⟩
  · simpa only [lower, pow_succ', mul_assoc] using hj.2.2.le
  · have hband : lower k ≤ scale j := hj.2.1
    have hone : 1 ≤ lower k := (one_le_pow₀ (w (roots k)).parameterGeOne (n := 5)).trans
      (by rw [← (w (roots k)).scaleEq]; exact hroot k)
    change 4 * (lower k ^ θ / 4) ≤ (w j).parameter ^ 3
    rw [show 4 * (lower k ^ θ / 4) = lower k ^ θ by ring]
    calc
      _ ≤ lower k ^ (3 / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hone hθ₂
      _ ≤ scale j ^ (3 / 5 : ℝ) := Real.rpow_le_rpow (hpos k).le hband (by norm_num)
      _ = _ := by
        change (w j).paid.scale ^ (3 / 5 : ℝ) = _
        rw [(w j).scaleEq, ← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans (w j).parameterGeOne)]
        norm_num

/-- Recurrent blocks with increasing visit counts can be selected at one
    reset with a dyadic normalized reset bound. The last chosen visit supplies
    the terminal time for each finite block. -/
theorem exists_diagonal_recurrent_mask_blocks_after_fixed_reset
    {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure} {base : Space}
    (hu : SolvesOn (before T) ν u₀ u p)
    (w : ℕ → FourierFrontierInterval (T := T) (ν := ν) u base)
    (hchrono : ∀ n, (w n).paid.right < (w (n + 1)).paid.left)
    (hscale : Tendsto (fun n => (w n).paid.scale) atTop atTop)
    (hleft : Tendsto (fun n => (w n).paid.left) atTop (𝓝 T))
    {R : ℝ} (hR : 1 < R) (roots shell : ℕ → ℕ) (hroots : StrictMono roots)
    (hvisit : Tendsto (fun k => shellOccupation (fun n => (w n).paid.scale) R (roots k) (shell k))
      atTop atTop) {r θ : ℝ} (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 3 / 5) (hr : r ∈ Ico 0 T) :
    let scale (n : ℕ) := (w n).paid.scale
    let lower (k : ℕ) := R ^ shell k * scale (roots k)
    let floor (k : ℕ) := lower k ^ θ / 4
    ∃ pick : ℕ → ℕ, StrictMono pick ∧ Tendsto (lower ∘ pick) atTop atTop ∧
      ∀ n, 0 < lower (pick n) ∧
        lower (pick n) * highVelocityEnergy (fun x => u (x, r)) (floor (pick n)) < ((2 : ℝ)⁻¹) ^ n ∧
        ∃ J : Finset ℕ, J.card = n + 1 ∧ ∃ last ∈ J, ∀ j ∈ J,
          j ∈ RelativeShell scale R (roots (pick n)) (shell (pick n)) ∧
          r < (w j).paid.left ∧ (w j).paid.right ≤ (w last).paid.right ∧
          scale j ≤ R * lower (pick n) ∧ 4 * floor (pick n) ≤ (w j).parameter ^ 3 := by
  classical
  intro scale lower floor
  have hselect (n : ℕ) := eventually_atTop.mp
    (recurrent_shell_separated_floor_after_fixed_reset hu w hscale hleft hR roots shell hroots hvisit
      hθ₁ hθ₂ hr (pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) n) (n + 1))
  choose cutoff hcutoff using hselect
  let pick : ℕ → ℕ := Nat.rec (cutoff 0) (fun n k => max (k + 1) (cutoff (n + 1)))
  have hp : StrictMono pick := strictMono_nat_of_lt_succ fun n =>
    (Nat.lt_succ_self (pick n)).trans_le (le_max_left _ _)
  have hcut (n : ℕ) : cutoff n ≤ pick n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right _ _
  have htime : StrictMono (fun n => (w n).paid.right) :=
    strictMono_nat_of_lt_succ fun n => (hchrono n).trans (w (n + 1)).paid.leftLtRight
  have hlower : Tendsto (lower ∘ pick) atTop atTop := by
    apply tendsto_atTop.mpr
    intro B
    filter_upwards [tendsto_atTop.mp (hscale.comp (hroots.comp hp).tendsto_atTop) B] with n hn
    exact hn.trans (le_mul_of_one_le_left (w (roots (pick n))).paid.scalePositive.le (one_le_pow₀ hR.le))
  refine ⟨pick, hp, hlower, fun n => ?_⟩
  obtain ⟨hcount, hpos, hsmall, hvisits⟩ := hcutoff n (pick n) (hcut n)
  let hS := relativeShell_finite hscale R (roots (pick n)) (shell (pick n))
  let S := hS.toFinset
  have hScard : n + 1 ≤ S.card := hcount.trans_eq (Set.ncard_eq_toFinset_card _ hS)
  obtain ⟨J, hJ, hcard⟩ := Finset.exists_subset_card_eq hScard
  have hne : J.Nonempty := Finset.card_pos.mp (by rw [hcard]; exact Nat.succ_pos n)
  let last := J.max' hne
  refine ⟨hpos, hsmall, J, hcard, last, Finset.max'_mem J hne, fun j hj => ?_⟩
  have hjS : j ∈ RelativeShell scale R (roots (pick n)) (shell (pick n)) := hS.mem_toFinset.mp (hJ hj)
  obtain ⟨hleftj, hband, hfloor⟩ := hvisits j hjS
  exact ⟨hjS, hleftj, htime.monotone (Finset.le_max' J j hj), hband, hfloor⟩

end NavierStokes
