import PeriodicHighInputTransition
import PeriodicSignedTransition

/-!
# Scale reduction at a signed transition crossing

For a root-scale mask, the full signed test only has root-scale outputs.
If its high inputs give no payment, the low inputs of the same cell are
transposed to the Fourier source and tested in one finite packet registry.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

local notation "Phase" => PeriodicFramePhase
local notation "PacketPoint" => PacketTorus × WaveVector
local notation "PacketTriple" => PacketPoint × PacketPoint × PacketPoint
local notation "CellLabel" => Bool × (WaveVector × WaveVector × WaveVector)

/-- Restricting both input indices is equivalent to restricting the common
    shell list and keeping the original test on the prescribed outputs. -/
theorem lowInputAnalysisBox_eq_analysisSum {S O : Finset ℕ} (hOS : O ⊆ S) (cut : ℕ)
    (hO : ∀ c ∈ O, c ≤ cut) (f : Fin 3 → Fin 3 → PeriodicMeanZeroL2)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) :
    periodicDyadicConvectionAnalysisBox S S O f (fun a b c z => if max a b ≤ cut + 2 then w a b c z else 0) =
      periodicDyadicConvectionAnalysisSum (S.filter (· ≤ cut + 2)) f (fun a b c z => if c ∈ O then w a b c z else 0) := by
  let U := S.filter (· ≤ cut + 2)
  have hUS : U ⊆ S := Finset.filter_subset _ _
  have hOU : O ⊆ U := fun c hc => Finset.mem_filter.mpr ⟨hOS hc, (hO c hc).trans (Nat.le_add_right _ _)⟩
  unfold periodicDyadicConvectionAnalysisSum periodicDyadicConvectionAnalysisBox
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_subset hUS]
  · refine Finset.sum_congr rfl fun a ha => ?_
    have ha' := (Finset.mem_filter.mp ha).2
    rw [← Finset.sum_subset hUS]
    · refine Finset.sum_congr rfl fun b hb => ?_
      have hab := max_le_iff.mpr ⟨ha', (Finset.mem_filter.mp hb).2⟩
      rw [← Finset.sum_subset hOU]
      · exact Finset.sum_congr rfl fun c hc => by simp only [if_pos hab, if_pos hc]
      · intro c _ hc
        simp [periodicDyadicSelectedConvectionForm, hc]
    · intro b hb hbU
      have hb' : ¬ b ≤ cut + 2 := fun h => hbU (Finset.mem_filter.mpr ⟨hb, h⟩)
      exact Finset.sum_eq_zero fun c _ => by simp [periodicDyadicSelectedConvectionForm, hb']
  · intro a ha haU
    have ha' : ¬ a ≤ cut + 2 := fun h => haU (Finset.mem_filter.mpr ⟨ha, h⟩)
    exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => by
      simp [periodicDyadicSelectedConvectionForm, ha']

/-- For a root-scale mask, shell selection on the output leaves the full
    signed mixed test unchanged. -/
theorem mixedAnalysisSum_eq_of_mask_scale (K : Finset ℤ) (S : Finset ℕ) (R : ℝ)
    (hKR : ∀ k ∈ K, 4 * periodicDyadicScale k ≤ R) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (haK : ∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) (c : WaveVector → ComplexVelocity) (second : Bool)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw₁ : ∀ i j l z, ‖w i j l z‖ ≤ 1) :
    let f := periodicSolenoidalSectionSignal E hE₀ c
    let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ c
    periodicDyadicConvectionAnalysisSum S (periodicMixedConvectionSignals f v second) w =
      periodicDyadicConvectionAnalysisBox S S (S.filter (fun k => (2 : ℝ) ^ k ≤ R))
        (periodicMixedConvectionSignals f v second) w := by
  intro f v
  obtain ⟨C, _, hform⟩ := norm_periodicDyadicSelectedConvectionForm_le_output_scale
  let g := periodicMixedConvectionSignals f v second
  have hg : g 2 = v := by cases second <;> rfl
  unfold periodicDyadicConvectionAnalysisSum periodicDyadicConvectionAnalysisBox
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro k hk hkO
  have hR : R < (2 : ℝ) ^ k := lt_of_not_ge fun h => hkO (Finset.mem_filter.mpr ⟨hk, h⟩)
  have hzero : periodicDyadicUnmaskedShellCoefficients (k : ℤ) (v l) = 0 := by
    apply unmaskedShell_eq_zero_of_modes
    intro n hn
    have hfreq := (mem_periodicDyadicBandModes.mp hn).1
    rw [periodicDyadicScale, zpow_natCast] at hfreq
    apply localizedSection_coeff_eq_zero_of_no_input_on_output_shells K E hE₀ a ha ha₁ haK c l n
    intro d hd hnd
    exact False.elim ((hR.trans hfreq).not_ge ((mem_periodicDyadicBandModes.mp hnd).2.le.trans (hKR d hd)))
  let shells : Fin 3 → ℤ := ![↑p, ↑q, ↑k]
  let e : Fin 3 → ComplexVelocity := ![Pi.single i 1, Pi.single j 1, Pi.single l 1]
  let F : Fin 3 → PeriodicPhaseL2 := ![periodicDyadicUnmaskedShellCoefficients (p : ℤ) (g 0 i),
    periodicDyadicUnmaskedShellCoefficients (q : ℤ) (g 1 j), periodicDyadicUnmaskedShellCoefficients (k : ℤ) (g 2 l)]
  change periodicDyadicSelectedConvectionForm shells e F (w p q k) = 0
  have hF : F 2 = 0 := by change periodicDyadicUnmaskedShellCoefficients (k : ℤ) (g 2 l) = 0; rw [hg, hzero]
  have hs (i : Fin 3) : 0 ≤ shells i := by fin_cases i <;> exact Int.natCast_nonneg _
  exact norm_le_zero_iff.mp (by simpa only [hF, norm_zero, mul_zero] using hform shells hs e F (w p q k) (hw₁ p q k))

set_option maxHeartbeats 2300000 in
/-- At the first failed tolerance of the full signed registry for a
    root-scale mask, high inputs pay at a root-independent rate. The low
    inputs either pay through the marked pairs or give a strictly earlier
    unmarked input event from the finite registry fixed before the mask. -/
theorem SolvesOn.exists_scaleReduced_signedTransition_crossing_registry {T ν : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) :
    ∃ C > (0 : ℝ), ∀ {r s scale B A minimumCharge : ℝ},
      0 ≤ r → r < s → s < T → 1 ≤ scale → 0 < B → 0 < A → 0 < minimumCharge →
      ∃ M > (0 : ℝ), ∃ cut : ℕ,
      4 * periodicDyadicScale ((cut + 3 : ℕ) : ℤ) ≤ 64 * max 1 B * (scale * Real.sqrt scale) ∧
      ∃ frontier > (0 : ℝ), ∃ J : Finset OwnershipSpatialSourceIndex,
      let labels := ownershipRegistryInputLabels J
      ∃ records : Finset (Finset OwnershipInputPacketIndex × ℝ), records.card ≤ 2 ^ labels.card ∧
        (∀ x ∈ records, x.1 ⊆ labels ∧ x.2 ∈ Ioc r s ∧ hu.ownershipInputClusterPower x.1 x.2 = frontier ∧
          ∀ t ∈ Ico r x.2, hu.ownershipInputClusterPower x.1 t < frontier) ∧
        ∀ (K : Finset ℤ) (S : Finset ℕ) (N : ℕ), (∀ k ∈ S, k < N) →
        (∀ k ∈ K, 4 * periodicDyadicScale k ≤ B * scale) →
        ∀ (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E),
        (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) → (∀ k ∈ S, periodicDyadicBandModes (k : ℤ) ⊆ E) →
        ∀ (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
        (∀ z, 0 ≤ a z) → (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) → ∀ L : ℝ,
        ∀ (core exterior : Set Phase) (hcore : MeasurableSet core) (hexterior : MeasurableSet exterior),
        let cells := periodicTransitionLabels L N
        let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
        let f (t : ℝ) := periodicSolenoidalSectionSignal E hE₀ (c t)
        let v (t : ℝ) := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ (c t)
        let Q := periodicDyadicAmbientAntiWick a ha ha₁
        let run := periodicTransitionCellRun r L S f v core exterior hcore hexterior
        ∀ (τ : CellLabel → ℝ), (∀ i ∈ cells, minimumCharge ≤ τ i) →
        ∀ (marked : Finset OwnershipInputPacketIndex) {stop : ℝ}, stop ∈ Ioc r s →
        (∀ q ∈ Ioo r stop, (∀ i ∈ cells, ∀ t ∈ Icc r q, scale * |run i t| ≤ τ i) →
          ∀ t ∈ Icc r q, scale * (∑ j : Fin 3, (⟪Q (f t j), (f t j : PeriodicSignalL2)⟫_ℂ).re) ≤ A ^ 2) →
        (∃ i ∈ cells, τ i < scale * |run i stop|) →
        ∃ i ∈ cells, ∃ q ∈ Ioo r stop, scale * |run i q| = τ i ∧
          (∀ j ∈ cells, ∀ t ∈ Ico r q, scale * |run j t| < τ j) ∧
          (ν * (τ i / 2) / (C * (B ^ 2 * Real.sqrt B) * A) ≤ (dissipationMeasure T ν 0 u (Ioc r q)).toReal ∨
            ν * ((τ i / (2 * scale)) / 2) / M ≤ (dissipationMeasure T ν 0 u (Ioc r q)).toReal ∨
            ∃ P ⊆ labels, P.Nonempty ∧
              (∀ j ∈ P, j ∉ marked ∧ (ownershipInputPacketModes j ∩ retainedRegistryInputModes (cut + 3) E).Nonempty) ∧
              (frontier ≤ hu.ownershipInputClusterPower P r ∨ ∃ t ∈ Ioo r q, (P, t) ∈ records)) := by
  classical
  obtain ⟨C, hC, hpay⟩ := hu.exists_transitionCell_payment_or_signed_lowWork hν
  refine ⟨C, hC, ?_⟩
  intro r s scale B A minimumCharge hr hrs hs hscale hB hA hmin
  have hscale₀ : 0 < scale := zero_lt_one.trans_le hscale
  obtain ⟨cut, hcut, hupper, houtput⟩ := exists_transitionInputCutoff_uniform (B := B) hscale
  have hmin' : 0 < minimumCharge / (2 * scale) := div_pos hmin (by positivity)
  obtain ⟨M, hM, frontier, hfrontier, J, records, hcard, hrec, hregistry⟩ :=
    hu.exists_lowMixedRegistry_marked_payment_or_input_crossing hν hr hrs hs hmin' (cut + 3)
  have hfreq : 4 * periodicDyadicScale ((cut + 3 : ℕ) : ℤ) ≤ 64 * max 1 B * (scale * Real.sqrt scale) := by
    rw [periodicDyadicScale, zpow_natCast, pow_add]
    nlinarith only [hupper]
  refine ⟨M, hM, cut, hfreq, frontier, hfrontier, J, records, hcard, hrec, ?_⟩
  intro K S N hN hKB E hE₀ hK hS a ha ha₁ ha₀ haK L core exterior hcore hexterior cells c f v Q run
    τ hτ marked stop hstop hcap hbad
  have hsub : Icc r stop ⊆ Icc 0 s := fun t ht => ⟨hr.trans ht.1, ht.2.trans hstop.2⟩
  have hc (n : WaveVector) : ContinuousOn (fun t => c t n) (Icc r stop) :=
    (hu.continuousOn_velocityFourierCoeff hs n).mono hsub
  have hf := continuousOn_periodicSolenoidalSectionSignal E hE₀ c hc
  have hv := continuousOn_periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ c hc
  let normalized (i : CellLabel) (t : ℝ) := scale * run i t
  have hnorm (i : CellLabel) (t : ℝ) : |normalized i t| = scale * |run i t| := by
    dsimp only [normalized]
    rw [abs_mul, abs_of_pos hscale₀]
  have hcont (j : CellLabel) : ContinuousOn (normalized j) (Icc r stop) :=
    continuousOn_const.mul (continuousOn_periodicTransitionCellRun hstop.1.le S f v hf hv core exterior hcore hexterior j)
  have hreset (j : CellLabel) : normalized j r = 0 := by
    change scale * (∫ t in r..r, _) = 0
    rw [intervalIntegral.integral_same, mul_zero]
  have hτ₀ (j : CellLabel) (hj : j ∈ cells) : 0 < τ j := hmin.trans_le (hτ j hj)
  obtain ⟨i, hi, q, hq, hhit, hfirst⟩ := exists_first_registry_crossing_of_strict_terminal hstop.1.le cells normalized τ
    hτ₀ (fun j _ => hcont j) (fun j _ => hreset j) (by simpa only [hnorm] using hbad)
  simp only [hnorm] at hhit hfirst
  refine ⟨i, hi, q, hq, hhit, hfirst, ?_⟩
  have hwithin (j : CellLabel) (hj : j ∈ cells) (t : ℝ) (ht : t ∈ Icc r q) : scale * |run j t| ≤ τ j := by
    rcases lt_or_eq_of_le ht.2 with hlt | heq
    · exact (hfirst j hj t ⟨ht.1, hlt⟩).le
    · subst t
      by_contra! hex
      obtain ⟨l, hl, w, hw, hhit', _⟩ := exists_first_registry_crossing_of_strict_terminal hq.1.le cells normalized τ
        hτ₀ (fun j _ => (hcont j).mono (Icc_subset_Icc_right hq.2.le)) (fun j _ => hreset j)
        ⟨j, hj, by simpa only [hnorm] using hex⟩
      exact (hfirst l hl w ⟨hw.1.le, hw.2⟩).ne (by simpa only [hnorm] using hhit')
  have hq' : q ∈ Ioc r s := ⟨hq.1, hq.2.le.trans hstop.2⟩
  let O := S.filter (fun k => (2 : ℝ) ^ k ≤ B * scale)
  have hOS : O ⊆ S := Finset.filter_subset _ _
  have hO (k : ℕ) (hk : k ∈ O) : k ≤ cut ∧ (2 : ℝ) ^ k ≤ B * scale :=
    ⟨houtput k (Finset.mem_filter.mp hk).2, (Finset.mem_filter.mp hk).2⟩
  let U := S.filter (· ≤ cut + 2)
  have hUS : U ⊆ S := Finset.filter_subset _ _
  let w (j k l : ℕ) := (periodicTransitionCell L core exterior hcore hexterior i j k l).indicator (fun _ => (1 : ℂ))
  let g (t : ℝ) := periodicMixedConvectionSignals (f t) (v t) i.1
  let full := ∫ t in r..q, (periodicDyadicConvectionAnalysisBox S S O (g t) w).re
  let low := ∫ t in r..q, (periodicDyadicConvectionAnalysisBox S S O (g t)
    (fun j k l z => if max j k ≤ cut + 2 then w j k l z else 0)).re
  have hw (j k l : ℕ) : Measurable (w j k l) := measurable_const.indicator
    (measurableSet_periodicTransitionCell L core exterior hcore hexterior i j k l)
  have hw₁ (j k l : ℕ) (z : PacketTriple) : ‖w j k l z‖ ≤ 1 := by
    dsimp only [w]
    rw [Set.indicator_apply]
    split <;> simp
  have hfull : full = run i q := by
    apply intervalIntegral.integral_congr
    intro t _
    exact congrArg Complex.re (mixedAnalysisSum_eq_of_mask_scale K S (B * scale) hKB E hE₀ a ha ha₁ haK
      (c t) i.1 w hw₁).symm
  let η : ℝ := if 0 ≤ run i q then 1 else -1
  have hη : |η| = 1 := by dsimp only [η]; split <;> norm_num
  have hsign : η * run i q = |run i q| := by
    dsimp only [η]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  have hcharge : τ i ≤ scale * (η * full) := by rw [hfull, hsign, hhit]
  rcases hpay hr hq.1.le (hq'.2.trans_lt hs) hscale₀ hB hA K S O cut hOS hcut hO E hE₀ a ha ha₁ ha₀ haK
    L core exterior hcore hexterior i 0 (hcap q hq hwithin) η hη.le hcharge with hpaid | hlow
  · exact Or.inl hpaid
  · apply Or.inr
    have habs : η * low ≤ |low| := (le_abs_self (η * low)).trans_eq (by rw [abs_mul, hη, one_mul])
    have hb : τ i / (2 * scale) ≤ |low| := (div_le_iff₀ (by positivity)).mpr (by
      have h := hlow.trans (mul_le_mul_of_nonneg_left habs hscale₀.le)
      calc
        τ i ≤ 2 * (scale * |low|) := by linarith only [h]
        _ = _ := by ring)
    let wLow (j k l : ℕ) (z : PacketTriple) := if l ∈ O then w j k l z else 0
    have hlowEq : low = ∫ t in r..q, (periodicDyadicConvectionAnalysisSum U (g t) wLow).re := by
      apply intervalIntegral.integral_congr
      intro t _
      exact congrArg Complex.re (lowInputAnalysisBox_eq_analysisSum hOS cut (fun k hk => (hO k hk).1) (g t) w)
    have hwLow (j k l : ℕ) : Measurable (wLow j k l) := by
      dsimp only [wLow]
      split_ifs
      · exact hw j k l
      · exact measurable_const
    have hwLow₁ (j k l : ℕ) (z : PacketTriple) : ‖wLow j k l z‖ ≤ 1 := by
      dsimp only [wLow]
      split_ifs
      · exact hw₁ j k l z
      · simp
    have hU (k : ℕ) (hk : k ∈ U) : k < cut + 3 := Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2
    exact hregistry K U hU E hE₀ hK (fun k hk => hS k (hUS hk)) a ha ha₁ haK i.1 wLow hwLow hwLow₁
      marked hq' (div_le_div_of_nonneg_right (hτ i hi) (by positivity)) (hlowEq ▸ hb)

end NavierStokes
