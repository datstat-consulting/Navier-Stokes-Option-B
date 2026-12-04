import PeriodicCoreQuadraticResidual
import RecurrentFourierFrontier

/-!
# Dissipation budget for a fixed low input of the periodic residual

A fixed low Fourier section has uniformly bounded gradient energy from the
initial energy. Thus each mixed term with one input in that section charges
the physical dissipation measure. After a regular reset with small remaining
dissipation, a fixed forcing payment must come from outside that input section.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace NavierStokes

/-- Keep the velocity modes outside the fixed low input section. -/
noncomputable def periodicHighInputModes (D : Finset WaveVector) (c : WaveVector → ComplexVelocity) :
    WaveVector → ComplexVelocity := c - modeValue D (fun k => c k)

theorem periodicHighInputModes_apply (D : Finset WaveVector) (c : WaveVector → ComplexVelocity) (k : WaveVector) :
    periodicHighInputModes D c k = if k ∈ D then 0 else c k := by
  classical
  change c k - modeValue D (fun l => c l) k = _
  by_cases hk : k ∈ D
  · rw [if_pos hk, modeValue_of_mem _ hk, sub_self]
  · rw [if_neg hk, modeValue_of_notMem _ hk, sub_zero]

/-- The terms of the projected convection with at least one input in `D`. -/
noncomputable def periodicLowInputConvection (D : Finset WaveVector) (c : WaveVector → ComplexVelocity) :
    WaveVector → ComplexVelocity :=
  fullProjectedConvection c c - fullProjectedConvection (periodicHighInputModes D c) (periodicHighInputModes D c)

private theorem periodicSectionForcingCost_add_le (O : Finset WaveVector) {weight : WaveVector → ℝ}
    (hw : ∀ k ∈ O, 0 ≤ weight k) (f g : WaveVector → ComplexVelocity) :
    periodicSectionForcingCost O weight (f + g) ≤
      2 * (periodicSectionForcingCost O weight f + periodicSectionForcingCost O weight g) := by
  unfold periodicSectionForcingCost
  rw [← Finset.sum_add_distrib, Finset.mul_sum O _ (2 : ℝ)]
  apply Finset.sum_le_sum
  intro k hk
  let w := weight k / Real.sqrt (1 + frequencyMagnitude k ^ 2)
  have hw₀ : 0 ≤ w := div_nonneg (hw k hk) (Real.sqrt_nonneg _)
  change w * (∑ i : Fin 3, ‖(f + g) k i‖ ^ 2) ≤ 2 * (w * (∑ i : Fin 3, ‖f k i‖ ^ 2) + w * ∑ i : Fin 3, ‖g k i‖ ^ 2)
  calc
    _ ≤ w * ∑ i : Fin 3, (2 * ‖f k i‖ ^ 2 + 2 * ‖g k i‖ ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ hw₀
      apply Finset.sum_le_sum
      intro i _
      change ‖f k i + g k i‖ ^ 2 ≤ _
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans (by
        nlinarith only [sq_nonneg (‖f k i‖ - ‖g k i‖)])
    _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; ring

theorem SolvesOn.periodicLowInputForcingCost_le_dissipationDensity {T ν t M : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (ht : t ∈ Ico 0 T) (base : Space)
    (D O : Finset WaveVector) (hD : ∀ k ∈ D, frequencyMagnitude k ≤ M) (hO : 0 ∉ O)
    {weight : WaveVector → ℝ} (hweight : ∀ k ∈ O, 0 ≤ weight k ∧ weight k ≤ 1) :
    let c := velocityFourierCoeff (fun x => u (x, t))
    periodicSectionForcingCost O weight (periodicLowInputConvection D c) ≤
      (69120 * M ^ 2 * cellEnergy base u₀ / ν) * dissipationDensity T ν base u t := by
  classical
  intro c
  let w (x : Space) := u (x, t)
  let l := modeValue D (fun k => c k)
  let h := periodicHighInputModes D c
  let G := cellIntegral base (gradientSquared w)
  let L := M ^ 2 * cellEnergy base u₀
  have hw := hu.smoothPeriodicSolenoidal_slice ht
  have hc0 : c 0 = 0 := (hu.velocityFourierCoeff_zero_eq_initial hν ht).trans hmean
  have hl0 : l 0 = 0 := by by_cases h0 : (0 : WaveVector) ∈ D <;> simp [l, h0, hc0]
  have hh0 : h 0 = 0 := by
    change c 0 - l 0 = 0
    rw [hc0, hl0, sub_zero]
  have hcn : Summable (fun k => ‖c k‖) := by
    simpa only [c, waveWeight, pow_zero, one_mul] using summable_weighted_velocityFourierCoeff hw 0
  have hln : Summable (fun k => ‖l k‖) := summable_modeValue_norm (fun k : {k // k ∈ D} => c k)
  have hhn : Summable (fun k => ‖h k‖) := summable_fourier_norm_sub hcn hln
  obtain ⟨hcg, hG⟩ := modeGradientPower_of_velocity hw.1 hw.2.1 base
  have hlzero (k : WaveVector) (hk : k ∉ D) : modeGradientPower l k = 0 := by
    simp [l, modeGradientPower, modeValue_of_notMem _ hk]
  have hlg : Summable (modeGradientPower l) := summable_of_ne_finset_zero (s := D) hlzero
  have hhg_le (k : WaveVector) : modeGradientPower h k ≤ modeGradientPower c k := by
    have hn : ‖h k‖ ≤ ‖c k‖ := by
      by_cases hk : k ∈ D <;> simp [h, periodicHighInputModes_apply, hk]
    exact pow_le_pow_left₀ (mul_nonneg (frequencyMagnitude_nonneg _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hn (frequencyMagnitude_nonneg _)) 2
  have hhg : Summable (modeGradientPower h) := hcg.of_nonneg_of_le (fun _ => sq_nonneg _) hhg_le
  have hhG : (∑' k, modeGradientPower h k) ≤ G := (hhg.tsum_le_tsum hhg_le hcg).trans hG
  have hlL : (∑' k, modeGradientPower l k) ≤ L := by
    have he := velocityModeEnergy_hasSum hw.1.continuous hw.2.1 base
    rw [tsum_eq_sum hlzero]
    calc
      _ ≤ ∑ k ∈ D, M ^ 2 * velocityModeEnergy w k := by
        apply Finset.sum_le_sum
        intro k hk
        rw [modeGradientPower, mul_pow, show l k = c k from modeValue_of_mem _ hk]
        exact mul_le_mul (pow_le_pow_left₀ (frequencyMagnitude_nonneg _) (hD k hk) 2)
          (norm_velocityFourierCoeff_sq_le_modeEnergy w k) (sq_nonneg _) (sq_nonneg _)
      _ = M ^ 2 * ∑ k ∈ D, velocityModeEnergy w k := (Finset.mul_sum ..).symm
      _ ≤ L := mul_le_mul_of_nonneg_left
        ((he.summable.sum_le_tsum D (fun k _ => velocityModeEnergy_nonneg w k)).trans
          (he.tsum_eq.trans_le (cellEnergy_le_initial hu hν.le ht base))) (sq_nonneg _)
  have hL₀ : 0 ≤ L := mul_nonneg (sq_nonneg _) (cellEnergy_nonneg _ _)
  have hG₀ : 0 ≤ G := integral_nonneg (gradientSquared_nonneg w)
  have hsplit : periodicLowInputConvection D c = fullProjectedConvection l c + fullProjectedConvection h l := by
    have hsub : c - h = l := by dsimp [h, periodicHighInputModes, l]; abel
    funext k
    exact (fullProjectedConvection_diag_sub hcn hhn k).trans (by rw [hsub]; rfl)
  have hlc := (periodicSectionForcingCost_convection_le O hO hweight hln hcn hl0 hc0 hlg hcg).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul hlL hG (tsum_nonneg fun _ => sq_nonneg _) hL₀) (by norm_num))
  have hhl := (periodicSectionForcingCost_convection_le O hO hweight hhn hln hh0 hl0 hhg hlg).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul hhG hlL (tsum_nonneg fun _ => sq_nonneg _) hG₀) (by norm_num))
  rw [hsplit]
  calc
    _ ≤ 2 * (periodicSectionForcingCost O weight (fullProjectedConvection l c) +
        periodicSectionForcingCost O weight (fullProjectedConvection h l)) :=
      periodicSectionForcingCost_add_le O (fun k hk => (hweight k hk).1) _ _
    _ ≤ 69120 * L * G := by linarith only [hlc, hhl]
    _ = _ := by
      rw [dissipationDensity_slice (hu.velocitySmooth.differentiableOn (by simp)) ht]
      dsimp only [L, G]
      field_simp [hν.ne']
      all_goals ring

private theorem continuousOn_periodicSectionForcingCost {I : Set ℝ} (O : Finset WaveVector) (weight : WaveVector → ℝ)
    {F : ℝ → WaveVector → ComplexVelocity} (hF : ∀ k, ContinuousOn (fun t => F t k) I) :
    ContinuousOn (fun t => periodicSectionForcingCost O weight (F t)) I := by
  apply continuousOn_finset_sum
  intro k _
  apply ContinuousOn.const_mul
  exact continuousOn_finset_sum _ fun i _ => (((continuous_apply i).comp_continuousOn (hF k)).norm.pow 2)

private theorem SolvesOn.continuousOn_periodicInputConvection {T ν s : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hs : s < T) (D : Finset WaveVector) (k : WaveVector) :
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    let h (t : ℝ) := periodicHighInputModes D (c t)
    ContinuousOn (fun t => fullProjectedConvection (c t) (c t) k) (Icc 0 s) ∧
      ContinuousOn (fun t => fullProjectedConvection (h t) (h t) k) (Icc 0 s) := by
  classical
  intro c h
  have hdec : UniformFourierDecayOn (Icc 0 s) c :=
    uniformFourierDecayOn_of_smooth_periodic_prefix hu.velocitySmooth hu.velocityPeriodic hs
  have hc (l : WaveVector) : ContinuousOn (fun t => c t l) (Icc 0 s) := hu.continuousOn_velocityFourierCoeff hs l
  have hhdec : UniformFourierDecayOn (Icc 0 s) h := hdec.of_multiplier_bound zero_le_one 0 (by
    intro t _ l
    by_cases hl : l ∈ D <;> simp [h, periodicHighInputModes_apply, hl, waveWeight])
  have hh (l : WaveVector) : ContinuousOn (fun t => h t l) (Icc 0 s) := by
    by_cases hl : l ∈ D
    · simpa [h, periodicHighInputModes_apply, hl] using
        (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ComplexVelocity)) (Icc 0 s))
    · simpa [h, periodicHighInputModes_apply, hl] using hc l
  exact ⟨(smooth_lerayMode k).continuous.comp_continuousOn (continuousOn_fullConvection hdec hdec hc hc k),
    (smooth_lerayMode k).continuous.comp_continuousOn (continuousOn_fullConvection hhdec hhdec hh hh k)⟩

/-- The mixed low-input forcing can be paid from dissipation on the same
    physical interval. Its coefficient depends on the fixed input cutoff. -/
theorem SolvesOn.integral_periodicLowInputForcingCost_le_dissipationMeasure {T ν r s M : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T)
    (base : Space) (D O : Finset WaveVector) (hD : ∀ k ∈ D, frequencyMagnitude k ≤ M) (hO : 0 ∉ O)
    {weight : WaveVector → ℝ} (hweight : ∀ k ∈ O, 0 ≤ weight k ∧ weight k ≤ 1) :
    (∫ t in r..s, periodicSectionForcingCost O weight (periodicLowInputConvection D
      (velocityFourierCoeff (fun x => u (x, t))))) ≤
      (69120 * M ^ 2 * cellEnergy base u₀ / ν) * (dissipationMeasure T ν base u (Ioc r s)).toReal := by
  have hcost := continuousOn_periodicSectionForcingCost O weight
    (F := fun t => periodicLowInputConvection D (velocityFourierCoeff (fun x => u (x, t)))) fun k => by
      simpa only [periodicLowInputConvection, Pi.sub_apply] using
        (hu.continuousOn_periodicInputConvection hs D k).1.sub (hu.continuousOn_periodicInputConvection hs D k).2
  have hInt := (hcost.mono (Icc_subset_Icc_left hr)).intervalIntegrable_of_Icc (μ := volume) hrs
  have hDint := (intervalIntegrable_iff_integrableOn_Icc_of_le (μ := volume) hrs).mpr
    ((dissipationDensity_integrableOn (ν := ν) hu.velocitySmooth hs base).mono_set (Icc_subset_Icc_left hr))
  rw [dissipationMeasure_Ioc hu.velocitySmooth hν.le hr hrs hs base, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hrs hInt (hDint.const_mul _) fun t ht =>
    hu.periodicLowInputForcingCost_le_dissipationDensity hν hmean ⟨hr.trans ht.1, ht.2.trans_lt hs⟩ base D O hD hO hweight

/-- Different output masks on disjoint ownership intervals may all charge
    their fixed low-input term to the same finite physical budget. -/
theorem SolvesOn.periodicLowInputForcingCost_prefix_le {T ν M : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (base : Space)
    (D : Finset WaveVector) (hD : ∀ k ∈ D, frequencyMagnitude k ≤ M)
    (left right : ℕ → ℝ) (hvalid : ∀ j, 0 ≤ left j ∧ left j ≤ right j ∧ right j < T)
    (hchrono : ∀ i j, i < j → right i ≤ left j)
    (O : ℕ → Finset WaveVector) (hO : ∀ j, 0 ∉ O j) (weight : ℕ → WaveVector → ℝ)
    (hweight : ∀ j k, k ∈ O j → 0 ≤ weight j k ∧ weight j k ≤ 1) (N : ℕ) :
    (∑ j ∈ Finset.range N, ∫ t in left j..right j, periodicSectionForcingCost (O j) (weight j)
      (periodicLowInputConvection D (velocityFourierCoeff (fun x => u (x, t))))) ≤
      (69120 * M ^ 2 * cellEnergy base u₀ / ν) * (cellEnergy base u₀ / 2) := by
  let I (j : ℕ) := Ioc (left j) (right j)
  let μ := dissipationMeasure T ν base u
  let K := 69120 * M ^ 2 * cellEnergy base u₀ / ν
  have hK : 0 ≤ K := by dsimp only [K]; exact div_nonneg (mul_nonneg (by positivity) (cellEnergy_nonneg _ _)) hν.le
  have hoverlap (t : ℝ) : {j | j < N ∧ t ∈ I j}.ncard ≤ 1 := by
    have hfin : {j | j < N ∧ t ∈ I j}.Finite := (finite_Iio N).subset fun _ hj => hj.1
    apply (ncard_le_one hfin).mpr
    intro i hi j hj
    have hsep {k l : ℕ} (hkl : k < l) (hk : t ∈ I k) (hl : t ∈ I l) : False :=
      (not_lt_of_ge (hk.2.trans (hchrono k l hkl))) hl.1
    exact le_antisymm (le_of_not_gt (fun h => hsep h hj.2 hi.2)) (le_of_not_gt (fun h => hsep h hi.2 hj.2))
  have hbudget : (∑ j ∈ Finset.range N, (μ (I j)).toReal) ≤ cellEnergy base u₀ / 2 := by
    simpa only [Nat.cast_one, one_mul] using (dissipation_ownership_prefix_le hu hν.le base I
      (fun _ => measurableSet_Ioc) N 1 hoverlap)
  calc
    _ ≤ ∑ j ∈ Finset.range N, K * (μ (I j)).toReal := by
      apply Finset.sum_le_sum
      intro j _
      exact hu.integral_periodicLowInputForcingCost_le_dissipationMeasure hν hmean (hvalid j).1 (hvalid j).2.1
        (hvalid j).2.2 base D (O j) hD (hO j) (hweight j)
    _ = K * ∑ j ∈ Finset.range N, (μ (I j)).toReal := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hbudget hK

/-- After a regular reset, any fixed positive full convection charge leaves
    a uniform charge with both inputs outside the chosen finite section.
    The reset is independent of the output section and its mask. -/
theorem SolvesOn.exists_reset_highInputForcingCost_ge {T ν M charge : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hT : 0 < T) (hmean : velocityFourierCoeff u₀ 0 = 0) (hcharge : 0 < charge)
    (base : Space) (D : Finset WaveVector) (hD : ∀ k ∈ D, frequencyMagnitude k ≤ M) :
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    let h (t : ℝ) := periodicHighInputModes D (c t)
    ∃ reset ∈ Ico 0 T, ∀ r s, reset ≤ r → r ≤ s → s < T →
      ∀ (O : Finset WaveVector), 0 ∉ O → ∀ (weight : WaveVector → ℝ),
      (∀ k ∈ O, 0 ≤ weight k ∧ weight k ≤ 1) →
      charge ≤ (∫ t in r..s, periodicSectionForcingCost O weight (fullProjectedConvection (c t) (c t))) →
      charge / 4 ≤ ∫ t in r..s, periodicSectionForcingCost O weight (fullProjectedConvection (h t) (h t)) := by
  intro c h
  let K := 69120 * M ^ 2 * cellEnergy base u₀ / ν
  let μ := dissipationMeasure T ν base u
  haveI : IsFiniteMeasure μ := dissipationMeasure_finite hu hν.le base
  have hK : 0 ≤ K := by dsimp only [K]; exact div_nonneg (mul_nonneg (by positivity) (cellEnergy_nonneg _ _)) hν.le
  have hK₁ : 0 < K + 1 := by linarith only [hK]
  have hfloor : 0 < charge / (4 * (K + 1)) := by positivity
  obtain ⟨reset, hreset, htail⟩ := exists_reset_dissipation_lt hu hν.le hT hfloor base
  refine ⟨reset, hreset, ?_⟩
  intro r s hrr hrs hs O hO weight hweight hchargeFull
  have hr := hreset.1.trans hrr
  let L (t : ℝ) := periodicLowInputConvection D (c t)
  let H (t : ℝ) := fullProjectedConvection (h t) (h t)
  let F (t : ℝ) := fullProjectedConvection (c t) (c t)
  have hμ : (μ (Ioc r s)).toReal ≤ (μ (Ioo reset T)).toReal := ENNReal.toReal_mono
    (measure_ne_top μ _) (measure_mono fun _ ht => ⟨hrr.trans_lt ht.1, ht.2.trans_lt hs⟩)
  have hlow : (∫ t in r..s, periodicSectionForcingCost O weight (L t)) ≤ K * (μ (Ioc r s)).toReal :=
    hu.integral_periodicLowInputForcingCost_le_dissipationMeasure hν hmean hr hrs hs base D O hD hO hweight
  have hsmall : (∫ t in r..s, periodicSectionForcingCost O weight (L t)) ≤ charge / 4 := by
    calc
      _ ≤ K * (μ (Ioo reset T)).toReal := hlow.trans (mul_le_mul_of_nonneg_left hμ hK)
      _ ≤ (K + 1) * (μ (Ioo reset T)).toReal := mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg
      _ ≤ (K + 1) * (charge / (4 * (K + 1))) := mul_le_mul_of_nonneg_left htail.le hK₁.le
      _ = _ := by field_simp [hK₁.ne']
  have hsplit (t : ℝ) : L t + H t = F t := sub_add_cancel _ _
  have hcF (k : WaveVector) : ContinuousOn (fun t => F t k) (Icc 0 s) := (hu.continuousOn_periodicInputConvection hs D k).1
  have hcH (k : WaveVector) : ContinuousOn (fun t => H t k) (Icc 0 s) := (hu.continuousOn_periodicInputConvection hs D k).2
  have hcL (k : WaveVector) : ContinuousOn (fun t => L t k) (Icc 0 s) := (hcF k).sub (hcH k)
  have hFi := ((continuousOn_periodicSectionForcingCost O weight hcF).mono (Icc_subset_Icc_left hr)).intervalIntegrable_of_Icc
    (μ := volume) hrs
  have hLi := ((continuousOn_periodicSectionForcingCost O weight hcL).mono (Icc_subset_Icc_left hr)).intervalIntegrable_of_Icc
    (μ := volume) hrs
  have hHi := ((continuousOn_periodicSectionForcingCost O weight hcH).mono (Icc_subset_Icc_left hr)).intervalIntegrable_of_Icc
    (μ := volume) hrs
  have htot : (∫ t in r..s, periodicSectionForcingCost O weight (F t)) ≤
      2 * ((∫ t in r..s, periodicSectionForcingCost O weight (L t)) + ∫ t in r..s, periodicSectionForcingCost O weight (H t)) := by
    rw [← intervalIntegral.integral_add hLi hHi, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hrs hFi ((hLi.add hHi).const_mul _) fun t _ => by
      rw [← hsplit t]
      exact periodicSectionForcingCost_add_le O (fun k hk => (hweight k hk).1) (L t) (H t)
  change charge ≤ (∫ t in r..s, periodicSectionForcingCost O weight (F t)) at hchargeFull
  change charge / 4 ≤ (∫ t in r..s, periodicSectionForcingCost O weight (H t))
  linarith only [hchargeFull, hsmall, htot]

end NavierStokes
