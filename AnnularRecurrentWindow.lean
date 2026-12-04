import AnnularRecurrentCore
import OwnershipPacketParents

/-!
# Charged source tests on short recurrent windows

The whole signed work is paired with one transposed source test. Its
normalization uses the output annulus and the parabolic window length.
-/

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NavierStokes

/-- A short charged annular window gives a calibrated test of the full
    two-frequency source. The charge bound only uses the dimensionless
    annular radius, the masked energy cap, and the normalized time length. -/
theorem SolvesOn.annularVisit_short_work_ownership_test {T ν a q scale B d cal : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hscale : 0 < scale)
    (ha : 0 ≤ a) (haq : a < q) (hq : q < T) (hB : 0 < B) (hd : 0 < d) (hcal : 0 < cal)
    (K : Finset ℤ) (E : Finset WaveVector) (hE₀ : 0 ∉ E)
    (hhi : ∀ n ∈ E, frequencyMagnitude n ≤ B * scale)
    (hlen : scale ^ 2 * (q - a) ≤ 4 / ν)
    (hcap : ∀ t ∈ Icc a q, scale * annularVisitEnergy K E (fun x => u (x, t)) ≤ 4 * d)
    (hwork : let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
      d ≤ -scale * (∫ t in a..q, annularVisitConvectionWork K E (c t) (c t) (c t))) :
    let I := Ioc a q
    let F := normalizedFourierSourceAt hu zero_lt_one 0
    let charge := (cal / Real.sqrt ν) * d / (Real.sqrt (4 / ν) * Real.sqrt (360 * B * (4 * d)))
    ∃ H : Lp PhysicalPeriodicSource 2 (volume.restrict I),
      ‖H‖ = cal / Real.sqrt ν ∧ IntegrableOn (fun t => ⟪H t, F t⟫_ℂ) I ∧
        charge ≤ ‖∫ t in I, ⟪H t, F t⟫_ℂ‖ := by
  intro I F charge
  let Z := annularVisitNormalizedTest K E scale a u
  let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
  let l := normalizedTime scale a a
  let b := normalizedTime scale a q
  let V := normalizedConvectionPairing E scale a u Z
  have hmap : MapsTo (physicalTime scale a) (Icc l b) (Icc a q) := fun τ hτ =>
    ⟨(physicalTime_normalizedTime hscale.ne' a a).symm.trans_le (physicalTime_monotone scale a hτ.1),
      (physicalTime_monotone scale a hτ.2).trans_eq (physicalTime_normalizedTime hscale.ne' a q)⟩
  have htime : Continuous (physicalTime scale a) := by unfold physicalTime; fun_prop
  have hc (n : WaveVector) : ContinuousOn (fun t => c t n) (Icc a q) :=
    (hu.continuousOn_velocityFourierCoeff hq n).mono (Icc_subset_Icc_left ha)
  have hZ (n : WaveVector) : ContinuousOn (fun τ => Z τ n) (Icc l b) :=
    ((continuousOn_periodicLerayLocalizedModes E (annularVisitSoftUnionMask K)
      (annularVisitSoftUnionMask_measurable K) (annularVisitSoftUnionMask_abs_le_one K) c hc n).comp
        htime.continuousOn hmap).const_smul _
  have hprofile (τ : ℝ) (hτ : τ ∈ Icc l b) :
      (∀ n ∈ E, waveDot n (Z τ n) = 0) ∧
        scale ^ 3 * (∑ n ∈ E, ‖Z τ n‖ ^ 2) ≤ (Real.sqrt (4 * d)) ^ 2 := by
    let t := physicalTime scale a τ
    let w (x : Space) := u (x, t)
    let v := annularVisitTestModes K E (c t)
    have ht := hmap hτ
    have hreg : t ∈ Ico 0 T := ⟨ha.trans ht.1, ht.2.trans_lt hq⟩
    have hw := hu.smoothPeriodicSolenoidal_slice hreg
    refine ⟨?_, ?_⟩
    · intro n hn
      simp only [Z, annularVisitNormalizedTest, annularVisitTestModes, periodicDyadicLerayLocalizedModes, if_pos hn,
        waveDot_smul, waveDot_lerayMode, mul_zero]
    · have hv := sum_sq_annularVisitTestModes_le_energy K E hE₀ w
        (fun n _ => velocityFourierCoeff_solenoidal hw n)
      have hnorm (n : WaveVector) : ‖Z τ n‖ = scale⁻¹ * ‖v n‖ := by
        change ‖((scale : ℂ)⁻¹) • v n‖ = _
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hscale]
      simp_rw [hnorm, mul_pow, ← Finset.mul_sum]
      rw [Real.sq_sqrt (by positivity), ← mul_assoc, show scale ^ 3 * scale⁻¹ ^ 2 = scale by
        field_simp [hscale.ne']]
      exact (mul_le_mul_of_nonneg_left hv hscale.le).trans (hcap t ht)
  have hreal := (hu.integral_normalizedConvectionPairing_re_annularVisitTest
    (origin := a) (ratio := 1) hscale ha haq.le hq K E).2.2
  have hcharge : d ≤ ‖∫ τ in Ioc l b, V τ‖ := by
    have hneg : d ≤ -(∫ τ in Ioc l b, V τ).re := by
      change d ≤ -(∫ τ in Ioc (normalizedTime scale a a) (normalizedTime scale a q),
        normalizedConvectionPairing E scale a u (annularVisitNormalizedTest K E scale a u) τ).re
      rw [hreal]
      simpa only [neg_mul] using hwork
    exact hneg.trans ((neg_le_abs _).trans (Complex.abs_re_le_norm _))
  have hV (τ : ℝ) : V τ = ∑ i : Fin 3, ⟪periodicModeSynthesis E (fun n => Z τ n i),
      periodicModeSynthesis E (fun n => fullProjectedConvection (c (physicalTime scale a τ))
        (c (physicalTime scale a τ)) n i)⟫_ℂ := by
    unfold V normalizedConvectionPairing fourierOutputPairing
    simp only [inner_periodicModeSynthesis_eq_modePairing]
    rw [Finset.sum_comm]
    simp only [mul_comm, c]
  simp_rw [hV] at hcharge
  obtain ⟨H, hH, hpair, hsource⟩ := hu.exists_ownership_normalized_fullConvectionTest (origin := a)
    hν hmean hscale ha haq hq hB.le hd hcal E hE₀ Z hhi (fun n _ => hZ n) hprofile hcharge
  refine ⟨H, hH, hpair, ?_⟩
  have htimeLen : b - l = scale ^ 2 * (q - a) := by dsimp only [b, l, normalizedTime]; ring
  have hlen' : b - l ≤ 4 / ν := htimeLen.trans_le hlen
  have hpos : 0 < b - l := htimeLen.symm ▸ mul_pos (sq_pos_of_pos hscale) (sub_pos.mpr haq)
  refine le_trans ?_ hsource
  rw [Real.sq_sqrt (by positivity : 0 ≤ 4 * d)]
  exact div_le_div_of_nonneg_left (by positivity)
    (mul_pos (Real.sqrt_pos.mpr hpos) (Real.sqrt_pos.mpr (by positivity)))
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hlen') (Real.sqrt_nonneg _))

/-- Both input labels from every packet in the ownership bundle. -/
noncomputable def recurrentOwnershipInputs (P : Finset OwnershipInteractionPacketIndex) :
    Finset OwnershipInputPacketIndex := by
  classical
  exact (P.image fun z => z.2.1) ∪ (P.image fun z => z.2.2)

/-- A calibrated bundle on a normalized window of bounded length forces an
    earlier input cluster with a fixed lower bound after dividing its
    gradient power by the root scale. -/
theorem SolvesOn.earlier_inputCluster_of_short_ownership_charge {T ν a q d C scale duration : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (ha : 0 ≤ a) (haq : a < q) (hq : q < T) (hd : 0 < d) (hC : 0 < C)
    (hscale : 0 < scale) (hduration : 0 < duration)
    (hlen : scale ^ 2 * (q - a) ≤ duration) (P : Finset OwnershipInteractionPacketIndex)
    (hpacket : let F := normalizedFourierSourceAt hu zero_lt_one 0
      d ^ 2 ≤ ∑ z ∈ P, ‖∫ t in Ioc a q, ⟪((C : ℂ) • ownershipInteractionPacketAtom (r := a) (s := q) z) t,
        F t⟫_ℂ‖ ^ 2) :
    let S := recurrentOwnershipInputs P
    ∃ t ∈ Ioo a q, scale * ((d / C) / (4 * Real.sqrt duration)) ≤ hu.ownershipInputClusterPower S t := by
  classical
  intro S
  obtain ⟨E₀, hE₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hu.continuousOn_physicalPeriodicSource hq).mono (Icc_subset_Icc_left ha))
  let E := max 1 E₀
  have hE : 0 < E := zero_lt_one.trans_le (le_max_left _ _)
  have hcap (t : ℝ) (ht : t ∈ Icc a q) : cellIntegral 0 (gradientSquared (fun x => u (x, t))) ≤ E := by
    have hclock : physicalTime 1 0 t = t := by simp [physicalTime]
    have hreg : physicalTime 1 0 t ∈ Ico 0 T := by
      rw [hclock]
      exact ⟨ha.trans ht.1, ht.2.trans_lt hq⟩
    have hnorm := hE₀ t ht
    rw [normalizedFourierSourceAt, dif_pos hreg, norm_normalizedFourierSource _ _ zero_lt_one 0,
      inv_one, one_mul, hclock] at hnorm
    exact hnorm.trans (le_max_right _ _)
  have hS (z : OwnershipInteractionPacketIndex) (hz : z ∈ P) : z.2.1 ∈ S ∧ z.2.2 ∈ S :=
    ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz), Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)⟩
  obtain ⟨t, ht, hpower⟩ := hu.exists_earlier_ownership_input_cluster_of_calibrated_bundle
    ha haq hq hd hC hE P S hS hcap hpacket
  have hwidth : scale * Real.sqrt (q - a) ≤ Real.sqrt duration := by
    rw [← Real.sqrt_sq hscale.le, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt hlen
  have hqPos : 0 < Real.sqrt (q - a) := Real.sqrt_pos.mpr (sub_pos.mpr haq)
  have hdurPos : 0 < Real.sqrt duration := Real.sqrt_pos.mpr hduration
  have hratio : scale / (4 * Real.sqrt duration) ≤ 1 / (4 * Real.sqrt (q - a)) := by
    apply (div_le_div_iff₀ (mul_pos (by norm_num) hdurPos) (mul_pos (by norm_num) hqPos)).mpr
    linarith only [hwidth]
  refine ⟨t, ⟨ht.1, ht.2.trans_lt (sub_lt_self _ (by positivity))⟩, ?_⟩
  calc
    _ = (d / C) * (scale / (4 * Real.sqrt duration)) := by ring
    _ ≤ (d / C) * (1 / (4 * Real.sqrt (q - a))) :=
      mul_le_mul_of_nonneg_left hratio (div_nonneg hd.le hC.le)
    _ ≤ _ := by rwa [← div_eq_mul_one_div]

set_option maxHeartbeats 1100000 in
/-- After a regular reset with small remaining dissipation, every
    sufficiently late recurrent shell supplies a finite charged
    ownership bundle on one short window before its marked terminal visits.
    Cutting both inputs on the same window preserves half the signed work. -/
theorem SolvesOn.recurrent_annular_short_ownership_charge {T ν R t₀ cal : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {base : Space} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hR : 1 < R) (hcal : 0 < cal)
    (ht₀ : t₀ ∈ Ico 0 T)
    (w : ℕ → AnnularCoreStoppingInterval (T := T) (ν := ν) u base)
    (hchrono : ∀ n, (w n).paid.right < (w (n + 1)).paid.left)
    (hscale : Tendsto (fun n => (w n).paid.scale) atTop atTop)
    (hright : Tendsto (fun n => (w n).paid.right) atTop (𝓝 T))
    (roots shell : ℕ → ℕ) (hroots : StrictMono roots)
    (hvisit : Tendsto (fun k => shellOccupation (fun n => (w n).paid.scale) R (roots k) (shell k)) atTop atTop)
    (N : ℕ) :
    let scale (n : ℕ) := (w n).paid.scale
    let Λ (k : ℕ) := R ^ shell k * scale (roots k)
    let d := (annularFourierFrontier ν) ^ 2 / (8 * R)
    let charge := (cal / Real.sqrt ν) * d /
      (Real.sqrt (4 / ν) * Real.sqrt (360 * (8 * R) * (4 * d)))
    let inputFrontier := ((charge / Real.sqrt 2) / (cal / Real.sqrt ν)) / (4 * Real.sqrt (4 / ν))
    let F := normalizedFourierSourceAt hu zero_lt_one 0
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    ∃ r ∈ Ico t₀ T, ∀ᶠ k in atTop, ∃ J : Finset ℕ,
      (↑J : Set ℕ) = RelativeShell scale R (roots k) (shell k) ∧ N ≤ J.card ∧
      let K := annularVisitBands w J
      let E := K.biUnion periodicDyadicBandModes
      ∃ q ∈ Ioo r T, (∀ j ∈ J, q ≤ (w j).paid.right) ∧
        ∃ a ∈ Ico r q, Λ k ^ 2 * (q - a) ≤ 4 / ν ∧
          (∀ t ∈ Icc a q, Λ k * annularVisitEnergy K E (fun x => u (x, t)) ≤ 4 * d) ∧
          d ≤ -Λ k * (∫ t in a..q, annularVisitConvectionWork K E (c t) (c t) (c t)) ∧
          (d / 2 ≤ -(∫ τ in Ioc (normalizedTime (Λ k) a a) (normalizedTime (Λ k) a q),
            normalizedLowInputPairing E (Λ k) a (16 * R * Real.sqrt (Λ k)) u
              (annularVisitNormalizedTest K E (Λ k) a u) τ).re) ∧
          ∃ H : Lp PhysicalPeriodicSource 2 (ownershipTimeMeasure a q),
            ‖H‖ = cal / Real.sqrt ν ∧ charge ≤ ‖∫ t in Ioc a q, ⟪H t, F t⟫_ℂ‖ ∧
            ∃ P : Finset OwnershipInteractionPacketIndex,
              (charge ^ 2 / 2 ≤ ∑ z ∈ P, ‖∫ t in Ioc a q, ⟪((↑(cal / Real.sqrt ν) : ℂ) •
                ownershipInteractionPacketAtom (r := a) (s := q) z) t, F t⟫_ℂ‖ ^ 2) ∧
              let S := recurrentOwnershipInputs P
              ∃ t ∈ Ioo a q, Λ k * inputFrontier ≤ hu.ownershipInputClusterPower S t ∧
                ∃ p ∈ Ioc r t, hu.ownershipInputClusterPower S p = Λ k * inputFrontier ∧
                  ∀ τ ∈ Ico r p, hu.ownershipInputClusterPower S τ < Λ k * inputFrontier := by
  classical
  intro scale Λ d charge inputFrontier F c
  have hRpos : 0 < R := zero_lt_one.trans hR
  have hd : 0 < d := div_pos (sq_pos_of_pos (annularFourierFrontier_pos hν)) (by positivity)
  have hcharge : 0 < charge := by dsimp only [charge]; positivity
  have hinput : 0 < inputFrontier := by dsimp only [inputFrontier]; positivity
  let B := 8 * R
  let C := 16 * R
  let floor := d * ν * C ^ 2 / (288 * B * Real.sqrt ((2 * B + 3) ^ 3 * (4 * d)))
  have hB : 0 < B := by dsimp only [B]; positivity
  have hsep : 2 * B ≤ C := by dsimp only [B, C]; linarith
  have hfloor : 0 < floor := by dsimp only [floor, C]; positivity
  haveI := dissipationMeasure_finite hu hν.le base
  obtain ⟨r₁, hr₁, htail⟩ := exists_reset_dissipation_lt hu hν.le (ht₀.1.trans_lt ht₀.2) hfloor base
  let r := max t₀ r₁
  have hr : r ∈ Ico 0 T := ⟨ht₀.1.trans (le_max_left _ _), max_lt ht₀.2 hr₁.2⟩
  have hΛ (k : ℕ) : scale (roots k) ≤ Λ k :=
    le_mul_of_one_le_left (w (roots k)).paid.scalePositive.le (one_le_pow₀ hR.le)
  have hΛone : ∀ᶠ k in atTop, 1 ≤ Λ k :=
    (tendsto_atTop.mp (hscale.comp hroots.tendsto_atTop) 1).mono fun k hk => hk.trans (hΛ k)
  let D₀ := cellIntegral 0 (gradientSquared (fun x => u (x, r)))
  have hresetSmall : ∀ᶠ k in atTop, D₀ < Λ k * inputFrontier := by
    filter_upwards [tendsto_atTop.mp (hscale.comp hroots.tendsto_atTop) ((D₀ + 1) / inputFrontier)] with k hk
    have h := (div_le_iff₀ hinput).mp (hk.trans (hΛ k))
    linarith only [h]
  refine ⟨r, ⟨le_max_left _ _, hr.2⟩, ?_⟩
  filter_upwards [hu.recurrent_annular_visit_work_after_fixed_reset hν hR hr w hchrono hscale hright
    roots shell hroots hvisit (N + 1), hΛone, hresetSmall] with k hk hOne hSmall
  obtain ⟨J, hJ, hcard, hfreq, hreset, hvisitTerm⟩ := hk
  let K := annularVisitBands w J
  let E := K.biUnion periodicDyadicBandModes
  have hE (l : ℤ) (hl : l ∈ K) : periodicDyadicBandModes l ⊆ E :=
    fun n hn => Finset.mem_biUnion.mpr ⟨l, hl, hn⟩
  have hE₀ : 0 ∉ E := by
    intro h
    obtain ⟨l, _, hl⟩ := Finset.mem_biUnion.mp h
    exact periodicDyadicBandModes_zero_notMem l hl
  have hJne : J.Nonempty := Finset.card_pos.mp ((Nat.zero_lt_succ N).trans_le hcard)
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image J (fun i => (w i).paid.right) hJne
  have hΛ : 0 < Λ k := mul_pos (pow_pos hRpos _) (w (roots k)).paid.scalePositive
  have hmark := (hvisitTerm j hj).1.trans (w j).paid.leftLtRight
  have hs := (w j).paid.rightLtTerminal
  obtain ⟨q, hq, _, _, a, ha, hlen, hcap, hwork⟩ :=
    hu.annularVisit_short_work_at_first_crossing hν hΛ hd hr.1 hmark.le hs K E hE hE₀
      (fun n hn => (hfreq n hn).1) hreset (hvisitTerm j hj).2.1
  have hqT := hq.2.trans_lt hs
  have ha₀ := hr.1.trans ha.1
  have hsub : Ioc a q ⊆ Ioo r₁ T := fun t ht => ⟨((le_max_right _ _).trans ha.1).trans_lt ht.1, ht.2.trans_lt hqT⟩
  have hsmall : (dissipationMeasure T ν base u (Ioc a q)).toReal < floor :=
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans_lt htail
  have hlow := (hu.annularVisit_capped_work_payment_or_lowInput hν hOne hB hsep hd ha₀ ha.2.le hqT base K E
    hE₀ (fun n hn => (hfreq n hn).2) hcap hwork).resolve_left hsmall.not_ge
  obtain ⟨H, hH, _, hsource⟩ := hu.annularVisit_short_work_ownership_test hν hmean hΛ
    ha₀ ha.2 hqT hB hd hcal K E hE₀
    (fun n hn => (hfreq n hn).2) hlen hcap hwork
  obtain ⟨P, hP⟩ := hu.exists_finite_ownership_interaction_packet_charge
    ha₀ ha.2 hqT H hH (hcharge.trans_le hsource)
  have hPcharge := (div_le_div_of_nonneg_right (pow_le_pow_left₀ hcharge.le hsource 2) (by norm_num)).trans hP
  refine ⟨J, hJ, (Nat.le_succ N).trans hcard, q, ⟨hq.1, hqT⟩, fun i hi => hq.2.trans (hmin i hi),
    a, ha, hlen, hcap, hwork, hlow, H, hH, hsource, P, hPcharge, ?_⟩
  have hpacket : (charge / Real.sqrt 2) ^ 2 ≤
      ∑ z ∈ P, ‖∫ t in Ioc a q, ⟪((↑(cal / Real.sqrt ν) : ℂ) •
        ownershipInteractionPacketAtom (r := a) (s := q) z) t, F t⟫_ℂ‖ ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
    exact hPcharge
  obtain ⟨t, ht, hforce⟩ := hu.earlier_inputCluster_of_short_ownership_charge ha₀ ha.2 hqT (by positivity) (by positivity)
    hΛ (by positivity) hlen P hpacket
  refine ⟨t, ht, hforce, ?_⟩
  let S := recurrentOwnershipInputs P
  have hresetS : hu.ownershipInputClusterPower S r < Λ k * inputFrontier :=
    (hu.ownershipInputClusterPower_le_gradientSquared hr S 0).trans_lt hSmall
  exact exists_first_crossing (ha.1.trans ht.1.le)
    ((hu.continuousOn_ownershipInputClusterPower (ht.2.trans hqT) S).mono (Icc_subset_Icc_left hr.1))
    hresetS hforce

end NavierStokes
