import OwnershipPacketFrame

/-!
# Residual input power of a charged ownership bundle
-/

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

/-- The physical gradient power is integrable up to each regular time. -/
theorem SolvesOn.integrableOn_slice_gradientSquared {T ν q : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hq : q < T) (a : Space) :
    IntegrableOn (fun t => cellIntegral a (gradientSquared (fun x => u (x, t)))) (Icc 0 q) := by
  refine (dissipationDensity_integrableOn (ν := 1) hu.velocitySmooth hq a).congr_fun
    (fun t ht => ?_) measurableSet_Icc
  simpa only [one_mul] using dissipationDensity_slice (ν := 1) (hu.velocitySmooth.differentiableOn (by simp))
    ⟨ht.1, ht.2.trans_lt hq⟩ a

/-- Integrated cluster power is bounded by the physical gradient budget on
    the same interval, with no dependence on the number of packet labels. -/
theorem SolvesOn.integral_ownershipInputClusterPower_le_gradient {T ν r q : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hr : 0 ≤ r) (hq : q < T) (L : Finset OwnershipInputPacketIndex) (a : Space) :
    (∫ t in Ioc r q, hu.ownershipInputClusterPower L t) ≤
      ∫ t in Ioc r q, cellIntegral a (gradientSquared (fun x => u (x, t))) := by
  have hsub : Ioc r q ⊆ Icc 0 q := fun _ ht => ⟨hr.trans ht.1.le, ht.2⟩
  have hcluster := (hu.continuousOn_ownershipInputClusterPower hq L).integrableOn_compact (μ := volume) isCompact_Icc
  exact setIntegral_mono_on (hcluster.mono_set hsub) ((hu.integrableOn_slice_gradientSquared hq a).mono_set hsub)
    measurableSet_Ioc fun t ht =>
    hu.ownershipInputClusterPower_le_gradientSquared ⟨hr.trans ht.1.le, ht.2.trans_lt hq⟩ L a

/-- The gradient integral is the physical dissipation on the same interval
    after multiplication by viscosity. -/
theorem SolvesOn.viscosity_mul_integral_slice_gradientSquared {T ν r q : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (hr : 0 ≤ r) (hrq : r ≤ q) (hq : q < T) (a : Space) :
    ν * (∫ t in Ioc r q, cellIntegral a (gradientSquared (fun x => u (x, t)))) =
      (dissipationMeasure T ν a u (Ioc r q)).toReal := by
  rw [dissipationMeasure_Ioc hu.velocitySmooth hν hr hrq hq a, intervalIntegral.integral_of_le hrq, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioc fun t ht =>
    (dissipationDensity_slice (hu.velocitySmooth.differentiableOn (by simp)) ⟨hr.trans ht.1.le, ht.2.trans_lt hq⟩ a).symm

set_option maxHeartbeats 950000 in
/-- A charged bundle gives a residual input crossing at a level set by
    the integrated opposite-slot power. The pointwise gradient cap
    controls the time gap before the detection. -/
theorem SolvesOn.exists_earlier_ownership_residual_input_power_with_gap {T ν r q s d cap budget : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hr : 0 ≤ r) (hq : q ∈ Ioc r s) (hs : s < T) (hd : 0 < d) (hcap : 0 < cap) (hbudget : 0 < budget)
    (Q : Finset OwnershipInteractionPacketIndex) (L H : Finset OwnershipInputPacketIndex) (second : Bool)
    (hQL : ∀ z ∈ Q, (if second then z.2.1 else z.2.2) ∈ L)
    (hQH : ∀ z ∈ Q, (if second then z.2.2 else z.2.1) ∈ H)
    (hgrad : ∀ t ∈ Icc r s, cellIntegral 0 (gradientSquared (fun x => u (x, t))) ≤ cap)
    (hopp : (∫ t in Ioc r q, hu.ownershipInputClusterPower L t) ≤ budget)
    (hmass : d ^ 2 ≤ ∑ z ∈ Q, ‖∫ t in Ioc r q, ⟪ownershipInteractionPacketAtom (r := r) (s := q) z t,
      normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2) :
    ∃ t ∈ Ioc r (q - d ^ 2 / (4 * cap ^ 2)), d ^ 2 / (2 * budget) ≤ hu.ownershipInputClusterPower H t := by
  let l := hu.ownershipInputClusterPower L
  let h := hu.ownershipInputClusterPower H
  let W (t : ℝ) := l t * h t
  let σ := d ^ 2 / (4 * cap ^ 2)
  let b := q - σ
  have hqT := hq.2.trans_lt hs
  have hσ : 0 < σ := by dsimp only [σ]; positivity
  have hσcap : cap ^ 2 * σ = d ^ 2 / 4 := by dsimp only [σ]; field_simp
  have hsum : d ^ 2 ≤ ∫ t in Ioc r q, W t := by
    refine hmass.trans ?_
    cases second
    · simpa only [W, l, h, mul_comm] using
        hu.sum_ownership_packet_charge_sq_on_le_input_powers hr hq.1 hqT Q H L
          (fun z hz => ⟨hQH z hz, hQL z hz⟩) (Ioc r q) measurableSet_Ioc Subset.rfl
    · exact hu.sum_ownership_packet_charge_sq_on_le_input_powers hr hq.1 hqT Q L H
        (fun z hz => ⟨hQL z hz, hQH z hz⟩) (Ioc r q) measurableSet_Ioc Subset.rfl
  have hcont (P : Finset OwnershipInputPacketIndex) : ContinuousOn (hu.ownershipInputClusterPower P) (Icc r q) :=
    (hu.continuousOn_ownershipInputClusterPower hqT P).mono (Icc_subset_Icc_left hr)
  have hW : ContinuousOn W (Icc r q) := (hcont L).mul (hcont H)
  have hl₀ (t : ℝ) : 0 ≤ l t := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcapP (P : Finset OwnershipInputPacketIndex) (t : ℝ) (ht : t ∈ Icc r q) :
      hu.ownershipInputClusterPower P t ≤ cap :=
    (hu.ownershipInputClusterPower_le_gradientSquared ⟨hr.trans ht.1, ht.2.trans_lt hqT⟩ P 0).trans
      (hgrad t ⟨ht.1, ht.2.trans hq.2⟩)
  have hpoint (t : ℝ) (ht : t ∈ Icc r q) : W t ≤ cap ^ 2 := by
    rw [pow_two]
    exact mul_le_mul (hcapP L t ht) (hcapP H t ht) (Finset.sum_nonneg fun _ _ => sq_nonneg _) hcap.le
  have hInt {a z : ℝ} (hsub : Ioc a z ⊆ Icc r q) : IntegrableOn W (Ioc a z) :=
    (hW.integrableOn_compact isCompact_Icc).mono_set hsub
  have hconstant {a z c : ℝ} (haz : a ≤ z) :
      (∫ _ : ℝ in Ioc a z, c) = (z - a) * c := by
    rw [setIntegral_const, measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr haz), smul_eq_mul]
  have htotal := hsum.trans ((setIntegral_mono_on (hInt Ioc_subset_Icc_self) (integrable_const (cap ^ 2))
    measurableSet_Ioc fun t ht => hpoint t (Ioc_subset_Icc_self ht)).trans_eq (hconstant hq.1.le))
  have hb : r < b := by
    dsimp only [b]
    by_contra! h
    have hlen : q - r ≤ σ := by linarith
    have hbad := htotal.trans ((mul_le_mul_of_nonneg_right hlen (sq_nonneg cap)).trans_eq
      ((mul_comm _ _).trans hσcap))
    linarith only [hbad, sq_pos_of_pos hd]
  have hbq : b < q := sub_lt_self q hσ
  have hleft : Ioc r b ⊆ Icc r q := fun _ ht => ⟨ht.1.le, ht.2.trans hbq.le⟩
  have hright : Ioc b q ⊆ Icc r q := fun _ ht => ⟨hb.le.trans ht.1.le, ht.2⟩
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr (hInt hleft))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hbq.le).mpr (hInt hright))
  rw [intervalIntegral.integral_of_le hb.le, intervalIntegral.integral_of_le hbq.le,
    intervalIntegral.integral_of_le hq.1.le] at hadd
  have htail : (∫ t in Ioc b q, W t) ≤ d ^ 2 / 4 := by
    refine (setIntegral_mono_on (hInt hright) (integrable_const (cap ^ 2)) measurableSet_Ioc
      (fun t ht => hpoint t (hright ht))).trans_eq ?_
    rw [hconstant hbq.le, show q - b = σ by dsimp only [b]; ring, mul_comm, hσcap]
  let level := d ^ 2 / (2 * budget)
  have hlevel : 0 ≤ level := by dsimp only [level]; positivity
  have hlInt : IntegrableOn l (Ioc r q) :=
    ((hcont L).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hlpre : (∫ t in Ioc r b, l t) ≤ budget :=
    (setIntegral_mono_set hlInt (ae_of_all _ hl₀) (.of_forall (Ioc_subset_Ioc_right hbq.le))).trans hopp
  have hprod : level * budget = d ^ 2 / 2 := by dsimp only [level]; field_simp
  change ∃ t ∈ Ioc r b, level ≤ h t
  by_contra! hsmall
  have hpre : (∫ t in Ioc r b, W t) ≤ d ^ 2 / 2 := by
    calc
      _ ≤ ∫ t in Ioc r b, level * l t :=
        setIntegral_mono_on (hInt hleft) ((hlInt.mono_set (Ioc_subset_Ioc_right hbq.le)).const_mul level)
          measurableSet_Ioc fun t ht =>
            (mul_le_mul_of_nonneg_left (hsmall t ht).le (hl₀ t)).trans_eq (mul_comm (l t) level)
      _ = level * (∫ t in Ioc r b, l t) := integral_const_mul _ _
      _ ≤ level * budget := mul_le_mul_of_nonneg_left hlpre hlevel
      _ = _ := hprod
  rw [← hadd] at hsum
  linarith only [hsum, hpre, htail, sq_pos_of_pos hd]

set_option maxHeartbeats 950000 in
/-- A charged interaction bundle and an integrated bound on the opposite
    input slot force an earlier concentration in the residual input slot. -/
theorem SolvesOn.exists_earlier_ownership_residual_input_power_of_integral {T ν r q d W : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hr : 0 ≤ r) (hrq : r < q) (hq : q < T) (hd : 0 < d) (hW : 0 < W)
    (Q : Finset OwnershipInteractionPacketIndex) (L H : Finset OwnershipInputPacketIndex) (second : Bool)
    (hQL : ∀ z ∈ Q, (if second then z.2.1 else z.2.2) ∈ L)
    (hQH : ∀ z ∈ Q, (if second then z.2.2 else z.2.1) ∈ H)
    (hcap : (∫ t in Ioc r q, hu.ownershipInputClusterPower L t) ≤ W)
    (hmass : d ^ 2 ≤ ∑ z ∈ Q, ‖∫ t in Ioc r q, ⟪ownershipInteractionPacketAtom (r := r) (s := q) z t,
      normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2) :
    ∃ t ∈ Ioo r q, d ^ 2 / (2 * W) ≤ hu.ownershipInputClusterPower H t := by
  let l := hu.ownershipInputClusterPower L
  let h := hu.ownershipInputClusterPower H
  let level := d ^ 2 / (2 * W)
  have hlevel : 0 ≤ level := div_nonneg (sq_nonneg _) (by positivity)
  have hl₀ (t : ℝ) : 0 ≤ l t := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsum : d ^ 2 ≤ ∫ t in Ioc r q, l t * h t := by
    refine hmass.trans ?_
    cases second
    · have hab (z : OwnershipInteractionPacketIndex) (hz : z ∈ Q) : z.2.1 ∈ H ∧ z.2.2 ∈ L := ⟨hQH z hz, hQL z hz⟩
      calc
        _ ≤ ∫ t in Ioc r q, h t * l t :=
          hu.sum_ownership_packet_charge_sq_on_le_input_powers hr hrq hq Q H L hab
            (Ioc r q) measurableSet_Ioc Subset.rfl
        _ = _ := integral_congr_ae (ae_of_all _ fun t => mul_comm (h t) (l t))
    · exact hu.sum_ownership_packet_charge_sq_on_le_input_powers hr hrq hq Q L H
        (fun z hz => ⟨hQL z hz, hQH z hz⟩) (Ioc r q) measurableSet_Ioc Subset.rfl
  change ∃ t ∈ Ioo r q, level ≤ h t
  by_contra! hsmall
  have hcont (P : Finset OwnershipInputPacketIndex) : ContinuousOn (hu.ownershipInputClusterPower P) (Icc r q) :=
    (hu.continuousOn_ownershipInputClusterPower hq P).mono (Icc_subset_Icc_left hr)
  have hint : IntegrableOn (fun t => l t * h t) (Ioo r q) :=
    ((hcont L).mul (hcont H)).integrableOn_compact isCompact_Icc |>.mono_set Ioo_subset_Icc_self
  have hscaled : IntegrableOn (fun t => l t * level) (Ioo r q) :=
    ((hcont L).mul continuousOn_const).integrableOn_compact isCompact_Icc |>.mono_set Ioo_subset_Icc_self
  have hbound : (∫ t in Ioc r q, l t * h t) ≤ level * (∫ t in Ioc r q, l t) := by
    rw [← integral_const_mul]
    simp_rw [mul_comm level]
    rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_mono_on hint hscaled measurableSet_Ioo fun t ht =>
      mul_le_mul_of_nonneg_left (hsmall t ht).le (hl₀ t)
  have hhalf : level * W = d ^ 2 / 2 := by dsimp only [level]; field_simp
  nlinarith only [hsum.trans (hbound.trans (mul_le_mul_of_nonneg_left hcap hlevel)), hhalf, sq_pos_of_pos hd]

/-- A pointwise cap also gives the integrated bound used for an earlier
    residual input crossing. -/
theorem SolvesOn.exists_earlier_ownership_residual_input_power {T ν r q s d W : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hr : 0 ≤ r) (hq : q ∈ Ioc r s) (hs : s < T) (hd : 0 < d) (hW : 0 < W)
    (Q : Finset OwnershipInteractionPacketIndex) (L H : Finset OwnershipInputPacketIndex) (second : Bool)
    (hQL : ∀ z ∈ Q, (if second then z.2.1 else z.2.2) ∈ L)
    (hQH : ∀ z ∈ Q, (if second then z.2.2 else z.2.1) ∈ H)
    (hcap : ∀ t ∈ Ioc r q, hu.ownershipInputClusterPower L t ≤ W)
    (hmass : d ^ 2 ≤ ∑ z ∈ Q, ‖∫ t in Ioc r q, ⟪ownershipInteractionPacketAtom (r := r) (s := q) z t,
      normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2) :
    ∃ t ∈ Ioo r q, d ^ 2 / (2 * W * (s - r)) ≤ hu.ownershipInputClusterPower H t := by
  have hcont := (hu.continuousOn_ownershipInputClusterPower (hq.2.trans_lt hs) L).mono (Icc_subset_Icc_left hr)
  have hInt := hcont.integrableOn_compact (μ := volume) isCompact_Icc |>.mono_set Ioc_subset_Icc_self
  have hbudget : (∫ t in Ioc r q, hu.ownershipInputClusterPower L t) ≤ W * (s - r) := by
    calc
      _ ≤ ∫ _ : ℝ in Ioc r q, W := setIntegral_mono_on hInt (integrable_const _) measurableSet_Ioc hcap
      _ = W * (q - r) := by
        rw [setIntegral_const, measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hq.1.le), smul_eq_mul, mul_comm]
      _ ≤ W * (s - r) := mul_le_mul_of_nonneg_left (sub_le_sub_right hq.2 r) hW.le
  simpa only [mul_assoc] using hu.exists_earlier_ownership_residual_input_power_of_integral hr hq.1
    (hq.2.trans_lt hs) hd (mul_pos hW (sub_pos.mpr (hq.1.trans_le hq.2))) Q L H second hQL hQH hbudget hmass

end NavierStokes
