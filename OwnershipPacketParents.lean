import OwnershipPacketFrame

/-!
# Earlier input clusters of charged ownership bundles

The charge estimate uses all the selected interaction packets together.
Bessel's inequality on a terminal strip bounds the part of the charge near
the endpoint, so the input cluster is already active at a strictly earlier
regular time.
-/

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

private theorem integral_sq_Ioc_le_of_bound {f : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hint : IntegrableOn (fun t => (f t) ^ 2) (Ioc a b))
    (hbound : ∀ t ∈ Ioc a b, 0 ≤ f t ∧ f t ≤ M) :
    (∫ t in Ioc a b, (f t) ^ 2) ≤ M ^ 2 * (b - a) := by
  have hconst : IntegrableOn (fun _ : ℝ => M ^ 2) (Ioc a b) :=
    (continuous_const.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  refine (setIntegral_mono_on hint hconst measurableSet_Ioc fun t ht =>
    pow_le_pow_left₀ (hbound t ht).1 (hbound t ht).2 2).trans_eq ?_
  rw [setIntegral_const, measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul,
    mul_comm]

private theorem sq_norm_add_le_twice (x y : ℂ) : ‖x + y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans (by nlinarith [sq_nonneg (‖x‖ - ‖y‖)])

set_option maxHeartbeats 900000 in
/-- A positive whole-bundle charge forces a positive input-cluster power
    before a terminal gap controlled by the same charge and gradient cap. -/
theorem SolvesOn.exists_earlier_ownership_input_cluster {T ν r s d E : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hr : 0 ≤ r) (hrs : r < s) (hs : s < T) (hd : 0 < d) (hE : 0 < E)
    (K : Finset OwnershipInteractionPacketIndex) (S : Finset OwnershipInputPacketIndex)
    (hS : ∀ z ∈ K, z.2.1 ∈ S ∧ z.2.2 ∈ S)
    (hcap : ∀ t ∈ Icc r s, cellIntegral 0 (gradientSquared (fun x => u (x, t))) ≤ E) :
    let F := normalizedFourierSourceAt hu zero_lt_one 0
    let Q := fun (J : Set ℝ) (z : OwnershipInteractionPacketIndex) =>
      ∫ t in J, ⟪ownershipInteractionPacketAtom (r := r) (s := s) z t, F t⟫_ℂ
    d ^ 2 ≤ ∑ z ∈ K, ‖Q (Ioc r s) z‖ ^ 2 →
      ∃ t ∈ Ioc r (s - d ^ 2 / (4 * E ^ 2)),
        d / (4 * Real.sqrt (s - r)) ≤ hu.ownershipInputClusterPower S t := by
  classical
  intro F Q hcharge
  let B := hu.ownershipInputClusterPower S
  let I := Ioc r s
  have hB : ContinuousOn B (Icc r s) :=
    (hu.continuousOn_ownershipInputClusterPower hs S).mono (Icc_subset_Icc_left hr)
  have hBi : IntegrableOn (fun t => B t ^ 2) (Icc r s) := (hB.pow 2).integrableOn_compact isCompact_Icc
  have hB₀ (t : ℝ) : 0 ≤ B t := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hBE (t : ℝ) (ht : t ∈ Icc r s) : B t ≤ E :=
    (hu.ownershipInputClusterPower_le_gradientSquared ⟨hr.trans ht.1, ht.2.trans_lt hs⟩ S 0).trans (hcap t ht)
  have hInt {a b : ℝ} (hab : Ioc a b ⊆ I) : IntegrableOn (fun t => B t ^ 2) (Ioc a b) :=
    hBi.mono_set (hab.trans Ioc_subset_Icc_self)
  have hcapInt {a b : ℝ} (hle : a ≤ b) (hab : Ioc a b ⊆ I) :
      (∫ t in Ioc a b, B t ^ 2) ≤ E ^ 2 * (b - a) :=
    integral_sq_Ioc_le_of_bound hle (hInt hab) fun t ht => ⟨hB₀ t, hBE t (Ioc_subset_Icc_self (hab ht))⟩
  have hBessel {J : Set ℝ} (hJ : MeasurableSet J) (hJI : J ⊆ I) :
      ∑ z ∈ K, ‖Q J z‖ ^ 2 ≤ ∫ t in J, B t ^ 2 :=
    hu.sum_ownership_packet_charge_sq_on_le_cluster_power hr hrs hs K S hS J hJ hJI
  have htotal : d ^ 2 ≤ E ^ 2 * (s - r) :=
    (hcharge.trans (hBessel measurableSet_Ioc Subset.rfl)).trans (hcapInt hrs.le Subset.rfl)
  let σ := d ^ 2 / (4 * E ^ 2)
  let b := s - σ
  have hσ : 0 < σ := by dsimp only [σ]; positivity
  have hσmul : E ^ 2 * σ = d ^ 2 / 4 := by
    dsimp only [σ]
    field_simp [hE.ne']
  have hb : r < b := by
    have hEtwo : 0 < E ^ 2 := sq_pos_of_pos hE
    have hmul : E ^ 2 * σ < E ^ 2 * (s - r) := by
      rw [hσmul]
      exact (show d ^ 2 / 4 < d ^ 2 by nlinarith [sq_pos_of_pos hd]).trans_le htotal
    have hlt : σ < s - r := lt_of_mul_lt_mul_left hmul hEtwo.le
    dsimp only [b]
    linarith only [hlt]
  have hbs : b < s := sub_lt_self s hσ
  let J₀ := Ioc r b
  let J₁ := Ioc b s
  have h₀I : J₀ ⊆ I := Ioc_subset_Ioc_right hbs.le
  have h₁I : J₁ ⊆ I := Ioc_subset_Ioc_left hb.le
  have hF := hu.memLp_physicalPeriodicSource hr hs
  let F₂ := hF.toLp F
  have hpair (z : OwnershipInteractionPacketIndex) :
      IntegrableOn (fun t => ⟪ownershipInteractionPacketAtom (r := r) (s := s) z t, F t⟫_ℂ) I := by
    refine (L2.integrable_inner (𝕜 := ℂ) (ownershipInteractionPacketAtom (r := r) (s := s) z) F₂).congr ?_
    filter_upwards [hF.coeFn_toLp] with t ht
    rw [show F₂ t = F t from ht]
  have hsplit (z : OwnershipInteractionPacketIndex) : Q I z = Q J₀ z + Q J₁ z := by
    let g (t : ℝ) := ⟪ownershipInteractionPacketAtom (r := r) (s := s) z t, F t⟫_ℂ
    have hleft : IntervalIntegrable g volume r b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr ((hpair z).mono_set h₀I)
    have hright : IntervalIntegrable g volume b s :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hbs.le).mpr ((hpair z).mono_set h₁I)
    simpa only [Q, I, J₀, J₁, intervalIntegral.integral_of_le hrs.le, intervalIntegral.integral_of_le hb.le,
      intervalIntegral.integral_of_le hbs.le] using (intervalIntegral.integral_add_adjacent_intervals hleft hright).symm
  have hlate : ∑ z ∈ K, ‖Q J₁ z‖ ^ 2 ≤ d ^ 2 / 4 := by
    refine (hBessel measurableSet_Ioc h₁I).trans ((hcapInt hbs.le h₁I).trans_eq ?_)
    rw [show s - b = σ by dsimp only [b]; ring, hσmul]
  have hwhole : d ^ 2 ≤ 2 * ((∫ t in J₀, B t ^ 2) + d ^ 2 / 4) := calc
    _ ≤ ∑ z ∈ K, ‖Q I z‖ ^ 2 := hcharge
    _ ≤ ∑ z ∈ K, 2 * (‖Q J₀ z‖ ^ 2 + ‖Q J₁ z‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro z _
      rw [hsplit z]
      exact sq_norm_add_le_twice _ _
    _ = 2 * ((∑ z ∈ K, ‖Q J₀ z‖ ^ 2) + ∑ z ∈ K, ‖Q J₁ z‖ ^ 2) := by
      conv_rhs => rw [← Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (hBessel measurableSet_Ioc h₀I) hlate) (by norm_num)
  have hearly : d ^ 2 / 4 ≤ ∫ t in J₀, B t ^ 2 := by linarith only [hwhole]
  change ∃ t ∈ J₀, d / (4 * Real.sqrt (s - r)) ≤ B t
  by_contra! hsmall
  let L := d / (4 * Real.sqrt (s - r))
  have hLsq : L ^ 2 * (s - r) = d ^ 2 / 16 := by
    dsimp only [L]
    rw [div_pow, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hrs.le)]
    field_simp [sub_ne_zero.mpr hrs.ne']; ring
  have hmm := integral_sq_Ioc_le_of_bound hb.le (hInt h₀I)
    (fun t ht => ⟨hB₀ t, (hsmall t ht).le⟩)
  have hle := hmm.trans ((mul_le_mul_of_nonneg_left (sub_le_sub_right hbs.le r) (sq_nonneg L)).trans_eq hLsq)
  nlinarith only [hearly, hle, sq_pos_of_pos hd]

/-- If the input cluster starts below its frontier at the regular reset,
    a charged ownership bundle supplies its least earlier crossing. -/
theorem SolvesOn.exists_earlier_ownership_input_first_crossing {T ν r s d E : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hr : 0 ≤ r) (hrs : r < s) (hs : s < T) (hd : 0 < d) (hE : 0 < E)
    (K : Finset OwnershipInteractionPacketIndex) (S : Finset OwnershipInputPacketIndex)
    (hS : ∀ z ∈ K, z.2.1 ∈ S ∧ z.2.2 ∈ S)
    (hcap : ∀ t ∈ Icc r s, cellIntegral 0 (gradientSquared (fun x => u (x, t))) ≤ E) :
    let F := normalizedFourierSourceAt hu zero_lt_one 0
    let B := hu.ownershipInputClusterPower S
    let L := d / (4 * Real.sqrt (s - r))
    B r < L →
    d ^ 2 ≤ ∑ z ∈ K, ‖∫ t in Ioc r s, ⟪ownershipInteractionPacketAtom (r := r) (s := s) z t, F t⟫_ℂ‖ ^ 2 →
    ∃ q ∈ Ioc r (s - d ^ 2 / (4 * E ^ 2)), B q = L ∧ ∀ t ∈ Ico r q, B t < L := by
  intro F B L hreset hcharge
  obtain ⟨t, ht, hhit⟩ := hu.exists_earlier_ownership_input_cluster hr hrs hs hd hE K S hS hcap hcharge
  have hts : t ≤ s := ht.2.trans (sub_le_self _ (by positivity))
  have hB : ContinuousOn B (Icc r t) :=
    (hu.continuousOn_ownershipInputClusterPower hs S).mono (Icc_subset_Icc hr hts)
  obtain ⟨q, hq, hqL, hearly⟩ := exists_first_crossing ht.1.le hB hreset hhit
  exact ⟨q, ⟨hq.1, hq.2.trans ht.2⟩, hqL, hearly⟩

/-- The same earlier-cluster estimate applies to the calibrated bundle
    emitted by an affine first crossing. -/
theorem SolvesOn.exists_earlier_ownership_input_cluster_of_calibrated_bundle {T ν r s d C E : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hr : 0 ≤ r) (hrs : r < s) (hs : s < T) (hd : 0 < d) (hC : 0 < C) (hE : 0 < E)
    (K : Finset OwnershipInteractionPacketIndex) (S : Finset OwnershipInputPacketIndex)
    (hS : ∀ z ∈ K, z.2.1 ∈ S ∧ z.2.2 ∈ S)
    (hcap : ∀ t ∈ Icc r s, cellIntegral 0 (gradientSquared (fun x => u (x, t))) ≤ E) :
    let F := normalizedFourierSourceAt hu zero_lt_one 0
    d ^ 2 ≤ ∑ z ∈ K, ‖∫ t in Ioc r s,
      ⟪((C : ℂ) • ownershipInteractionPacketAtom (r := r) (s := s) z) t, F t⟫_ℂ‖ ^ 2 →
      ∃ t ∈ Ioc r (s - (d / C) ^ 2 / (4 * E ^ 2)),
        (d / C) / (4 * Real.sqrt (s - r)) ≤ hu.ownershipInputClusterPower S t := by
  intro F hcharge
  let A := ownershipInteractionPacketAtom (r := r) (s := s)
  let Q (z : OwnershipInteractionPacketIndex) := ∫ t in Ioc r s, ⟪A z t, F t⟫_ℂ
  have hmul (z : OwnershipInteractionPacketIndex) :
      (∫ t in Ioc r s, ⟪((C : ℂ) • A z) t, F t⟫_ℂ) = (C : ℂ) * Q z := by
    have he : (fun t => ⟪((C : ℂ) • A z) t, F t⟫_ℂ) =ᶠ[ae (ownershipTimeMeasure r s)]
        fun t => (C : ℂ) * ⟪A z t, F t⟫_ℂ := by
      filter_upwards [Lp.coeFn_smul (C : ℂ) (A z)] with t ht
      rw [ht]
      change ⟪(C : ℂ) • A z t, F t⟫_ℂ = _
      rw [inner_smul_left, Complex.conj_ofReal]
    exact (integral_congr_ae he).trans
      (integral_const_mul (μ := ownershipTimeMeasure r s) (C : ℂ) (fun t => ⟪A z t, F t⟫_ℂ))
  change d ^ 2 ≤ ∑ z ∈ K, ‖∫ t in Ioc r s, ⟪((C : ℂ) • A z) t, F t⟫_ℂ‖ ^ 2 at hcharge
  simp only [hmul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hC, mul_pow, ← Finset.mul_sum] at hcharge
  apply hu.exists_earlier_ownership_input_cluster hr hrs hs (div_pos hd hC) hE K S hS hcap
  change (d / C) ^ 2 ≤ ∑ z ∈ K, ‖Q z‖ ^ 2
  rw [div_pow]
  exact (div_le_iff₀ (sq_pos_of_pos hC)).mpr (hcharge.trans_eq (mul_comm _ _))

end NavierStokes
