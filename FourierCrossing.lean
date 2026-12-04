import PhysicalFourierBounds

/-!
# Frequency localization at a Fourier mass crossing

The heat estimate gives a minimum duration for the mass to grow from
half its crossing level. On the last short interval before the
crossing, the nonlinear term contributes at most one eighth of the
level. Above the stated frequency cutoff, the heat evolution of the
earlier data is small as well.
-/

open MeasureTheory Set

namespace NavierStokes

theorem SolvesOn.fourierMass_crossing_highModes_le {T ν r s B : ℝ} {u₀ : Space → Space}
    {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (hB : 0 < B)
    (P : Finset WaveVector) (hP : ∀ k ∈ P, 768 * (B / ν) ≤ frequencyMagnitude k) :
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    fourierMass (c r) ≤ B / 2 → B ≤ fourierMass (c s) →
    (∀ t ∈ Icc r s, fourierMass (c t) ≤ B) →
    (∑ k ∈ P, ‖c s k‖) ≤ B / 4 := by
  intro c hstart hend hbound
  let δ := (Real.sqrt ν / (192 * B)) ^ 2
  let R := 768 * (B / ν)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hshort : (24 * B ^ 2 / Real.sqrt ν) * Real.sqrt δ = B / 8 := by
    dsimp only [δ]
    rw [Real.sqrt_sq (by positivity)]
    field_simp [(Real.sqrt_pos.2 hν).ne', hB.ne']
    ring
  have hdelay : δ ≤ s - r := by
    by_contra! h
    have hgrowth := hend.trans (hu.fourierMass_le_initial_add_heat hν hr hrs hs hB.le hbound)
    have hkernel := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h.le)
      (show 0 ≤ 24 * B ^ 2 / Real.sqrt ν by positivity)
    rw [hshort] at hkernel
    linarith only [hgrowth, hkernel, hstart, hB]
  let q := s - δ
  have hqr : r ≤ q := by dsimp [q]; linarith
  have hqs : q ≤ s := sub_le_self _ hδ.le
  have hwindow : s - q = δ := by dsimp [q]; ring
  have hRδ : ν * R ^ 2 * δ = 16 := by
    dsimp only [R, δ]
    rw [div_pow (Real.sqrt ν), Real.sq_sqrt hν.le]
    field_simp [hν.ne', hB.ne']
    ring
  have hdamping (k : WaveVector) (hk : k ∈ P) : heatFactor ν (s - q) k ≤ 1 / 8 := by
    have hsq : R ^ 2 ≤ frequencyMagnitude k ^ 2 := pow_le_pow_left₀ hR.le (hP k hk) 2
    have hrate : viscousRate ν k = ν * frequencyMagnitude k ^ 2 := by
      rw [frequencyMagnitude, mul_pow, Real.sq_sqrt (waveLengthSq_nonneg k)]
      rfl
    have hlower : 16 ≤ viscousRate ν k * δ := by
      rw [hrate, ← hRδ]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hν.le) hδ.le
    rw [heatFactor, hwindow, neg_mul, Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (viscousRate ν k * δ)]
  have hbq : (∑ k ∈ P, ‖c q k‖) ≤ B := by
    have hmass : Summable (fun k => ‖c q k‖) := by
      simpa only [waveWeight, pow_zero, one_mul] using summable_weighted_velocityFourierCoeff
        (hu.smoothPeriodicSolenoidal_slice ⟨hr.trans hqr, hqs.trans_lt hs⟩) 0
    exact (hmass.sum_le_tsum P (fun _ _ => norm_nonneg _)).trans (hbound q ⟨hqr, hqs⟩)
  have htail := hu.sum_fourierModes_le_damped_initial hν (hr.trans hqr) hqs hs hB.le P hdamping
    (fun t ht => hbound t ⟨hqr.trans ht.1, ht.2⟩)
  rw [hwindow, hshort] at htail
  linarith only [htail, hbq]

theorem waveBox_card_eq (N : ℕ) : (waveBox N).card = (2 * N + 1) ^ 3 := by
  rw [waveBox, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
  congr 1
  omega

/-- A finite terminal solution has a first total Fourier mass crossing whose bounded
    output block, after excluding a prescribed finite set, gains at least one eighth
    of the crossing level. -/
theorem FiniteTerminalTime.exists_first_bounded_fourierMass_crossing_of_excluded_mass_le
    {T ν r B : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hT : FiniteTerminalTime ν u₀ T) (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hr : r ∈ Ico 0 T) (hB : 0 < B) (S : Finset WaveVector)
    (hS : ∀ t ∈ Ico 0 T, (∑ k ∈ S, ‖velocityFourierCoeff (fun x => u (x, t)) k‖) ≤ B / 8) :
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    fourierMass (c r) ≤ B / 2 →
    ∃ s ∈ Ioo r T, fourierMass (c s) = B ∧ (∀ t ∈ Ico r s, fourierMass (c t) < B) ∧
      ∃ Q : Finset WaveVector, Disjoint Q S ∧
        (∀ k ∈ Q, frequencyMagnitude k < 768 * (B / ν)) ∧
        (Q.card : ℝ) ≤ ((1536 / (2 * Real.pi)) * (B / ν) + 3) ^ 3 ∧
        B / 8 ≤ (∑ k ∈ Q, ‖c s k‖) - ∑ k ∈ Q, ‖c r k‖ := by
  classical
  intro c hstart
  obtain ⟨s₁, hs₁, P, _, hP⟩ := hT.exists_large_finite_frequency_block hu hν hr ∅ B
  have hmass {t : ℝ} (ht : t ∈ Ico 0 T) : Summable (fun k => ‖c t k‖) := by
    simpa only [waveWeight, pow_zero, one_mul] using
      summable_weighted_velocityFourierCoeff (hu.smoothPeriodicSolenoidal_slice ht) 0
  have h₁ := (hmass ⟨hr.1.trans hs₁.1.le, hs₁.2⟩).sum_le_tsum P (fun _ _ => norm_nonneg _)
  have hstart' : fourierMass (c r) < B := hstart.trans_lt (by linarith)
  obtain ⟨s, hs, hhit, hfirst⟩ := exists_first_crossing hs₁.1.le
    ((hu.continuousOn_fourierMass hs₁.2).mono (Icc_subset_Icc_left hr.1)) hstart' (hP.le.trans h₁)
  have hsT : s < T := hs.2.trans_lt hs₁.2
  have hrs : r ≤ s := hs.1.le
  have hbound (t : ℝ) (ht : t ∈ Icc r s) : fourierMass (c t) ≤ B := by
    rcases ht.2.eq_or_lt with rfl | ht'
    · exact hhit.le
    · exact (hfirst t ⟨ht.1, ht'⟩).le
  let R := 768 * (B / ν)
  have hR : 0 < R := by dsimp [R]; positivity
  let L := R / (2 * Real.pi)
  have hL : 0 < L := div_pos hR (by positivity)
  let N := ⌈L⌉₊
  let W := (waveBox N).filter (fun k => frequencyMagnitude k < R)
  have hW (k : WaveVector) (hk : k ∉ W) : R ≤ frequencyMagnitude k := by
    by_contra! hfreq
    have hsqrt : Real.sqrt (waveLengthSq k) ≤ L := by
      apply (le_div_iff₀ (show 0 < 2 * Real.pi by positivity)).mpr
      simpa only [frequencyMagnitude, mul_comm (2 * Real.pi)] using hfreq.le
    have hbox := mem_waveBox.mpr (fun i =>
      (wave_coordinate_le k i).trans (hsqrt.trans (Nat.le_ceil L)))
    exact hk (Finset.mem_filter.mpr ⟨hbox, hfreq⟩)
  let a (k : WaveVector) := ‖c s k‖
  have hma := hmass ⟨hr.1.trans hrs, hsT⟩
  have htail : (∑' k : {k // k ∉ W}, a k.1) ≤ B / 4 := by
    apply (hma.comp_injective (i := (Subtype.val : {k // k ∉ W} → WaveVector)) Subtype.val_injective).tsum_le_of_sum_le
    intro F
    have h := hu.fourierMass_crossing_highModes_le hν hr.1 hrs hsT hB (F.image Subtype.val)
      (fun k hk => by obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hk; exact hW _ l.2)
      hstart hhit.ge hbound
    change (∑ k ∈ F.image Subtype.val, a k) ≤ B / 4 at h
    rwa [Finset.sum_image (fun _ _ _ _ he => Subtype.val_injective he)] at h
  have hsplit := hma.sum_add_tsum_subtype_compl W
  change (∑ k ∈ W, a k) + (∑' k : {k // k ∉ W}, a k.1) = fourierMass (c s) at hsplit
  have hWmass : 3 * B / 4 ≤ ∑ k ∈ W, a k := by linarith only [hsplit, hhit, htail]
  have hScap : (∑ k ∈ S, a k) ≤ B / 8 := hS s ⟨hr.1.trans hrs, hsT⟩
  let Q := W \ S
  have hQS : Disjoint Q S := Finset.disjoint_sdiff.symm
  have hQW : Q ⊆ W := Finset.sdiff_subset
  have hQt : 5 * B / 8 ≤ ∑ k ∈ Q, a k := by
    have hWS := Finset.sum_sdiff (f := a) (Finset.inter_subset_left : W ∩ S ⊆ W)
    have he : W \ (W ∩ S) = Q := by
      ext k
      simp only [Q, Finset.mem_sdiff, Finset.mem_inter]
      tauto
    rw [he] at hWS
    have hcap := (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.inter_subset_right : W ∩ S ⊆ S) (fun k _ _ => norm_nonneg (c s k))).trans hScap
    linarith only [hWS, hWmass, hcap]
  have hQr := ((hmass hr).sum_le_tsum Q (fun _ _ => norm_nonneg _)).trans hstart
  refine ⟨s, ⟨hs.1, hsT⟩, hhit, hfirst, Q, hQS, fun k hk => (Finset.mem_filter.mp (hQW hk)).2, ?_, ?_⟩
  · have hc : Q.card ≤ (waveBox N).card := Finset.card_le_card (hQW.trans (Finset.filter_subset _ _))
    have hN : (N : ℝ) ≤ L + 1 := (Nat.ceil_lt_add_one hL.le).le
    have hb : 2 * (N : ℝ) + 1 ≤ (1536 / (2 * Real.pi)) * (B / ν) + 3 := calc
      _ ≤ 2 * (L + 1) + 1 := by linarith
      _ = _ := by dsimp [L, R]; ring
    rw [waveBox_card_eq] at hc
    exact (show (Q.card : ℝ) ≤ (2 * (N : ℝ) + 1) ^ 3 by exact_mod_cast hc).trans
      (pow_le_pow_left₀ (by positivity) hb 3)
  · change B / 8 ≤ (∑ k ∈ Q, a k) - ∑ k ∈ Q, ‖c r k‖
    linarith only [hQt, hQr]

theorem FiniteTerminalTime.exists_first_bounded_fourierMass_crossing
    {T ν r B : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hT : FiniteTerminalTime ν u₀ T) (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hr : r ∈ Ico 0 T) (hB : 0 < B) (S : Finset WaveVector)
    (hS : (S.card : ℝ) * (1 + cellEnergy 0 u₀) ≤ B / 8) :
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    fourierMass (c r) ≤ B / 2 →
    ∃ s ∈ Ioo r T, fourierMass (c s) = B ∧ (∀ t ∈ Ico r s, fourierMass (c t) < B) ∧
      ∃ Q : Finset WaveVector, Disjoint Q S ∧
        (∀ k ∈ Q, frequencyMagnitude k < 768 * (B / ν)) ∧
        (Q.card : ℝ) ≤ ((1536 / (2 * Real.pi)) * (B / ν) + 3) ^ 3 ∧
        B / 8 ≤ (∑ k ∈ Q, ‖c s k‖) - ∑ k ∈ Q, ‖c r k‖ := by
  apply hT.exists_first_bounded_fourierMass_crossing_of_excluded_mass_le hu hν hr hB S
  intro t ht
  have huS := hu.smoothPeriodicSolenoidal_slice ht
  have henergy := cellEnergy_le_initial hu hν.le ht 0
  calc
    _ ≤ ∑ _k ∈ S, (1 + cellEnergy 0 u₀) := Finset.sum_le_sum fun k _ =>
      (norm_velocityFourierCoeff_le_energy huS.1.continuous huS.2.1 k).trans (add_le_add le_rfl henergy)
    _ = (S.card : ℝ) * (1 + cellEnergy 0 u₀) := by simp [nsmul_eq_mul, mul_add]
    _ ≤ _ := hS

end NavierStokes
