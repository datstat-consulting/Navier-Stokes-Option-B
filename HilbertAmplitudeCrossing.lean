import HilbertMildFirstCrossing

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 1100000 in
/-- Decay of the actual adjoint pairing gives a uniform last-lower
    window. The decay function may carry a polynomial factor from the
    frame coefficients of the transported packet. -/
theorem exists_uniform_lastLowerCrossing_of_decay
    {lower upper : ℝ} (hLower : 0 < lower) (hGap : lower < upper)
    (envelope : ℝ → ℝ) (hDecay : Tendsto envelope atTop (𝓝 0)) :
    ∃ S > (0 : ℝ), ∀ {a b : ℝ}, a ≤ b → ∀ c : ℝ → ℝ, ContinuousOn c (Icc a b) →
      |c a| < lower → upper ≤ |c b| → (∀ t ∈ Icc a b, |c t| ≤ envelope (b - t)) →
      ∃ q ∈ Ioo a b, |c q| = lower ∧ (∀ t ∈ Ioc q b, lower < |c t|) ∧ b - q < S := by
  obtain ⟨s, hs⟩ := eventually_atTop.mp ((tendsto_order.1 hDecay).2 lower hLower)
  let S := max 1 s
  refine ⟨S, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro a b hab c hc ha hb hBound
  let hit := Icc a b ∩ (fun t => |c t|) ⁻¹' ({lower} : Set ℝ)
  have hcAbs : ContinuousOn (fun t => |c t|) (Icc a b) := hc.abs
  have hb' : lower < |c b| := hGap.trans_le hb
  have hHit : hit.Nonempty := by
    obtain ⟨t, ht, hEq⟩ := isPreconnected_Icc.intermediate_value
      (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hcAbs ⟨ha.le, hb'.le⟩
    exact ⟨t, ht, hEq⟩
  have hCompact : IsCompact hit := isCompact_Icc.of_isClosed_subset
    (hcAbs.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨q, hq, hLast⟩ := hCompact.exists_isMaxOn hHit continuous_id.continuousOn
  have hEq : |c q| = lower := hq.2
  refine ⟨q, ⟨lt_of_le_of_ne hq.1.1 (fun h => ha.ne (h ▸ hEq)),
    lt_of_le_of_ne hq.1.2 (fun h => hb'.ne (h ▸ hEq).symm)⟩, hEq, ?_, ?_⟩
  · intro t ht
    by_contra! hLe
    have hat : a ≤ t := hq.1.1.trans ht.1.le
    obtain ⟨r, hr, hLower'⟩ := isPreconnected_Icc.intermediate_value
      (left_mem_Icc.mpr ht.2) (right_mem_Icc.mpr ht.2) (hcAbs.mono (Icc_subset_Icc_left hat))
      (show lower ∈ Icc (|c t|) (|c b|) from ⟨hLe, hb'.le⟩)
    have hRh : r ∈ hit := ⟨⟨hat.trans hr.1, hr.2⟩, hLower'⟩
    exact (not_lt_of_ge (hLast hRh)) (ht.1.trans_le hr.1)
  · by_contra! hLong
    have hSmall := hs (b - q) ((le_max_right 1 s).trans hLong)
    have hLarge : lower ≤ envelope (b - q) := by
      rw [← hEq]
      exact hBound q hq.1
    exact (not_lt_of_ge hLarge) hSmall

set_option maxHeartbeats 900000 in
/-- A decaying mild pairing gives the exact lower-to-upper charge within
    the uniform window of the last lower crossing. -/
theorem exists_uniform_lastLower_source_or_residual_of_decay
    {lower upper : ℝ} (hLower : 0 < lower) (hGap : lower < upper)
    (envelope : ℝ → ℝ) (hDecay : Tendsto envelope atTop (𝓝 0)) :
    ∃ S > (0 : ℝ), ∀ {a b : ℝ} {N : ℕ}, a ≤ b → 0 < N →
      ∀ c : ℝ → ℝ, ContinuousOn c (Icc a b) → |c a| < lower → upper ≤ |c b| →
      (∀ t ∈ Icc a b, |c t| ≤ envelope (b - t)) →
      ∀ (main : ℝ → ℝ) (residual : Fin N → ℝ → ℝ),
        (∀ q ∈ Ioo a b, c b - c q = main q + ∑ j, residual j q) →
        ∃ q ∈ Ioo a b, |c q| = lower ∧ (∀ t ∈ Ioc q b, lower < |c t|) ∧ b - q < S ∧
          ((upper - lower) / 2 ≤ |main q| ∨ ∃ j, (upper - lower) / (2 * (N : ℝ)) ≤ |residual j q|) := by
  obtain ⟨S, hS, hCross⟩ := exists_uniform_lastLowerCrossing_of_decay hLower hGap envelope hDecay
  refine ⟨S, hS, ?_⟩
  intro a b N hab hN c hc ha hb hBound main residual hBalance
  obtain ⟨q, hq, hLowerEq, hAfter, hWindow⟩ := hCross hab c hc ha hb hBound
  have hAbs : upper - lower ≤ |c b| - |c q| := by
    rw [hLowerEq]
    exact sub_le_sub_right hb lower
  exact ⟨q, hq, hLowerEq, hAfter, hWindow,
    mild_pairing_forcing_or_residual_of_gap hN hAbs (fun j => residual j q) (hBalance q hq)⟩

set_option maxHeartbeats 3000000 in
/-- The last half-frontier crossing also works when metric equivalence
    introduces a fixed amplitude in the adjoint decay. -/
theorem exists_last_annular_adjoint_half_crossing_with_amplitude
    {a b κ frontier cap C : ℝ} (hab : a ≤ b) (hκ : 0 < κ)
    (hfrontier : 0 < frontier) (hcap : 0 < cap) (hC : 0 < C) {y z : ℝ → E}
    (hy : ContinuousOn y (Icc a b)) (hz : ContinuousOn z (Icc a b))
    (hsize : ∀ t ∈ Icc a b, ‖y t‖ ≤ cap)
    (hdecay : ∀ t ∈ Icc a b, ‖z t‖ ≤ C * Real.exp (-κ * (b - t)))
    (hreset : |⟪y a, z a⟫_ℝ| < frontier / 2) (hhit : frontier ≤ |⟪y b, z b⟫_ℝ|) :
    ∃ q ∈ Ioo a b, |⟪y q, z q⟫_ℝ| = frontier / 2 ∧
      (∀ t ∈ Ioc q b, frontier / 2 < |⟪y t, z t⟫_ℝ|) ∧
      b - q ≤ Real.log (2 * (cap * C) / frontier) / κ := by
  let c (t : ℝ) := |⟪y t, z t⟫_ℝ|
  let hit := Icc a b ∩ c ⁻¹' ({frontier / 2} : Set ℝ)
  have hc : ContinuousOn c (Icc a b) := (hy.inner hz).abs
  have hb : frontier / 2 < c b := (half_lt_self hfrontier).trans_le hhit
  have hhit₀ : hit.Nonempty := by
    obtain ⟨t, ht, ht'⟩ := isPreconnected_Icc.intermediate_value
      (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hc ⟨hreset.le, hb.le⟩
    exact ⟨t, ht, ht'⟩
  have hcompact : IsCompact hit := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨q, hq, hmax⟩ := hcompact.exists_isMaxOn hhit₀ continuous_id.continuousOn
  have hhalf : c q = frontier / 2 := hq.2
  refine ⟨q, ⟨lt_of_le_of_ne hq.1.1 (fun h => hreset.ne (h ▸ hhalf)),
    lt_of_le_of_ne hq.1.2 (fun h => hb.ne (h ▸ hhalf).symm)⟩, hhalf, ?_, ?_⟩
  · intro t ht
    by_contra! ht'
    have ht₀ : a ≤ t := hq.1.1.trans ht.1.le
    obtain ⟨s, hs, hshalf⟩ := isPreconnected_Icc.intermediate_value
      (left_mem_Icc.mpr ht.2) (right_mem_Icc.mpr ht.2) (hc.mono (Icc_subset_Icc_left ht₀))
      (show frontier / 2 ∈ Icc (c t) (c b) from ⟨ht', hb.le⟩)
    have hs' : s ∈ hit := ⟨⟨ht₀.trans hs.1, hs.2⟩, hshalf⟩
    exact (not_lt_of_ge (hmax hs')) (ht.1.trans_le hs.1)
  · have hupper : frontier / 2 ≤ (cap * C) * Real.exp (-κ * (b - q)) := by
      rw [← hhalf]
      have h := (abs_real_inner_le_norm (y q) (z q)).trans
        (mul_le_mul (hsize q hq.1) (hdecay q hq.1) (norm_nonneg _) hcap.le)
      simpa only [mul_assoc] using h
    have hcapC : 0 < cap * C := mul_pos hcap hC
    have hratio : frontier / 2 / (cap * C) ≤ Real.exp (-κ * (b - q)) :=
      (div_le_iff₀ hcapC).mpr (hupper.trans_eq (mul_comm _ _))
    have hlog := Real.log_le_log (div_pos (half_pos hfrontier) hcapC) hratio
    rw [Real.log_exp] at hlog
    have hinv : 2 * (cap * C) / frontier = (frontier / 2 / (cap * C))⁻¹ := by
      field_simp [hfrontier.ne', hcap.ne', hC.ne']
    apply (le_div_iff₀ hκ).mpr
    rw [hinv, Real.log_inv]
    linarith only [hlog]

set_option maxHeartbeats 3000000 in
/-- A mild pairing and the amplitude-adjusted crossing charge either the
    main source or one of the finitely many retained residuals. -/
theorem mild_first_crossing_of_amplitude_decay
    {a b κ frontier cap C : ℝ} {N : ℕ} (hab : a ≤ b) (hκ : 0 < κ)
    (hfrontier : 0 < frontier) (hcap : 0 < cap) (hC : 0 < C) (hN : 0 < N)
    (y z : ℝ → E) (hy : ContinuousOn y (Icc a b)) (hz : ContinuousOn z (Icc a b))
    (hsize : ∀ t ∈ Icc a b, ‖y t‖ ≤ cap)
    (hdecay : ∀ t ∈ Icc a b, ‖z t‖ ≤ C * Real.exp (-κ * (b - t)))
    (hhit : frontier ≤ |⟪y b, z b⟫_ℝ|)
    (mainWork : ℝ → ℝ) (residualWork : Fin N → ℝ → ℝ)
    (hbalance : ∀ q ∈ Ioo a b, ⟪y b, z b⟫_ℝ - ⟪y q, z q⟫_ℝ =
      mainWork q + ∑ j, residualWork j q) :
    frontier / 2 ≤ |⟪y a, z a⟫_ℝ| ∨
      ∃ q ∈ Ioo a b, |⟪y q, z q⟫_ℝ| = frontier / 2 ∧
        (∀ t ∈ Ioc q b, frontier / 2 < |⟪y t, z t⟫_ℝ|) ∧
        b - q ≤ Real.log (2 * (cap * C) / frontier) / κ ∧
        (frontier / 4 ≤ |mainWork q| ∨
          ∃ j, frontier / (4 * (N : ℝ)) ≤ |residualWork j q|) := by
  by_cases hr : frontier / 2 ≤ |⟪y a, z a⟫_ℝ|
  · exact Or.inl hr
  obtain ⟨q, hq, hhalf, hafter, hwindow⟩ :=
    exists_last_annular_adjoint_half_crossing_with_amplitude hab hκ hfrontier hcap hC
      hy hz hsize hdecay (lt_of_not_ge hr) hhit
  exact Or.inr ⟨q, hq, hhalf, hafter, hwindow,
    mild_pairing_forcing_or_residual hN hhalf hhit (fun j => residualWork j q) (hbalance q hq)⟩

/-- Metric decay gives the same last-crossing charge after converting
    the moving metric to the ambient Hilbert norm. -/
theorem mild_first_crossing_of_movingMetric_decay
    {a b κ frontier cap C D : ℝ} {N : ℕ} (hab : a ≤ b) (hκ : 0 < κ)
    (hfrontier : 0 < frontier) (hcap : 0 < cap) (hC : 0 < C) (hD : 0 < D) (hN : 0 < N)
    (F : ℝ → E →L[ℝ] E) (y z : ℝ → E)
    (hy : ContinuousOn y (Icc a b)) (hz : ContinuousOn z (Icc a b))
    (hsize : ∀ t ∈ Icc a b, ‖y t‖ ≤ cap)
    (hcontrol : ∀ t ∈ Icc a b, ‖z t‖ ≤ C * ‖F t (z t)‖)
    (hmetric : ∀ t ∈ Icc a b,
      ‖F t (z t)‖ ≤ Real.exp (-κ * (b - t)) * ‖F b (z b)‖)
    (hterminal : ‖F b (z b)‖ ≤ D)
    (hhit : frontier ≤ |⟪y b, z b⟫_ℝ|)
    (mainWork : ℝ → ℝ) (residualWork : Fin N → ℝ → ℝ)
    (hbalance : ∀ q ∈ Ioo a b, ⟪y b, z b⟫_ℝ - ⟪y q, z q⟫_ℝ =
      mainWork q + ∑ j, residualWork j q) :
    frontier / 2 ≤ |⟪y a, z a⟫_ℝ| ∨
      ∃ q ∈ Ioo a b, |⟪y q, z q⟫_ℝ| = frontier / 2 ∧
        (∀ t ∈ Ioc q b, frontier / 2 < |⟪y t, z t⟫_ℝ|) ∧
        b - q ≤ Real.log (2 * (cap * (C * D)) / frontier) / κ ∧
        (frontier / 4 ≤ |mainWork q| ∨
          ∃ j, frontier / (4 * (N : ℝ)) ≤ |residualWork j q|) := by
  have hdecay (t : ℝ) (ht : t ∈ Icc a b) :
      ‖z t‖ ≤ (C * D) * Real.exp (-κ * (b - t)) := by
    calc
      _ ≤ C * ‖F t (z t)‖ := hcontrol t ht
      _ ≤ C * (Real.exp (-κ * (b - t)) * ‖F b (z b)‖) :=
        mul_le_mul_of_nonneg_left (hmetric t ht) hC.le
      _ ≤ C * (Real.exp (-κ * (b - t)) * D) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hterminal (Real.exp_nonneg _)) hC.le
      _ = _ := by ring
  exact mild_first_crossing_of_amplitude_decay hab hκ hfrontier hcap (mul_pos hC hD) hN
    y z hy hz hsize hdecay hhit mainWork residualWork hbalance

end NavierStokes
