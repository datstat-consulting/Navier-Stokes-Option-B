import PeriodicDiscretePacketFrame

open Filter MeasureTheory Set
open scoped ENNReal

namespace NavierStokes

private noncomputable def gridCell {N : ℕ} (z : PeriodicPacketGrid N) : Set Space :=
  univ.pi fun i => Ioc (((z i).val : ℝ) / N) ((((z i).val : ℝ) + 1) / N)

private def unitIocCell : Set Space := {y | ∀ i, y i ∈ Ioc (0 : ℝ) 1}

private theorem gridCell_subset_unitIocCell {N : ℕ} [NeZero N] (z : PeriodicPacketGrid N) :
    gridCell z ⊆ unitIocCell := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  intro y hy i
  have hyi := mem_univ_pi.mp hy i
  have hUpper : ((z i).val : ℝ) + 1 ≤ N := by
    exact_mod_cast Nat.succ_le_of_lt (ZMod.val_lt (z i))
  refine ⟨lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) hN.le) hyi.1, ?_⟩
  exact hyi.2.trans ((div_le_iff₀ hN).2 (by simpa only [one_mul] using hUpper))

private theorem gridCell_measurable {N : ℕ} (z : PeriodicPacketGrid N) :
    MeasurableSet (gridCell z) :=
  MeasurableSet.pi countable_univ fun _ _ => measurableSet_Ioc

private theorem gridCell_pairwise {N : ℕ} [NeZero N] :
    Pairwise (Function.onFun Disjoint (gridCell (N := N))) := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hstep {a b : ZMod N} (h : a.val < b.val) :
      ((a.val : ℝ) + 1) / N ≤ (b.val : ℝ) / N :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt h) hN.le
  intro z w hzw
  change Disjoint (gridCell z) (gridCell w)
  rw [Set.disjoint_left]
  intro y hz hw
  apply hzw
  funext i
  apply ZMod.val_injective N
  rcases lt_trichotomy (z i).val (w i).val with h | h | h
  · exact False.elim (not_lt_of_ge ((mem_univ_pi.mp hz i).2.trans (hstep h)) (mem_univ_pi.mp hw i).1)
  · exact h
  · exact False.elim (not_lt_of_ge ((mem_univ_pi.mp hw i).2.trans (hstep h)) (mem_univ_pi.mp hz i).1)

private theorem gridCell_volume_real {N : ℕ} [NeZero N] (z : PeriodicPacketGrid N) :
    (volume : Measure Space).real (gridCell z) = (N : ℝ)⁻¹ ^ 3 := by
  have hlen (i : Fin 3) : (((z i).val : ℝ) + 1) / N - (z i).val / N = (N : ℝ)⁻¹ := by
    rw [add_div, add_sub_cancel_left, one_div]
  rw [Measure.real, gridCell, volume_pi, Measure.pi_pi]
  simp only [Real.volume_Ioc, hlen, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg N))]

private theorem gridCell_distance {N : ℕ} [NeZero N] {z : PeriodicPacketGrid N}
    {y : Space} (hy : y ∈ gridCell z) :
    ‖periodicPacketGridPoint z - torusPoint y‖ ≤ (N : ℝ)⁻¹ := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  apply (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hN.le)).mpr
  intro i
  have hi := mem_univ_pi.mp hy i
  change ‖((((z i).val : ℝ) / (N : ℝ) : ℝ) : UnitAddCircle) - (y i : UnitAddCircle)‖ ≤ _
  rw [← AddCircle.coe_sub]
  refine (QuotientAddGroup.norm_mk_le_norm (m := ((z i).val : ℝ) / N - y i)).trans ?_
  rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hi.1.le), neg_sub]
  rw [add_div] at hi
  linarith only [hi.2, one_div (N : ℝ)]

/-- A function whose grid samples are bounded by its values within one grid
    spacing has a normalized grid sum bounded by its Haar integral. -/
theorem periodicPacketGrid_average_le_integral_of_local {N : ℕ} [NeZero N]
    (f : PacketTorus → ℝ) (hf : Continuous f) (hf₀ : ∀ y, 0 ≤ f y)
    (C : ℝ) (hC : 0 ≤ C)
    (hlocal : ∀ z : PeriodicPacketGrid N, ∀ y : PacketTorus,
      ‖periodicPacketGridPoint z - y‖ ≤ (N : ℝ)⁻¹ → f (periodicPacketGridPoint z) ≤ C * f y) :
    (N : ℝ)⁻¹ ^ 3 * (∑ z : PeriodicPacketGrid N, f (periodicPacketGridPoint z)) ≤
      C * ∫ y, f y ∂periodicTorusMeasure := by
  classical
  let F (y : Space) := C * f (torusPoint y)
  have htorus : Continuous torusPoint :=
    continuous_pi fun i => (AddCircle.continuous_mk' 1).comp (continuous_apply i)
  have hunit : unitIocCell ⊆ Icc (0 : Space) 1 := by
    intro y hy
    exact ⟨fun i => (hy i).1.le, fun i => (hy i).2⟩
  have hF : IntegrableOn F unitIocCell :=
    ((continuous_const.mul (hf.comp htorus)).continuousOn.integrableOn_compact isCompact_Icc).mono_set hunit
  have hrow (z : PeriodicPacketGrid N) :
      (N : ℝ)⁻¹ ^ 3 * f (periodicPacketGridPoint z) ≤ ∫ y in gridCell z, F y := by
    have hConst : IntegrableOn (fun _ : Space => f (periodicPacketGridPoint z)) (gridCell z) :=
      (continuous_const.continuousOn.integrableOn_compact isCompact_Icc).mono_set
        ((gridCell_subset_unitIocCell z).trans hunit)
    have hmono := setIntegral_mono_on hConst (hF.mono_set (gridCell_subset_unitIocCell z))
      (gridCell_measurable z) (fun y hy => hlocal z (torusPoint y) (gridCell_distance hy))
    have hvol : ((volume : Measure Space).restrict (gridCell z)).real univ = (N : ℝ)⁻¹ ^ 3 := by
      rw [Measure.real, Measure.restrict_apply_univ, ← Measure.real, gridCell_volume_real]
    simpa only [integral_const, hvol, smul_eq_mul] using hmono
  have hsub : (⋃ z ∈ (Finset.univ : Finset (PeriodicPacketGrid N)), gridCell z) ⊆ unitIocCell := by
    intro y hy
    simp only [mem_iUnion] at hy
    obtain ⟨z, _, hz⟩ := hy
    exact gridCell_subset_unitIocCell z hz
  calc
    _ = ∑ z : PeriodicPacketGrid N, (N : ℝ)⁻¹ ^ 3 * f (periodicPacketGridPoint z) :=
      Finset.mul_sum ..
    _ ≤ ∑ z : PeriodicPacketGrid N, ∫ y in gridCell z, F y := Finset.sum_le_sum fun z _ => hrow z
    _ = ∫ y in ⋃ z ∈ (Finset.univ : Finset (PeriodicPacketGrid N)), gridCell z, F y := by
      symm
      exact integral_biUnion_finset _ (fun z _ => gridCell_measurable z)
        (fun _ _ _ _ hzw => gridCell_pairwise hzw)
        (fun z _ => hF.mono_set (gridCell_subset_unitIocCell z))
    _ ≤ ∫ y in unitIocCell, F y :=
      setIntegral_mono_set hF (Eventually.of_forall fun y => mul_nonneg hC (hf₀ (torusPoint y)))
        (Eventually.of_forall hsub)
    _ = _ := by
      rw [show (∫ y in unitIocCell, F y) = C * ∫ y in unitIocCell, f (torusPoint y) from integral_const_mul _ _]
      congr 1
      simpa only [unitIocCell, torusPoint, periodicTorusMeasure, Pi.zero_apply, zero_add]
        using (UnitAddTorus.integral_preimage f (0 : Space)).symm

/-- A fixed nonnegative offset in the inverse-power profile leaves the
    grid-to-Haar comparison factor unchanged. -/
theorem periodicPacketGrid_offsetInversePow_average_le_integral {N : ℕ} [NeZero N]
    {R B a : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) (ha : 0 ≤ a) (hmesh : R / (N : ℝ) ≤ B)
    (p : ℕ) (x : PacketTorus) :
    (N : ℝ)⁻¹ ^ 3 * (∑ z : PeriodicPacketGrid N, 1 / (1 + (R * ‖periodicPacketGridPoint z - x‖ + a)) ^ p) ≤
      (1 + B) ^ p * ∫ y, 1 / (1 + (R * ‖y - x‖ + a)) ^ p ∂periodicTorusMeasure := by
  let f (y : PacketTorus) := 1 / (1 + (R * ‖y - x‖ + a)) ^ p
  have hf : Continuous f := by
    have hbase : Continuous (fun y : PacketTorus => 1 + (R * ‖y - x‖ + a)) :=
      continuous_const.add ((continuous_const.mul (continuous_id.sub continuous_const).norm).add continuous_const)
    apply continuous_const.div (hbase.pow p)
    intro y
    exact (pow_pos (by positivity : 0 < 1 + (R * ‖y - x‖ + a)) p).ne'
  refine periodicPacketGrid_average_le_integral_of_local f hf (fun _ => by dsimp [f]; positivity)
    ((1 + B) ^ p) (by positivity) ?_
  intro z y hy
  let g := periodicPacketGridPoint z
  have ht : ‖y - x‖ ≤ ‖g - x‖ + ‖g - y‖ := by
    calc
      ‖y - x‖ = ‖(g - x) + (y - g)‖ := congrArg norm (by abel)
      _ ≤ ‖g - x‖ + ‖y - g‖ := norm_add_le _ _
      _ = _ := by rw [norm_sub_rev y g]
  have hh : R * ‖g - y‖ ≤ B :=
    (mul_le_mul_of_nonneg_left hy hR).trans (by simpa only [div_eq_mul_inv] using hmesh)
  have hmul : 1 + (R * ‖y - x‖ + a) ≤ (1 + B) * (1 + (R * ‖g - x‖ + a)) := by
    calc
      _ ≤ 1 + (R * ‖g - x‖ + a) + B := by linarith [mul_le_mul_of_nonneg_left ht hR]
      _ ≤ _ := by nlinarith only [mul_nonneg hB (add_nonneg (mul_nonneg hR (norm_nonneg (g - x))) ha)]
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + (R * ‖y - x‖ + a)) hmul p
  change 1 / (1 + (R * ‖g - x‖ + a)) ^ p ≤ (1 + B) ^ p * (1 / (1 + (R * ‖y - x‖ + a)) ^ p)
  rw [mul_one_div]
  exact (div_le_div_iff₀ (pow_pos (by positivity) _) (pow_pos (by positivity) _)).2
    (by simpa only [one_mul, mul_pow] using hp)

/-- Normalized inverse-power samples on the ownership grid are bounded by the
    continuous torus integral when the spatial scale is resolved by the grid. -/
theorem periodicPacketGrid_inversePow_average_le_integral {N : ℕ} [NeZero N]
    {R B : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) (hmesh : R / (N : ℝ) ≤ B)
    (p : ℕ) (x : PacketTorus) :
    (N : ℝ)⁻¹ ^ 3 * (∑ z : PeriodicPacketGrid N, 1 / (1 + R * ‖periodicPacketGridPoint z - x‖) ^ p) ≤
      (1 + B) ^ p * ∫ y, 1 / (1 + R * ‖y - x‖) ^ p ∂periodicTorusMeasure := by
  simpa only [add_zero] using
    periodicPacketGrid_offsetInversePow_average_le_integral hR hB (le_refl (0 : ℝ)) hmesh p x

/-- The dyadic ownership grid resolves the spatial scale with the same
    constant on every shell of scale at least one. -/
theorem periodicDyadicPacketGrid_inversePow_average_le_integral (k : ℤ)
    (hk : 1 ≤ periodicDyadicScale k) (p : ℕ) (x : PacketTorus) :
    let R := periodicDyadicScale k
    let N := periodicDyadicGridSize k
    (N : ℝ)⁻¹ ^ 3 * (∑ z : PeriodicPacketGrid N, 1 / (1 + R * ‖periodicPacketGridPoint z - x‖) ^ p) ≤
      (1 + Real.pi / 4) ^ p * ∫ y, 1 / (1 + R * ‖y - x‖) ^ p ∂periodicTorusMeasure := by
  intro R N
  have hN : 0 < (N : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (periodicDyadicGridSize k))
  apply periodicPacketGrid_inversePow_average_le_integral (zero_le_one.trans hk) (by positivity) _ p x
  apply (div_le_iff₀ hN).2
  calc
    R = (Real.pi / 4) * ((8 / (2 * Real.pi)) * R) := by field_simp [Real.pi_ne_zero]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (periodicDyadicGridSize_bounds k hk).1 (by positivity)

end NavierStokes
