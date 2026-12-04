import OwnershipPacketFrame

/-!
# Signed work on marked interaction packets

Spatial marks include all Haar time labels. Parseval in the time
variable identifies their contribution with an integral of the selected
spatial coefficient pairings. The complementary charge can then be
detected in a fixed finite spatial list.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace NavierStokes

private noncomputable abbrev CoefficientL2 (ι : Type*) := lp (fun _ : ι => ℂ) 2

/-- The signed contribution of the marked spatial pairs to the source work. -/
noncomputable def ownershipMarkedPacketWork (r s : ℝ) (marked : Finset OwnershipSpatialSourceIndex)
    (G F : ℝ → PhysicalPeriodicSource) : ℝ :=
  ∫ t in r..s, (∑ z ∈ marked, ⟪physicalSourcePacketAnalysis (G t) z, physicalSourcePacketAnalysis (F t) z⟫_ℂ).re

private theorem continuousOn_ownershipMarkedPacketIntegrand {r s : ℝ}
    (marked : Finset OwnershipSpatialSourceIndex) {G F : ℝ → PhysicalPeriodicSource}
    (hG : ContinuousOn G (Icc r s)) (hF : ContinuousOn F (Icc r s)) :
    ContinuousOn (fun t => (∑ z ∈ marked,
      ⟪physicalSourcePacketAnalysis (G t) z, physicalSourcePacketAnalysis (F t) z⟫_ℂ).re) (Icc r s) := by
  apply Complex.continuous_re.comp_continuousOn
  apply continuousOn_finset_sum
  intro z _
  simp only [physicalSourcePacketAnalysis_apply]
  exact (continuousOn_const.inner hG).inner (continuousOn_const.inner hF)

theorem ownershipMarkedPacketWork_sub_left {r s : ℝ} (hrs : r ≤ s)
    (marked : Finset OwnershipSpatialSourceIndex) {G H F : ℝ → PhysicalPeriodicSource}
    (hG : ContinuousOn G (Icc r s)) (hH : ContinuousOn H (Icc r s)) (hF : ContinuousOn F (Icc r s)) :
    ownershipMarkedPacketWork r s marked (fun t => G t - H t) F =
      ownershipMarkedPacketWork r s marked G F - ownershipMarkedPacketWork r s marked H F := by
  unfold ownershipMarkedPacketWork
  rw [← intervalIntegral.integral_sub
    ((continuousOn_ownershipMarkedPacketIntegrand marked hG hF).intervalIntegrable_of_Icc hrs)
    ((continuousOn_ownershipMarkedPacketIntegrand marked hH hF).intervalIntegrable_of_Icc hrs)]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [map_sub, lp.coeFn_sub, Pi.sub_apply, inner_sub_left, Finset.sum_sub_distrib, Complex.sub_re]

theorem ownershipMarkedPacketWork_add_adjacent {r a q : ℝ} (hra : r ≤ a) (haq : a ≤ q)
    (marked : Finset OwnershipSpatialSourceIndex) {G F : ℝ → PhysicalPeriodicSource}
    (hG : ContinuousOn G (Icc r q)) (hF : ContinuousOn F (Icc r q)) :
    ownershipMarkedPacketWork r a marked G F + ownershipMarkedPacketWork a q marked G F =
      ownershipMarkedPacketWork r q marked G F := by
  have hW := continuousOn_ownershipMarkedPacketIntegrand marked hG hF
  exact intervalIntegral.integral_add_adjacent_intervals
    ((hW.mono (Icc_subset_Icc_right haq)).intervalIntegrable_of_Icc hra)
    ((hW.mono (Icc_subset_Icc_left hra)).intervalIntegrable_of_Icc haq)

private noncomputable def ownershipSpatialCoefficient (r s : ℝ) (z : OwnershipSpatialSourceIndex) :
    Lp PhysicalPeriodicSource 2 (ownershipTimeMeasure r s) →L[ℂ] OwnershipTimeL2 r s :=
  (innerSL ℂ (physicalSourcePacketAtom z)).compLpL 2 (ownershipTimeMeasure r s)

private theorem ownershipSpatialCoefficient_ae {r s : ℝ} (z : OwnershipSpatialSourceIndex)
    (F : Lp PhysicalPeriodicSource 2 (ownershipTimeMeasure r s)) :
    ⇑(ownershipSpatialCoefficient r s z F) =ᶠ[ae (ownershipTimeMeasure r s)] fun t => physicalSourcePacketAnalysis (F t) z := by
  simpa only [ownershipSpatialCoefficient, innerSL_apply_apply, physicalSourcePacketAnalysis_apply] using
    (innerSL ℂ (physicalSourcePacketAtom z)).coeFn_compLpL F

private theorem ownershipInteractionPacketAnalysis_eq_spatialHaar {r s : ℝ} (hrs : r < s)
    (F : Lp PhysicalPeriodicSource 2 (ownershipTimeMeasure r s)) (i : OwnershipTimeHaarIndex)
    (z : OwnershipSpatialSourceIndex) :
    ownershipInteractionPacketAnalysis hrs F (i, z) =
      (ownershipTimeHaarBasis hrs).repr (ownershipSpatialCoefficient r s z F) i := by
  rw [ownershipInteractionPacketAnalysis_apply, HilbertBasis.repr_apply_apply, coe_ownershipTimeHaarBasis,
    L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ownershipSpatialCoefficient_ae z F,
    ownershipInteractionPacketAtom_ae (r := r) (s := s) (i, z)] with t hF hatom
  rw [hF, hatom, physicalSourcePacketAnalysis_apply, inner_smul_left, RCLike.inner_apply']

theorem ownershipSpatialPairing_integrable {r s : ℝ}
    (G F : Lp PhysicalPeriodicSource 2 (ownershipTimeMeasure r s)) (z : OwnershipSpatialSourceIndex) :
    Integrable (fun t => ⟪physicalSourcePacketAnalysis (G t) z, physicalSourcePacketAnalysis (F t) z⟫_ℂ)
      (ownershipTimeMeasure r s) := by
  refine (L2.integrable_inner (𝕜 := ℂ) (ownershipSpatialCoefficient r s z G)
    (ownershipSpatialCoefficient r s z F)).congr ?_
  filter_upwards [ownershipSpatialCoefficient_ae z G, ownershipSpatialCoefficient_ae z F] with t hG hF
  rw [hG, hF]

/-- Summing over the entire Haar time family for one spatial pair gives
    its actual time-integrated coefficient pairing. -/
theorem tsum_ownershipInteractionPacketAnalysis_inner_of_spatial {r s : ℝ} (hrs : r < s)
    (G F : Lp PhysicalPeriodicSource 2 (ownershipTimeMeasure r s)) (z : OwnershipSpatialSourceIndex) :
    (∑' i : OwnershipTimeHaarIndex, ⟪ownershipInteractionPacketAnalysis hrs G (i, z),
      ownershipInteractionPacketAnalysis hrs F (i, z)⟫_ℂ) =
        ∫ t, ⟪physicalSourcePacketAnalysis (G t) z, physicalSourcePacketAnalysis (F t) z⟫_ℂ
          ∂ownershipTimeMeasure r s := by
  simp_rw [ownershipInteractionPacketAnalysis_eq_spatialHaar hrs]
  rw [← lp.inner_eq_tsum, (ownershipTimeHaarBasis hrs).repr.inner_map_map, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ownershipSpatialCoefficient_ae z G, ownershipSpatialCoefficient_ae z F] with t hG hF
  rw [hG, hF]

private theorem norm_sq_sum_pairing_le {ι : Type*} (P : Finset ι) (g f : CoefficientL2 ι) :
    ‖∑ z ∈ P, ⟪g z, f z⟫_ℂ‖ ^ 2 ≤ (∑ z ∈ P, ‖g z‖ ^ 2) * ∑ z ∈ P, ‖f z‖ ^ 2 := by
  calc
    _ ≤ (∑ z ∈ P, ‖g z‖ * ‖f z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_inner_le_norm _ _)) 2
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq P (fun z => ‖g z‖) (fun z => ‖f z‖)

private theorem sum_sq_le_norm_sq_coefficientL2 {ι : Type*} (P : Finset ι) (f : CoefficientL2 ι) :
    (∑ z ∈ P, ‖f z‖ ^ 2) ≤ ‖f‖ ^ 2 := by
  have hsum : Summable (fun z => ‖f z‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp f)
  exact (hsum.sum_le_tsum P (fun _ _ => sq_nonneg _)).trans_eq
    (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.norm_rpow_eq_tsum (by norm_num) f).symm)

/-- Restricting the spatial coefficient pairing to marked pairs preserves
    the product-of-norms bound, uniformly in the size of the register. -/
theorem abs_ownershipMarkedPacketWork_le {r s B : ℝ} (hrs : r ≤ s)
    (marked : Finset OwnershipSpatialSourceIndex) (G F : ℝ → PhysicalPeriodicSource)
    (hG : ContinuousOn G (Icc r s)) (hF : ContinuousOn F (Icc r s))
    (hB : ∀ t ∈ Icc r s, ‖G t‖ ≤ B) :
    |ownershipMarkedPacketWork r s marked G F| ≤ B * ∫ t in r..s, ‖F t‖ := by
  let V := physicalSourcePacketAnalysis
  let W (t : ℝ) := (∑ z ∈ marked, ⟪V (G t) z, V (F t) z⟫_ℂ).re
  have hW : ContinuousOn W (Icc r s) := continuousOn_ownershipMarkedPacketIntegrand marked hG hF
  have hpoint (t : ℝ) (ht : t ∈ Icc r s) : |W t| ≤ B * ‖F t‖ := by
    have hs (g : PhysicalPeriodicSource) : (∑ z ∈ marked, ‖V g z‖ ^ 2) ≤ ‖g‖ ^ 2 := by
      simpa only [V, LinearIsometry.norm_map] using sum_sq_le_norm_sq_coefficientL2 marked (V g)
    have hsq := (norm_sq_sum_pairing_le marked (V (G t)) (V (F t))).trans
      (mul_le_mul (hs (G t)) (hs (F t)) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
    rw [← mul_pow] at hsq
    exact (Complex.abs_re_le_norm _).trans ((le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans
      (mul_le_mul_of_nonneg_right (hB t ht) (norm_nonneg _)))
  calc
    _ ≤ ∫ t in r..s, |W t| := by
      simpa only [ownershipMarkedPacketWork, V, W, Real.norm_eq_abs] using
        (intervalIntegral.norm_integral_le_integral_norm (f := W) hrs)
    _ ≤ ∫ t in r..s, B * ‖F t‖ := intervalIntegral.integral_mono_on hrs
      (hW.abs.intervalIntegrable_of_Icc hrs) ((hF.norm.const_mul B).intervalIntegrable_of_Icc hrs) hpoint
    _ = _ := intervalIntegral.integral_const_mul _ _

set_option maxHeartbeats 1050000 in
/-- After subtracting the marked signed work, a charged remainder
    selects its packet bundle outside the marked spatial pairs. -/
theorem exists_finite_ownership_packet_spatial_registry_of_unmarked_charge (D : Finset PeriodicSourceIndex)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ J : Finset OwnershipSpatialSourceIndex, ∀ {r s b : ℝ} (hrs : r < s)
      (G F : Lp PhysicalPeriodicSource 2 (ownershipTimeMeasure r s)),
      (∀ᵐ t ∂ownershipTimeMeasure r s, ∀ z ∉ D, physicalPeriodicSourceBasis.repr (G t) z = 0) →
      ∀ (marked : Finset OwnershipSpatialSourceIndex) (A : Set OwnershipSpatialSourceIndex),
      (∀ z : OwnershipInteractionPacketIndex, z.2 ∉ A → ownershipInteractionPacketAnalysis hrs G z = 0) →
      0 < b → b ≤ |(⟪G, F⟫_ℂ).re - ownershipMarkedPacketWork r s marked (fun t => G t) (fun t => F t)| →
      ε * ‖G‖ * ‖F‖ ≤ b / 4 →
      ∃ P : Finset OwnershipInteractionPacketIndex, (∀ z ∈ P, z.2 ∈ J ∧ z.2 ∉ marked ∧ z.2 ∈ A) ∧
        (b / 2) ^ 2 ≤ ‖G‖ ^ 2 * ∑ z ∈ P, ‖ownershipInteractionPacketAnalysis hrs F z‖ ^ 2 := by
  classical
  obtain ⟨J, hJ⟩ := exists_finite_ownership_packet_spatial_tail D hε
  refine ⟨J, ?_⟩
  intro r s b hrs G F hsupp marked A hzero hb hcharge herror
  let V := ownershipInteractionPacketAnalysis hrs
  let g := V G
  let f := V F
  let c (z : OwnershipInteractionPacketIndex) : ℂ := ⟪g z, f z⟫_ℂ
  let markedCoeffs (z : OwnershipInteractionPacketIndex) : ℂ := if z.2 ∈ marked then c z else 0
  let openCoeffs (z : OwnershipInteractionPacketIndex) : ℂ := if z.2 ∈ marked then 0 else c z
  have hsum : HasSum c ⟪G, F⟫_ℂ := by
    rw [← V.inner_map_map G F, lp.inner_eq_tsum]
    exact (lp.summable_inner g f).hasSum
  have hmarked : Summable markedCoeffs := by
    have heq : markedCoeffs = ({z : OwnershipInteractionPacketIndex | z.2 ∈ marked} : Set _).indicator c := by
      funext z
      simp only [markedCoeffs, Set.indicator_apply, Set.mem_setOf_eq]
    rw [heq]
    exact hsum.summable.indicator _
  have hopen : Summable openCoeffs := by
    have h : openCoeffs = c - markedCoeffs := by
      funext z
      by_cases hz : z.2 ∈ marked <;> simp [openCoeffs, markedCoeffs, hz]
    rw [h]
    exact hsum.summable.sub hmarked
  have hsplit : (∑' z, openCoeffs z) + (∑' z, markedCoeffs z) = ⟪G, F⟫_ℂ := by
    have hadd : (fun z => openCoeffs z + markedCoeffs z) = c := by
      funext z
      by_cases hz : z.2 ∈ marked <;> simp [openCoeffs, markedCoeffs, hz]
    rw [← hopen.tsum_add hmarked]
    simpa only [hadd] using hsum.tsum_eq
  have hm : (∑' z, markedCoeffs z).re = ownershipMarkedPacketWork r s marked (fun t => G t) (fun t => F t) := by
    unfold ownershipMarkedPacketWork
    rw [intervalIntegral.integral_of_le hrs.le]
    have hi := integrable_finset_sum marked (fun z _ => ownershipSpatialPairing_integrable G F z)
    have hreal : (∫ t in Ioc r s, (∑ z ∈ marked,
        ⟪physicalSourcePacketAnalysis (G t) z, physicalSourcePacketAnalysis (F t) z⟫_ℂ)).re =
        ∫ t in Ioc r s, (∑ z ∈ marked,
          ⟪physicalSourcePacketAnalysis (G t) z, physicalSourcePacketAnalysis (F t) z⟫_ℂ).re :=
      (Complex.reCLM.integral_comp_comm hi).symm
    rw [← hreal, integral_finset_sum _ (fun z _ => ownershipSpatialPairing_integrable G F z)]
    let hswap := Equiv.prodComm OwnershipSpatialSourceIndex OwnershipTimeHaarIndex
    have hs : Summable (fun z : OwnershipSpatialSourceIndex × OwnershipTimeHaarIndex => markedCoeffs (hswap z)) :=
      hmarked.comp_injective hswap.injective
    rw [← hswap.tsum_eq markedCoeffs, hs.tsum_prod]
    congr 1
    rw [tsum_eq_sum (s := marked)]
    · refine Finset.sum_congr rfl fun z hz => ?_
      change (∑' i : OwnershipTimeHaarIndex, markedCoeffs (i, z)) = _
      simpa only [markedCoeffs, if_pos hz, c, g, f, V] using
        tsum_ownershipInteractionPacketAnalysis_inner_of_spatial hrs G F z
    · intro z hz
      change (∑' i : OwnershipTimeHaarIndex, markedCoeffs (i, z)) = 0
      simp [markedCoeffs, hz]
  have hremain : b ≤ ‖∑' z, openCoeffs z‖ := by
    have hreal := congrArg Complex.re hsplit
    rw [Complex.add_re, hm] at hreal
    have hre : (⟪G, F⟫_ℂ).re - ownershipMarkedPacketWork r s marked (fun t => G t) (fun t => F t) =
        (∑' z, openCoeffs z).re := by linarith only [hreal]
    rw [hre] at hcharge
    exact hcharge.trans (Complex.abs_re_le_norm _)
  have hpos : 3 * b / 4 < ‖∑' z, openCoeffs z‖ := by linarith only [hb, hremain]
  obtain ⟨K, hK⟩ := ((tendsto_order.mp hopen.hasSum.norm).1 _ hpos).exists
  let P := K.filter (fun z => z.2 ∈ J ∧ z.2 ∉ marked ∧ z.2 ∈ A)
  let Q := K.filter (fun z => z.2 ∉ J ∧ z.2 ∉ marked ∧ z.2 ∈ A)
  have hK_eq : (∑ z ∈ K, openCoeffs z) = (∑ z ∈ P, c z) + ∑ z ∈ Q, c z := by
    let active := K.filter (fun z => z.2 ∉ marked ∧ z.2 ∈ A)
    have hzero' (z : OwnershipInteractionPacketIndex) (hz : z ∈ K) (hza : z ∉ active) : openCoeffs z = 0 := by
      by_cases hmark : z.2 ∈ marked
      · exact if_pos hmark
      have hnA : z.2 ∉ A := fun h => hza (Finset.mem_filter.mpr ⟨hz, hmark, h⟩)
      simp [openCoeffs, hmark, c, g, V, hzero z hnA]
    have hs₀ := Finset.sum_subset (Finset.filter_subset _ _ : active ⊆ K) hzero'
    have hs₁ : (∑ z ∈ active, openCoeffs z) = ∑ z ∈ active, c z :=
      Finset.sum_congr rfl fun z hz => if_neg (Finset.mem_filter.mp hz).2.1
    have hP : active.filter (fun z => z.2 ∈ J) = P := by
      ext z
      simp [active, P, and_assoc, and_comm]
    have hQ : active.filter (fun z => z.2 ∉ J) = Q := by
      ext z
      simp [active, Q, and_assoc, and_comm]
    rw [← hs₀, hs₁, ← hP, ← hQ]
    exact (Finset.sum_filter_add_sum_filter_not active (fun z => z.2 ∈ J) c).symm
  have htailG : (∑ z ∈ Q, ‖g z‖ ^ 2) ≤ ε ^ 2 * ‖G‖ ^ 2 :=
    hJ hrs G hsupp Q (fun _ hz => (Finset.mem_filter.mp hz).2.1)
  have htail : ‖∑ z ∈ Q, c z‖ ≤ ε * ‖G‖ * ‖F‖ := by
    have hF : (∑ z ∈ Q, ‖f z‖ ^ 2) ≤ ‖F‖ ^ 2 := by
      simpa only [f, V, LinearIsometry.norm_map] using sum_sq_le_norm_sq_coefficientL2 Q f
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ ≤ (∑ z ∈ Q, ‖g z‖ ^ 2) * ∑ z ∈ Q, ‖f z‖ ^ 2 := norm_sq_sum_pairing_le Q g f
      _ ≤ (ε ^ 2 * ‖G‖ ^ 2) * ‖F‖ ^ 2 := mul_le_mul htailG hF (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = _ := by ring
  have hkeep : b / 2 ≤ ‖∑ z ∈ P, c z‖ := by
    rw [hK_eq] at hK
    have htri := (norm_add_le (∑ z ∈ P, c z) (∑ z ∈ Q, c z)).trans
      (add_le_add le_rfl (htail.trans herror))
    linarith only [hK, htri]
  have hG : (∑ z ∈ P, ‖g z‖ ^ 2) ≤ ‖G‖ ^ 2 := by
    simpa only [g, V, LinearIsometry.norm_map] using sum_sq_le_norm_sq_coefficientL2 P g
  refine ⟨P, fun _ hz => (Finset.mem_filter.mp hz).2, ?_⟩
  calc
    _ ≤ ‖∑ z ∈ P, c z‖ ^ 2 := pow_le_pow_left₀ (by positivity) hkeep 2
    _ ≤ (∑ z ∈ P, ‖g z‖ ^ 2) * ∑ z ∈ P, ‖f z‖ ^ 2 := norm_sq_sum_pairing_le P g f
    _ ≤ _ := mul_le_mul_of_nonneg_right hG (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end NavierStokes
