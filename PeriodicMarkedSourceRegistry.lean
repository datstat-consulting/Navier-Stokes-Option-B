import PeriodicFiniteClusterRegistry
import OwnershipMarkedPacketWork
import OwnershipResidualInputPower

/-!
# Physical source records after subtracting marked work

The finite spatial list is chosen before the stage test. A charge in
the signed remainder emits packets with at least one unmarked input
when the marked work includes every pair whose two inputs were retained.
-/

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

set_option maxHeartbeats 1450000 in
/-- The unmarked part of the signed physical source work determines a
    finite charged bundle outside the marked spatial pairs. -/
theorem SolvesOn.exists_finiteSupportedSource_spatial_packet_registry_of_unmarked_charge_on_inputs
    {T ν s minimumCharge B : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hs : s < T) (hmin : 0 < minimumCharge) (hB : 0 < B)
    (U : Finset WaveVector) :
    ∃ J : Finset OwnershipSpatialSourceIndex, ∀ (D₀ D₁ : Finset WaveVector), D₀ ⊆ U → D₁ ⊆ U →
      ∀ pairs : Finset PeriodicSourceIndex, (∀ i ∈ pairs, i.1.1 ∈ D₀ ∧ i.2.1 ∈ D₁) →
      ∀ (marked : Finset OwnershipSpatialSourceIndex) (G : ℝ → PhysicalPeriodicSource), ContinuousOn G (Icc 0 s) →
      ∀ {r q b : ℝ}, 0 ≤ r → q ∈ Ioc r s → minimumCharge ≤ b →
      (∀ t ∈ Ioc r q, ‖G t‖ ≤ B) →
      (∀ t ∈ Ioc r q, ∀ z ∉ pairs, physicalPeriodicSourceBasis.repr (G t) z = 0) →
      let F := normalizedFourierSourceAt hu zero_lt_one 0
      b ≤ |(∫ t in r..q, (⟪G t, F t⟫_ℂ).re) - ownershipMarkedPacketWork r q marked G F| →
      ∃ Q : Finset OwnershipInteractionPacketIndex,
        (∀ z ∈ Q, z.2 ∈ J ∧ z.2 ∉ marked ∧ (ownershipInputPacketModes z.2.1 ∩ D₀).Nonempty ∧
          (ownershipInputPacketModes z.2.2 ∩ D₁).Nonempty) ∧
        (b / (2 * B * Real.sqrt (q - r))) ^ 2 ≤
          ∑ z ∈ Q, ‖∫ t in Ioc r q, ⟪ownershipInteractionPacketAtom (r := r) (s := q) z t, F t⟫_ℂ‖ ^ 2 := by
  let F := normalizedFourierSourceAt hu zero_lt_one 0
  have hFcont : ContinuousOn F (Icc 0 s) := hu.continuousOn_physicalPeriodicSource hs
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hFcont
  let C := max 1 C₀
  let L := max 0 s
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hL : 0 ≤ L := le_max_left _ _
  let ε := minimumCharge / (4 * (B * C * L + 1))
  have hden : 0 < B * C * L + 1 := by positivity
  have hε : 0 < ε := div_pos hmin (mul_pos (by norm_num) hden)
  obtain ⟨J, hJ⟩ := exists_finite_ownership_packet_spatial_registry_of_unmarked_charge (sourceInputPairs U) hε
  refine ⟨J, ?_⟩
  intro D₀ D₁ hD₀U hD₁U pairs hpairs marked G hGcont r q b hr hq hb hbound hsupport F' hcharge
  let μ := ownershipTimeMeasure r q
  have hI : Ioc r q ⊆ Icc 0 s := fun _ ht => ⟨hr.trans ht.1.le, ht.2.trans hq.2⟩
  haveI : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr ((measure_mono hI).trans_lt isCompact_Icc.measure_lt_top).ne
  have hae : ∀ᵐ t ∂μ, t ∈ Ioc r q := ae_restrict_mem measurableSet_Ioc
  have hGnorm : ∀ᵐ t ∂μ, ‖G t‖ ≤ B := hae.mono fun t ht => hbound t ht
  have hFnorm : ∀ᵐ t ∂μ, ‖F t‖ ≤ C := hae.mono fun t ht => (hC₀ t (hI ht)).trans (le_max_right _ _)
  have hg : MemLp G 2 μ := MemLp.of_bound ((hGcont.mono hI).aestronglyMeasurable measurableSet_Ioc) B hGnorm
  have hf := hu.memLp_physicalPeriodicSource hr (hq.2.trans_lt hs)
  let G₂ := hg.toLp G
  let F₂ := hf.toLp F
  have hnormG : ‖G₂‖ ≤ B * Real.sqrt (q - r) := norm_toLp_annularSource_le hq.1 hB.le hg hGnorm
  have hnormF : ‖F₂‖ ≤ C * Real.sqrt (q - r) := norm_toLp_annularSource_le hq.1 hC.le hf hFnorm
  have hlen : q - r ≤ L := by have := le_max_right 0 s; linarith only [hq.2, hr, this]
  have htau : ε * ‖G₂‖ * ‖F₂‖ ≤ b / 4 := by
    calc
      _ ≤ ε * (B * Real.sqrt (q - r)) * (C * Real.sqrt (q - r)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hnormG hε.le) hnormF (norm_nonneg _) (by positivity)
      _ = ε * (B * C * (q - r)) := by
        rw [show ε * (B * Real.sqrt (q - r)) * (C * Real.sqrt (q - r)) =
          ε * (B * C * Real.sqrt (q - r) ^ 2) by ring, Real.sq_sqrt (sub_nonneg.mpr hq.1.le)]
      _ ≤ ε * (B * C * L + 1) := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hlen (mul_nonneg hB.le hC.le)).trans (le_add_of_nonneg_right zero_le_one)) hε.le
      _ = minimumCharge / 4 := by dsimp only [ε]; field_simp [hden.ne']
      _ ≤ _ := div_le_div_of_nonneg_right hb (by norm_num)
  have hInt : Integrable (fun t => ⟪G t, F t⟫_ℂ) μ := by
    refine (L2.integrable_inner (𝕜 := ℂ) G₂ F₂).congr ?_
    filter_upwards [hg.coeFn_toLp, hf.coeFn_toLp] with t hgt hft
    rw [show G₂ t = G t from hgt, show F₂ t = F t from hft]
  have hpair : (⟪G₂, F₂⟫_ℂ).re = ∫ t in r..q, (⟪G t, F t⟫_ℂ).re := by
    rw [L2.inner_def, intervalIntegral.integral_of_le hq.1.le]
    have heq : (∫ t, ⟪G₂ t, F₂ t⟫_ℂ ∂μ) = ∫ t, ⟪G t, F t⟫_ℂ ∂μ := by
      apply integral_congr_ae
      filter_upwards [hg.coeFn_toLp, hf.coeFn_toLp] with t hgt hft
      rw [show G₂ t = G t from hgt, show F₂ t = F t from hft]
    exact (congrArg Complex.re heq).trans (Complex.reCLM.integral_comp_comm hInt).symm
  have hmarked : ownershipMarkedPacketWork r q marked (fun t => G₂ t) (fun t => F₂ t) =
      ownershipMarkedPacketWork r q marked G F := by
    unfold ownershipMarkedPacketWork
    rw [intervalIntegral.integral_of_le hq.1.le, intervalIntegral.integral_of_le hq.1.le]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp, hf.coeFn_toLp] with t hgt hft
    rw [show G₂ t = G t from hgt, show F₂ t = F t from hft]
  have hcharge' : b ≤ |(⟪G₂, F₂⟫_ℂ).re -
      ownershipMarkedPacketWork r q marked (fun t => G₂ t) (fun t => F₂ t)| := by
    rw [hpair, hmarked]
    exact hcharge
  have hsupU : ∀ᵐ t ∂μ, ∀ z ∉ sourceInputPairs U, physicalPeriodicSourceBasis.repr (G₂ t) z = 0 := by
    filter_upwards [hg.coeFn_toLp, hae] with t hgt ht z hz
    rw [show G₂ t = G t from hgt]
    apply hsupport t ht z
    intro hpair
    obtain ⟨h₀, h₁⟩ := hpairs z hpair
    exact hz (mem_sourceInputPairs.mpr ⟨hD₀U h₀, hD₁U h₁⟩)
  let A : Set OwnershipSpatialSourceIndex := {z |
    (ownershipInputPacketModes z.1 ∩ D₀).Nonempty ∧ (ownershipInputPacketModes z.2 ∩ D₁).Nonempty}
  have hzero (z : OwnershipInteractionPacketIndex) (hz : z.2 ∉ A) : ownershipInteractionPacketAnalysis hq.1 G₂ z = 0 := by
    rw [ownershipInteractionPacketAnalysis_apply hq.1, L2.inner_def]
    refine (integral_congr_ae ?_).trans (show (∫ _ : ℝ, (0 : ℂ) ∂μ) = 0 by simp)
    filter_upwards [hg.coeFn_toLp, ownershipInteractionPacketAtom_ae (r := r) (s := q) z, hae] with t hgt ha ht
    rw [ha, show G₂ t = G t from hgt, inner_smul_left]
    have h := inner_physicalSourcePacketAtom_eq_zero_of_disjoint_input_support D₀ D₁ pairs
      hpairs (G t) (hsupport t ht) z.2 hz
    rw [h, mul_zero]
  obtain ⟨Q, hQ, hmass⟩ := hJ hq.1 G₂ F₂ hsupU marked A hzero (hmin.trans_le hb) hcharge' htau
  refine ⟨Q, hQ, ?_⟩
  have hpos : 0 < Real.sqrt (q - r) := Real.sqrt_pos.mpr (sub_pos.mpr hq.1)
  have heq : (B * Real.sqrt (q - r)) ^ 2 * (b / (2 * B * Real.sqrt (q - r))) ^ 2 = (b / 2) ^ 2 := by
    field_simp [hB.ne', hpos.ne']
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (mul_pos hB hpos))
  rw [heq]
  have hcoeff (z : OwnershipInteractionPacketIndex) : ownershipInteractionPacketAnalysis hq.1 F₂ z =
      ∫ t in Ioc r q, ⟪ownershipInteractionPacketAtom (r := r) (s := q) z t, F t⟫_ℂ := by
    rw [ownershipInteractionPacketAnalysis_apply hq.1, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with t hft
    rw [show F₂ t = F t from hft]
  calc
    _ ≤ (B * Real.sqrt (q - r)) ^ 2 * ∑ z ∈ Q, ‖ownershipInteractionPacketAnalysis hq.1 F₂ z‖ ^ 2 :=
      hmass.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnormG 2)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    _ = _ := congrArg (fun v : ℝ => (B * Real.sqrt (q - r)) ^ 2 * v)
      (Finset.sum_congr rfl (fun z _ => congrArg (fun v : ℂ => ‖v‖ ^ 2) (hcoeff z)))

theorem SolvesOn.exists_finiteSupportedSource_spatial_packet_registry_of_unmarked_charge
    {T ν s minimumCharge B : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hs : s < T) (hmin : 0 < minimumCharge) (hB : 0 < B)
    (U : Finset WaveVector) :
    ∃ J : Finset OwnershipSpatialSourceIndex, ∀ (D : Finset WaveVector), D ⊆ U →
      ∀ (marked : Finset OwnershipSpatialSourceIndex) (G : ℝ → PhysicalPeriodicSource), ContinuousOn G (Icc 0 s) →
      ∀ {r q b : ℝ}, 0 ≤ r → q ∈ Ioc r s → minimumCharge ≤ b →
      (∀ t ∈ Ioc r q, ‖G t‖ ≤ B) →
      (∀ t ∈ Ioc r q, ∀ z ∉ sourceInputPairs D, physicalPeriodicSourceBasis.repr (G t) z = 0) →
      let F := normalizedFourierSourceAt hu zero_lt_one 0
      b ≤ |(∫ t in r..q, (⟪G t, F t⟫_ℂ).re) - ownershipMarkedPacketWork r q marked G F| →
      ∃ Q : Finset OwnershipInteractionPacketIndex,
        (∀ z ∈ Q, z.2 ∈ J ∧ z.2 ∉ marked ∧ (ownershipInputPacketModes z.2.1 ∩ D).Nonempty ∧
          (ownershipInputPacketModes z.2.2 ∩ D).Nonempty) ∧
        (b / (2 * B * Real.sqrt (q - r))) ^ 2 ≤
          ∑ z ∈ Q, ‖∫ t in Ioc r q, ⟪ownershipInteractionPacketAtom (r := r) (s := q) z t,
            normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2 := by
  obtain ⟨J, hJ⟩ := hu.exists_finiteSupportedSource_spatial_packet_registry_of_unmarked_charge_on_inputs hs hmin hB U
  exact ⟨J, fun D hDU => hJ D D hDU hDU (sourceInputPairs D) (fun _ hi => mem_sourceInputPairs.mp hi)⟩

/-- The pairs whose two inputs are already in the register. -/
noncomputable def ownershipMarkedInputPairs (J : Finset OwnershipSpatialSourceIndex)
    (marked : Finset OwnershipInputPacketIndex) : Finset OwnershipSpatialSourceIndex := by
  classical
  exact J.filter (fun z => z.1 ∈ marked ∧ z.2 ∈ marked)

set_option maxHeartbeats 1100000 in
/-- Removing the work of pairs with two marked inputs forces an earlier
    cluster consisting entirely of unmarked inputs. One common frontier
    and one finite set of records work for every marked list. -/
theorem SolvesOn.exists_unmarked_registry_input_crossing_records
    {T ν r s minimumCharge B : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hr : 0 ≤ r) (hrs : r < s) (hs : s < T)
    (hmin : 0 < minimumCharge) (hB : 0 < B) (J : Finset OwnershipSpatialSourceIndex) :
    ∃ frontier > (0 : ℝ), let U := ownershipRegistryInputLabels J
      ∃ records : Finset (Finset OwnershipInputPacketIndex × ℝ), records.card ≤ 2 ^ U.card ∧
        (∀ x ∈ records, x.1 ⊆ U ∧ x.2 ∈ Ioc r s ∧ hu.ownershipInputClusterPower x.1 x.2 = frontier ∧
          ∀ t ∈ Ico r x.2, hu.ownershipInputClusterPower x.1 t < frontier) ∧
        ∀ (D : Finset WaveVector) (marked : Finset OwnershipInputPacketIndex) {q b : ℝ},
          q ∈ Ioc r s → minimumCharge ≤ b → ∀ Q : Finset OwnershipInteractionPacketIndex,
          (∀ z ∈ Q, z.2 ∈ J ∧ z.2 ∉ ownershipMarkedInputPairs J marked ∧
            (ownershipInputPacketModes z.2.1 ∩ D).Nonempty ∧ (ownershipInputPacketModes z.2.2 ∩ D).Nonempty) →
          (b / (2 * B * Real.sqrt (q - r))) ^ 2 ≤
            (∑ z ∈ Q, ‖∫ t in Ioc r q, ⟪ownershipInteractionPacketAtom (r := r) (s := q) z t,
              normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2) →
          ∃ P ⊆ U, P.Nonempty ∧ (∀ j ∈ P, j ∉ marked ∧ (ownershipInputPacketModes j ∩ D).Nonempty) ∧
            (frontier ≤ hu.ownershipInputClusterPower P r ∨ ∃ t ∈ Ioo r q, (P, t) ∈ records) := by
  classical
  let U := ownershipRegistryInputLabels J
  let F := normalizedFourierSourceAt hu zero_lt_one 0
  have hFcont : ContinuousOn F (Icc 0 s) := hu.continuousOn_physicalPeriodicSource hs
  obtain ⟨W₀, hW₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hFcont
  let W := max 1 W₀
  have hW : 0 < W := zero_lt_one.trans_le (le_max_left _ _)
  have hlen : 0 < s - r := sub_pos.mpr hrs
  let d := minimumCharge / (4 * B * Real.sqrt (s - r))
  have hd : 0 < d := by dsimp only [d]; positivity
  let frontier := d ^ 2 / (2 * W * (s - r))
  have hfrontier : 0 < frontier := by dsimp only [frontier]; positivity
  obtain ⟨records, hcard, hrec, hfind⟩ := hu.exists_finite_input_cluster_crossing_registry
    (frontier := frontier) hr hs U
  refine ⟨frontier, hfrontier, records, hcard, hrec, ?_⟩
  intro D marked q b hq hb Q hQ hmass
  let charge (z : OwnershipInteractionPacketIndex) := ‖∫ t in Ioc r q,
    ⟪ownershipInteractionPacketAtom (r := r) (s := q) z t, F t⟫_ℂ‖ ^ 2
  have hqpos := Real.sqrt_pos.mpr (sub_pos.mpr hq.1)
  have hdq : 2 * d ≤ b / (2 * B * Real.sqrt (q - r)) := by
    have heq : 2 * d = minimumCharge / (2 * B * Real.sqrt (s - r)) := by
      dsimp only [d]
      ring
    rw [heq]
    have hden : 0 < 2 * B * Real.sqrt (q - r) := by positivity
    exact (div_le_div_of_nonneg_left hmin.le hden
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sub_le_sub_right hq.2 r)) (by positivity))).trans
        (div_le_div_of_nonneg_right hb hden.le)
  have hm : (2 * d) ^ 2 ≤ ∑ z ∈ Q, charge z :=
    (pow_le_pow_left₀ (mul_nonneg (by norm_num) hd.le) hdq 2).trans hmass
  let Q₀ := Q.filter (fun z => z.2.1 ∉ marked)
  let Q₁ := Q.filter (fun z => z.2.1 ∈ marked)
  have hsplit : (∑ z ∈ Q₀, charge z) + (∑ z ∈ Q₁, charge z) = ∑ z ∈ Q, charge z := by
    rw [add_comm]
    exact Finset.sum_filter_add_sum_filter_not Q (fun z => z.2.1 ∈ marked) charge
  have hchoose : ∃ (second : Bool) (Q' : Finset OwnershipInteractionPacketIndex), Q' ⊆ Q ∧
      (∀ z ∈ Q', (if second then z.2.2 else z.2.1) ∉ marked) ∧ d ^ 2 ≤ ∑ z ∈ Q', charge z := by
    by_cases h₀ : d ^ 2 ≤ ∑ z ∈ Q₀, charge z
    · exact ⟨false, Q₀, Finset.filter_subset _ _, (fun _ hz => (Finset.mem_filter.mp hz).2), h₀⟩
    have h₁ : d ^ 2 ≤ ∑ z ∈ Q₁, charge z := by nlinarith only [hm, hsplit, lt_of_not_ge h₀, sq_nonneg d]
    refine ⟨true, Q₁, Finset.filter_subset _ _, ?_, h₁⟩
    intro z hz
    obtain ⟨hzQ, hz₀⟩ := Finset.mem_filter.mp hz
    exact fun hz₁ => (hQ z hzQ).2.1 (Finset.mem_filter.mpr ⟨(hQ z hzQ).1, hz₀, hz₁⟩)
  obtain ⟨second, Q', hsub, hnew, hcharge⟩ := hchoose
  let P := Q'.image (fun z => if second then z.2.2 else z.2.1)
  let L := Q'.image (fun z => if second then z.2.1 else z.2.2)
  have hP (j : OwnershipInputPacketIndex) (hj : j ∈ P) :
      j ∈ U ∧ j ∉ marked ∧ (ownershipInputPacketModes j ∩ D).Nonempty := by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hj
    have hloc := hQ z (hsub hz)
    refine ⟨?_, hnew z hz, ?_⟩
    · cases second
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hloc.1)
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hloc.1)
    · cases second
      · exact hloc.2.2.1
      · exact hloc.2.2.2
  have hne : Q'.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hcharge
    exact (sq_pos_of_pos hd).not_ge hcharge
  have hcap (t : ℝ) (ht : t ∈ Ioc r q) : hu.ownershipInputClusterPower L t ≤ W := by
    have ht' : t ∈ Ico 0 T := ⟨hr.trans ht.1.le, (ht.2.trans hq.2).trans_lt hs⟩
    have hclock : physicalTime 1 0 t = t := by simp [physicalTime]
    have hnorm : ‖F t‖ ≤ W :=
      (hW₀ t ⟨ht'.1, ht.2.trans hq.2⟩).trans (le_max_right _ _)
    change ‖normalizedFourierSourceAt hu zero_lt_one 0 t‖ ≤ W at hnorm
    rw [normalizedFourierSourceAt, dif_pos (show physicalTime 1 0 t ∈ Ico 0 T by rwa [hclock]),
      norm_normalizedFourierSource _ _ zero_lt_one 0, inv_one, one_mul, hclock] at hnorm
    exact (hu.ownershipInputClusterPower_le_gradientSquared ht' L 0).trans hnorm
  obtain ⟨t, ht, hhit⟩ := hu.exists_earlier_ownership_residual_input_power hr hq hs hd hW Q' L P second
    (fun _ hz => Finset.mem_image_of_mem _ hz) (fun _ hz => Finset.mem_image_of_mem _ hz) hcap hcharge
  have hPU : P ⊆ U := fun j hj => (hP j hj).1
  refine ⟨P, hPU, hne.image _, fun j hj => (hP j hj).2, ?_⟩
  by_cases hreset : hu.ownershipInputClusterPower P r < frontier
  · obtain ⟨v, hv, hvrec⟩ := hfind P hPU t ⟨ht.1, ht.2.le.trans hq.2⟩ hreset hhit
    exact Or.inr ⟨v, ⟨hv.1, hv.2.trans_lt ht.2⟩, hvrec⟩
  · exact Or.inl (le_of_not_gt hreset)

end NavierStokes
