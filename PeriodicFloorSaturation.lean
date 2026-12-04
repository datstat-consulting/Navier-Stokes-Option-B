import PeriodicFloorResidualRetention
import OwnershipResidualInputPower

/-!
# Expansion of the high-residual input registry

The physical source pairing selects an unmarked high input when the
deficit of the marked high inputs fits the error budget. The bundle
then selects a cluster at reset or a strictly earlier first hit from
the records fixed before the mask is chosen.
-/

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

local notation "Phase" => PeriodicFramePhase
local notation "PacketPoint" => PacketTorus × WaveVector
local notation "PacketTriple" => PacketPoint × PacketPoint × PacketPoint

set_option maxHeartbeats 1700000 in
/-- The charged high floor residual adds an input label outside the
    marked list, with a record that precedes the end of the charged test
    unless that cluster is already above its frontier at reset. -/
theorem SolvesOn.exists_floorHighResidual_new_input_record {T ν r s minimumCharge : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (hr : 0 ≤ r) (hrs : r < s) (hs : s < T) (hmin : 0 < minimumCharge) (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∃ W > (0 : ℝ), ∃ frontier > (0 : ℝ), ∃ J : Finset OwnershipSpatialSourceIndex,
      let U := ownershipRegistryInputLabels J
      ∃ records : Finset (Finset OwnershipInputPacketIndex × ℝ), records.card ≤ 2 ^ U.card ∧
        (∀ x ∈ records, x.1 ⊆ U ∧ x.2 ∈ Ioc r s ∧ hu.ownershipInputClusterPower x.1 x.2 = frontier ∧
          ∀ t ∈ Ico r x.2, hu.ownershipInputClusterPower x.1 t < frontier) ∧
        ∀ (M highFloor : ℝ) (K : Finset ℤ) (S : Finset ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E),
        (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) → (∀ k ∈ S, k ≤ N) →
        ∀ (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
        (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
        ∀ (second : Bool) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ),
        (∀ k l m, Measurable (w k l m)) → (∀ k l m z, ‖w k l m z‖ ≤ 1) →
        ∀ (marked : Finset OwnershipInputPacketIndex) (B δ : ℝ), 0 ≤ B → 0 ≤ δ →
        let D := retainedRegistryInputModes N E
        let Dₗ := D.filter (fun n => frequencyMagnitude n ≤ M)
        let Dₕ := D.filter (fun n => highFloor < frequencyMagnitude n)
        let low (z : OwnershipSpatialSourceIndex) := if second then z.1 else z.2
        (∀ z ∈ J, ∀ i, ‖periodicSolenoidalSectionSignal E hE₀ (ownershipInverseGradientPacket Dₗ (low z)) i‖ ≤ B) →
        (∀ j ∈ marked,
          let f := periodicSolenoidalSectionSignal E hE₀ (ownershipInverseGradientPacket Dₕ j)
          16 * (∑ i : Fin 3, ∫ x, (1 - a x) ^ 2 * ‖periodicDyadicGaussianIsometry (f i) x‖ ^ 2
            ∂periodicMultiscaleMeasure) ≤ δ ^ 2) →
        C * B * δ * Real.sqrt (J.card : ℝ) * W * (s - r) ≤ minimumCharge / 8 →
        ∀ {q b : ℝ}, q ∈ Ioc r s → minimumCharge ≤ b →
        let G (t : ℝ) := periodicFloorHighResidualSourceTest M S N E hE₀ a ha ha₁ second w
          (velocityFourierCoeff (fun x => u (x, t))) highFloor
        b ≤ |∫ t in r..q, (⟪G t, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re| →
        ∃ P ⊆ U, P.Nonempty ∧ (∀ j ∈ P, j ∉ marked ∧ (ownershipInputPacketModes j ∩ Dₕ).Nonempty) ∧
          (frontier ≤ hu.ownershipInputClusterPower P r ∨ ∃ t ∈ Ioo r q, (P, t) ∈ records) := by
  classical
  obtain ⟨A, hA, htest⟩ := hu.exists_uniform_retainedSectionSourceTest_bound hν N
  obtain ⟨Cᵥ, hCᵥ, hloc⟩ := exists_norm_periodicLerayLocalizedSectionSignal_le
  let V := Cᵥ * Real.sqrt (cellEnergy 0 u₀)
  have hV : 0 ≤ V := mul_nonneg hCᵥ (Real.sqrt_nonneg _)
  let F := normalizedFourierSourceAt hu zero_lt_one 0
  have hFcont : ContinuousOn F (Icc 0 s) := hu.continuousOn_physicalPeriodicSource hs
  obtain ⟨W₀, hW₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hFcont
  let W := max 1 W₀
  have hW : 0 < W := zero_lt_one.trans_le (le_max_left _ _)
  let ε := minimumCharge / (8 * (A * W * (s - r) + 1))
  have hblock : 0 < s - r := sub_pos.mpr hrs
  have hden : 0 < A * W * (s - r) + 1 := by positivity
  have hε : 0 < ε := div_pos hmin (mul_pos (by norm_num) hden)
  obtain ⟨C, hC, J, hpack⟩ := exists_floorHighResidual_spatial_registry_outside_retained N hε
  let d := minimumCharge / (2 * A * Real.sqrt (s - r))
  let frontier := d ^ 2 / (2 * W * (s - r))
  have hd : 0 < d := by dsimp only [d]; positivity
  have hfrontier : 0 < frontier := by dsimp only [frontier]; positivity
  obtain ⟨records, hcard, hrecord, hfind⟩ := hu.exists_finite_input_cluster_crossing_registry (frontier := frontier) hr hs
    (ownershipRegistryInputLabels J)
  refine ⟨C * V, mul_nonneg hC hV, W, hW, frontier, hfrontier, J, records, hcard, hrecord, ?_⟩
  intro M highFloor K S E hE₀ hK hS a ha ha₁ haK second w hw hw₁ marked B δ hB hδ D Dₗ Dₕ low hLow hHigh hsmall
    q b hq hbmin G hcharge
  let high (z : OwnershipSpatialSourceIndex) := if second then z.2 else z.1
  let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
  let μ := ownershipTimeMeasure r q
  let retained := J.filter (fun z => high z ∈ marked)
  have hDₗ : Dₗ ⊆ D := Finset.filter_subset _ _
  have hDₕ : Dₕ ⊆ D := Finset.filter_subset _ _
  have hsupport {D₀ D₁ : Finset WaveVector} (h₀ : D₀ ⊆ D) (h₁ : D₁ ⊆ D) :
      (D₀.product (Finset.univ : Finset (Fin 3))).product (D₁.product (Finset.univ : Finset (Fin 3))) ⊆ sourceInputPairs D := by
    intro z hz
    obtain ⟨hleft, hright⟩ := Finset.mem_product.mp hz
    exact mem_sourceInputPairs.mpr ⟨h₀ (Finset.mem_product.mp hleft).1, h₁ (Finset.mem_product.mp hright).1⟩
  have hGcont : ContinuousOn G (Icc 0 s) :=
    continuousOn_periodicFloorHighResidualSourceTest M S N E hE₀ a ha ha₁ second w hw hw₁ c
      (hu.continuousOn_velocityFourierCoeff hs) highFloor
  have hI : Ioc r q ⊆ Icc 0 s := fun _ ht => ⟨hr.trans ht.1.le, ht.2.trans hq.2⟩
  have hae : ∀ᵐ t ∂μ, t ∈ Ioc r q := ae_restrict_mem measurableSet_Ioc
  have hGbound : ∀ᵐ t ∂μ, ‖G t‖ ≤ A := by
    filter_upwards [hae] with t ht
    have ht' : t ∈ Ico 0 T := ⟨(hI ht).1, (hI ht).2.trans_lt hs⟩
    cases second
    · exact htest t ht' K S E hE₀ hK hS a ha ha₁ haK w hw₁ _ (hsupport hDₕ hDₗ) true false
    · exact htest t ht' K S E hE₀ hK hS a ha ha₁ haK w hw₁ _ (hsupport hDₗ hDₕ) false true
  haveI : IsFiniteMeasure μ := by dsimp only [μ, ownershipTimeMeasure]; infer_instance
  have hg : MemLp G 2 μ := MemLp.of_bound
    ((hGcont.mono hI).aestronglyMeasurable measurableSet_Ioc) A hGbound
  have hf := hu.memLp_physicalPeriodicSource hr (hq.2.trans_lt hs)
  let G₂ := hg.toLp G
  let F₂ := hf.toLp F
  have hFbound : ∀ᵐ t ∂μ, ‖F t‖ ≤ W := hae.mono fun t ht => (hW₀ t (hI ht)).trans (le_max_right _ _)
  have hG₂ := norm_toLp_annularSource_le hq.1 hA.le hg hGbound
  have hF₂ := norm_toLp_annularSource_le hq.1 hW.le hf hFbound
  have hpair : ⟪G₂, F₂⟫_ℂ = ∫ t in Ioc r q, ⟪G t, F t⟫_ℂ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp, hf.coeFn_toLp] with t ht hft
    rw [show G₂ t = G t from ht, show F₂ t = F t from hft]
  have hforce : b ≤ ‖⟪G₂, F₂⟫_ℂ‖ := by
    have hInt : Integrable (fun t => ⟪G t, F t⟫_ℂ) μ :=
      (L2.integrable_inner (𝕜 := ℂ) G₂ F₂).congr (by
        filter_upwards [hg.coeFn_toLp, hf.coeFn_toLp] with t ht hft
        rw [show G₂ t = G t from ht, show F₂ t = F t from hft])
    rw [hpair]
    apply (hcharge.trans_eq ?_).trans (Complex.abs_re_le_norm _)
    rw [intervalIntegral.integral_of_le hq.1.le]
    exact congrArg abs (Complex.reCLM.integral_comp_comm hInt)
  have hv : ∀ᵐ t ∂μ, ∀ i, ‖periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁
      (fun n => if n ∈ D then c t n else 0) i‖ ≤ V := hae.mono fun t ht i =>
    hloc K E hE₀ hK a ha ha₁ haK _ _ (Real.sqrt_nonneg _)
      (fun j => hu.norm_cutSolenoidalSection_le_initial hν ⟨(hI ht).1, (hI ht).2.trans_lt hs⟩
        D E hE₀ (Finset.filter_subset _ _) j) i
  have hηData : ∀ z ∈ retained,
      (∀ i, ‖periodicSolenoidalSectionSignal E hE₀ (ownershipInverseGradientPacket Dₗ (low z)) i‖ ≤ B) ∧
      16 * (∑ i : Fin 3, ∫ x, (1 - a x) ^ 2 * ‖periodicDyadicGaussianIsometry
        (periodicSolenoidalSectionSignal E hE₀ (ownershipInverseGradientPacket Dₕ (high z)) i) x‖ ^ 2
        ∂periodicMultiscaleMeasure) ≤ δ ^ 2 := fun z hz =>
    ⟨hLow z (Finset.mem_filter.mp hz).1, hHigh (high z) (Finset.mem_filter.mp hz).2⟩
  let η := C * B * V * δ * Real.sqrt ((retained.card : ℝ) * (q - r))
  have hlen : 0 ≤ q - r := sub_nonneg.mpr hq.1.le
  have hlen' : q - r ≤ s - r := sub_le_sub_right hq.2 _
  have hεbound : ε * ‖G₂‖ * ‖F₂‖ ≤ minimumCharge / 8 := by
    calc
      _ ≤ ε * (A * Real.sqrt (q - r)) * (W * Real.sqrt (q - r)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hG₂ hε.le) hF₂ (norm_nonneg _) (by positivity)
      _ = ε * (A * W * (q - r)) := by
        rw [show ε * (A * Real.sqrt (q - r)) * (W * Real.sqrt (q - r)) =
          ε * (A * W * Real.sqrt (q - r) ^ 2) by ring, Real.sq_sqrt hlen]
      _ ≤ ε * (A * W * (s - r) + 1) := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hlen' (mul_nonneg hA.le hW.le)).trans (le_add_of_nonneg_right zero_le_one)) hε.le
      _ = _ := by dsimp only [ε]; field_simp [hden.ne']
  have hCard : (retained.card : ℝ) ≤ J.card := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hηbound : η * ‖F₂‖ ≤ minimumCharge / 8 := by
    have hfactor : 0 ≤ C * B * V * δ := mul_nonneg (mul_nonneg (mul_nonneg hC hB) hV) hδ
    have hfactor' : 0 ≤ C * V * B * δ := mul_nonneg (mul_nonneg (mul_nonneg hC hV) hB) hδ
    have hη : 0 ≤ η := mul_nonneg hfactor (Real.sqrt_nonneg _)
    calc
      _ ≤ η * (W * Real.sqrt (q - r)) := mul_le_mul_of_nonneg_left hF₂ hη
      _ = C * V * B * δ * Real.sqrt (retained.card : ℝ) * W * (q - r) := by
        dsimp only [η]
        rw [Real.sqrt_mul (Nat.cast_nonneg _)]
        calc
          _ = C * V * B * δ * Real.sqrt (retained.card : ℝ) * W * Real.sqrt (q - r) ^ 2 := by ring
          _ = _ := by rw [Real.sq_sqrt hlen]
      _ ≤ C * V * B * δ * Real.sqrt (J.card : ℝ) * W * (s - r) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hCard) hfactor') hW.le
        · exact hlen'
        · exact hlen
        · exact mul_nonneg (mul_nonneg hfactor' (Real.sqrt_nonneg _)) hW.le
      _ ≤ _ := hsmall
  have herr : ε * ‖G₂‖ * ‖F₂‖ + η * ‖F₂‖ ≤ b / 4 := by linarith only [hεbound, hηbound, hbmin]
  obtain ⟨Q, hQ, hmass⟩ := hpack M highFloor S E hE₀ hS a ha ha₁ second w hw hw₁ c retained hq.1 G₂ F₂
    B V δ hB hV hδ hg.coeFn_toLp hv hηData (hmin.trans_le hbmin) hforce herr
  have hmass' : (b / (2 * A * Real.sqrt (q - r))) ^ 2 ≤
      ∑ z ∈ Q, ‖∫ t in Ioc r q, ⟪ownershipInteractionPacketAtom (r := r) (s := q) z t, F t⟫_ℂ‖ ^ 2 := by
    have hnorm (z : OwnershipInteractionPacketIndex) : ownershipInteractionPacketAnalysis hq.1 F₂ z =
        ∫ t in Ioc r q, ⟪ownershipInteractionPacketAtom (r := r) (s := q) z t, F t⟫_ℂ := by
      rw [ownershipInteractionPacketAnalysis_apply hq.1, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp] with t ht
      rw [show F₂ t = F t from ht]
    have hpos : 0 < A * Real.sqrt (q - r) := mul_pos hA (Real.sqrt_pos.mpr (sub_pos.mpr hq.1))
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hpos)
    rw [show (A * Real.sqrt (q - r)) ^ 2 * (b / (2 * A * Real.sqrt (q - r))) ^ 2 = (b / 2) ^ 2 by
      field_simp [hA.ne', (Real.sqrt_pos.mpr (sub_pos.mpr hq.1)).ne']]
    simp_rw [← hnorm]
    exact hmass.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hG₂ 2)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hQne : Q.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty, mul_zero] at hmass
    exact (sq_pos_of_pos (by linarith only [hmin, hbmin] : 0 < b / 2)).not_ge hmass
  let P := Q.image (fun z => high z.2)
  let L := Q.image (fun z => low z.2)
  have hP : P ⊆ ownershipRegistryInputLabels J := by
    intro j hj
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hj
    cases second
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst (hQ z hz).1)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd (hQ z hz).1)
  have hPcut (j : OwnershipInputPacketIndex) (hj : j ∈ P) :
      j ∉ marked ∧ (ownershipInputPacketModes j ∩ Dₕ).Nonempty := by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hj
    refine ⟨fun h => (hQ z hz).2.1 (Finset.mem_filter.mpr ⟨(hQ z hz).1, h⟩), ?_⟩
    cases second
    · exact (hQ z hz).2.2.1
    · exact (hQ z hz).2.2.2
  have hcap (t : ℝ) (ht : t ∈ Ioc r q) : hu.ownershipInputClusterPower L t ≤ W := by
    have ht' : t ∈ Ico 0 T := ⟨(hI ht).1, (hI ht).2.trans_lt hs⟩
    have hclock : physicalTime 1 0 t = t := by simp [physicalTime]
    have hf : ‖F t‖ ≤ W := (hW₀ t (hI ht)).trans (le_max_right _ _)
    change ‖normalizedFourierSourceAt hu zero_lt_one 0 t‖ ≤ W at hf
    rw [normalizedFourierSourceAt, dif_pos (show physicalTime 1 0 t ∈ Ico 0 T by rwa [hclock]),
      norm_normalizedFourierSource _ _ zero_lt_one 0, inv_one, one_mul, hclock] at hf
    exact (hu.ownershipInputClusterPower_le_gradientSquared ht' L 0).trans hf
  have hdq : d ≤ b / (2 * A * Real.sqrt (q - r)) := by
    dsimp only [d]
    have hA₂ : 0 < 2 * A := mul_pos (by norm_num) hA
    have hpos : 0 < 2 * A * Real.sqrt (q - r) := mul_pos hA₂ (Real.sqrt_pos.mpr (sub_pos.mpr hq.1))
    exact (div_le_div_of_nonneg_left hmin.le hpos
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlen') hA₂.le)).trans
      (div_le_div_of_nonneg_right hbmin hpos.le)
  obtain ⟨t, ht, hhit⟩ := hu.exists_earlier_ownership_residual_input_power hr hq hs hd hW Q L P second
    (fun _ hz => Finset.mem_image_of_mem _ hz) (fun _ hz => Finset.mem_image_of_mem _ hz) hcap
    ((pow_le_pow_left₀ hd.le hdq 2).trans hmass')
  refine ⟨P, hP, hQne.image _, hPcut, ?_⟩
  by_cases hreset : hu.ownershipInputClusterPower P r < frontier
  · obtain ⟨t', ht', hrecord'⟩ := hfind P hP t ⟨ht.1, ht.2.le.trans hq.2⟩ hreset hhit
    exact Or.inr ⟨t', ⟨ht'.1, ht'.2.trans_lt ht.2⟩, hrecord'⟩
  · exact Or.inl (le_of_not_gt hreset)

end NavierStokes
