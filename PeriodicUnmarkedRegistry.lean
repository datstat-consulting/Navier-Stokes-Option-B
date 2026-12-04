import PeriodicFiniteClusterRegistry
import PeriodicRegistryPacketRetention
import OwnershipResidualInputPower

/-!
# Unmarked inputs of a charged recurrent registry cell

Retention makes the source test small on marked residual inputs. The
remaining packet charge yields an input cluster entirely outside the
marked list, with its first hit chosen from a common finite registry.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

local notation "Phase" => PeriodicFramePhase
local notation "PacketPoint" => PacketTorus × WaveVector
local notation "PacketTriple" => PacketPoint × PacketPoint × PacketPoint

/-- The recurrent input frontier uses the integrated gradient budget of
    the block. The minimum charge keeps the denominator positive. -/
noncomputable def recurrentInputRegistryFrontier (u : Velocity) (r s minimumCharge testBound : ℝ) : ℝ :=
  (minimumCharge / (2 * testBound * Real.sqrt (s - r))) ^ 2 /
    (2 * (minimumCharge + ∫ t in Ioc r s, cellIntegral 0 (gradientSquared (fun x => u (x, t)))))

/-- A dissipation bound on the block gives a lower bound on its common input frontier. -/
theorem SolvesOn.le_recurrentInputRegistryFrontier_of_dissipation_le {T ν r s minimumCharge : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (hmin : 0 < minimumCharge)
    (testBound : ℝ) {payment : ℝ} (hpay : (dissipationMeasure T ν 0 u (Ioc r s)).toReal ≤ payment) :
    (minimumCharge / (2 * testBound * Real.sqrt (s - r))) ^ 2 /
        (2 * (minimumCharge + payment / ν)) ≤ recurrentInputRegistryFrontier u r s minimumCharge testBound := by
  let G (t : ℝ) := cellIntegral 0 (gradientSquared (fun x => u (x, t)))
  have hG (t : ℝ) : 0 ≤ G t := integral_nonneg fun _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcap : (∫ t in Ioc r s, G t) ≤ payment / ν := by
    rw [le_div_iff₀ hν, mul_comm, hu.viscosity_mul_integral_slice_gradientSquared hν.le hr hrs hs 0]
    exact hpay
  unfold recurrentInputRegistryFrontier
  exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg hmin
    (integral_nonneg hG))) (mul_le_mul_of_nonneg_left (add_le_add le_rfl hcap) (by norm_num))

/-- Choose a single late reset for all subsequent blocks. Their frontier
    then has a lower bound using the remaining duration and dissipation at
    that reset, regardless of the individual block endpoints. -/
theorem SolvesOn.exists_reset_recurrentInputRegistryFrontier_ge {T ν payment : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hT : 0 < T) (hpayment : 0 < payment) :
    ∃ reset ∈ Ico 0 T, ∀ {r s minimumCharge testBound : ℝ},
      reset ≤ r → r < s → s < T → 0 < minimumCharge → 0 < testBound →
      (minimumCharge / (2 * testBound * Real.sqrt (T - reset))) ^ 2 /
          (2 * (minimumCharge + payment / ν)) ≤ recurrentInputRegistryFrontier u r s minimumCharge testBound := by
  obtain ⟨reset, hreset, htail⟩ := exists_reset_dissipation_lt hu hν.le hT hpayment 0
  refine ⟨reset, hreset, ?_⟩
  intro r s minimumCharge testBound hresetR hrs hs hmin htest
  let μ := dissipationMeasure T ν 0 u
  letI : IsFiniteMeasure μ := dissipationMeasure_finite hu hν.le 0
  have hsub : Ioc r s ⊆ Ioo reset T := fun _ ht => ⟨hresetR.trans_lt ht.1, ht.2.trans_lt hs⟩
  have hpay : (μ (Ioc r s)).toReal ≤ payment :=
    (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)).trans htail.le
  have hbound := hu.le_recurrentInputRegistryFrontier_of_dissipation_le hν (hreset.1.trans hresetR) hrs.le hs hmin testBound hpay
  refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) hbound
  apply pow_le_pow_left₀ (by positivity)
  refine div_le_div_of_nonneg_left hmin.le (mul_pos (by positivity) (Real.sqrt_pos.mpr (sub_pos.mpr hrs))) ?_
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith only [hresetR, hs])) (by positivity)

set_option maxHeartbeats 1600000 in
/-- The cutoff and minimum charge determine one retention threshold and
    a finite list of first-hit records. Each charged mixed test yields a
    cluster of unmarked labels from its residual input slot. -/
theorem SolvesOn.exists_lowMixedRegistry_unmarked_input_crossing_registry {T ν : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) :
    ∃ testConstant > (0 : ℝ), ∀ {r s minimumCharge : ℝ}, 0 ≤ r → r < s → s < T → 0 < minimumCharge → ∀ N : ℕ,
    let testBound := testConstant * periodicDyadicScale (N : ℤ) ^ 5
    ∃ deficit > (0 : ℝ), ∃ frontier > (0 : ℝ),
      frontier = recurrentInputRegistryFrontier u r s minimumCharge testBound ∧ ∃ J : Finset OwnershipSpatialSourceIndex,
      let U := ownershipRegistryInputLabels J
      ∃ records : Finset (Finset OwnershipInputPacketIndex × ℝ), records.card ≤ 2 ^ U.card ∧
        (∀ x ∈ records, x.1 ⊆ U ∧ x.2 ∈ Ioc r s ∧ hu.ownershipInputClusterPower x.1 x.2 = frontier ∧
          ∀ t ∈ Ico r x.2, hu.ownershipInputClusterPower x.1 t < frontier) ∧
        ∀ (K : Finset ℤ) (S : Finset ℕ), (∀ k ∈ S, k < N) →
        ∀ (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E),
        (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) → (∀ k ∈ S, periodicDyadicBandModes (k : ℤ) ⊆ E) →
        ∀ (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
        (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
        ∀ (marked : Finset OwnershipInputPacketIndex),
        let D := retainedRegistryInputModes N E
        (∀ j ∈ marked, j ∈ U →
          let f := periodicSolenoidalSectionSignal E hE₀ (ownershipInverseGradientPacket D j)
          16 * (∑ i : Fin 3, ∫ z, (1 - a z) ^ 2 * ‖periodicDyadicGaussianIsometry (f i) z‖ ^ 2
            ∂periodicMultiscaleMeasure) ≤ deficit ^ 2) →
        ∀ (second : Bool) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ),
        (∀ k l m, Measurable (w k l m)) → (∀ k l m z, ‖w k l m z‖ ≤ 1) →
        ∀ {q b : ℝ}, q ∈ Ioc r s → minimumCharge ≤ b →
        let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
        let f (t : ℝ) := periodicSolenoidalSectionSignal E hE₀ (c t)
        let v (t : ℝ) := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ (c t)
        let work (t : ℝ) := (periodicDyadicConvectionAnalysisSum S (periodicMixedConvectionSignals (f t) (v t) second) w).re
        b ≤ |∫ t in r..q, work t| →
        ∃ P ⊆ U, P.Nonempty ∧ (∀ j ∈ P, j ∉ marked ∧ (ownershipInputPacketModes j ∩ D).Nonempty) ∧
          (frontier ≤ hu.ownershipInputClusterPower P r ∨ ∃ t ∈ Ioo r q, (P, t) ∈ records) := by
  classical
  obtain ⟨testConstant, htest, hTest⟩ := hu.exists_uniform_lowMixedRegistrySourceTest_bound_pow hν
  refine ⟨testConstant, htest, ?_⟩
  intro r s minimumCharge hr hrs hs hmin N M
  have hM : 0 < M := mul_pos htest (pow_pos (periodicDyadicScale_pos _) 5)
  let F := normalizedFourierSourceAt hu zero_lt_one 0
  let gradientPower (t : ℝ) := cellIntegral 0 (gradientSquared (fun x => u (x, t)))
  have hG (t : ℝ) : 0 ≤ gradientPower t := integral_nonneg fun _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  let W := minimumCharge + ∫ t in Ioc r s, gradientPower t
  have hW : 0 < W := add_pos_of_pos_of_nonneg hmin (integral_nonneg hG)
  have hGInt : IntegrableOn gradientPower (Ioc r s) := (hu.integrableOn_slice_gradientSquared hs 0).mono_set
    (fun _ ht => ⟨hr.trans ht.1.le, ht.2⟩)
  let box := annularCutoffModes (4 * periodicDyadicScale (N : ℤ))
  obtain ⟨J, θ, hθ, hpackets⟩ := hu.exists_finiteSupportedSource_spatial_packet_registry_excluding hs hmin hM box
  let U := ownershipRegistryInputLabels J
  obtain ⟨B, hB, hBcut⟩ := exists_uniform_norm_inverseGradientPacket_cuts box
    (zero_notMem_annularCutoffModes _) U
  obtain ⟨C, hC, hpair⟩ := exists_norm_inner_periodicLowMixedRegistrySourceTest_le_of_retention N
  obtain ⟨Cᵥ, hCᵥ, hloc⟩ := exists_norm_periodicLerayLocalizedSectionSignal_le
  let V := Cᵥ * Real.sqrt (cellEnergy 0 u₀)
  have hV : 0 ≤ V := mul_nonneg hCᵥ (Real.sqrt_nonneg _)
  let deficit := θ / (C * B * V + 1)
  have hden : 0 < C * B * V + 1 := by positivity
  have hdeficit : 0 < deficit := div_pos hθ hden
  have hsmall : C * B * V * deficit ≤ θ := by
    dsimp only [deficit]
    have hpos : 0 ≤ θ / (C * B * V + 1) := by positivity
    calc
      _ ≤ (C * B * V + 1) * (θ / (C * B * V + 1)) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hpos
      _ = θ := by field_simp [hden.ne']
  let d := minimumCharge / (2 * M * Real.sqrt (s - r))
  have hlen₀ := sub_pos.mpr hrs
  have hd : 0 < d := div_pos hmin (mul_pos (by positivity) (Real.sqrt_pos.mpr hlen₀))
  let frontier := d ^ 2 / (2 * W)
  have hfrontier : 0 < frontier := div_pos (sq_pos_of_pos hd) (mul_pos (by norm_num) hW)
  obtain ⟨records, hcard, hrecord, hfind⟩ :=
    hu.exists_finite_input_cluster_crossing_registry (frontier := frontier) hr hs U
  refine ⟨deficit, hdeficit, frontier, hfrontier, rfl, J, records, hcard, hrecord, ?_⟩
  intro K S hN E hE₀ hK hS a ha ha₁ haK marked D hretain second w hw hw₁ q b hq hb c f v work hcharge
  let residual (z : OwnershipSpatialSourceIndex) := if second then z.2 else z.1
  let opposite (z : OwnershipSpatialSourceIndex) := if second then z.1 else z.2
  let markedPairs := J.filter (fun z => residual z ∈ marked)
  let G (t : ℝ) := periodicLowMixedRegistrySourceTest S N E hE₀ a ha ha₁ second w (c t)
  have hDbox : D ⊆ box := retainedRegistryInputModes_subset_cutoff N E hE₀
  have hDE : D ⊆ E := Finset.filter_subset _ _
  have hresidual (z : OwnershipSpatialSourceIndex) (hz : z ∈ J) : residual z ∈ U := by
    cases second
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hz)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hz)
  have hopposite (z : OwnershipSpatialSourceIndex) (hz : z ∈ J) : opposite z ∈ U := by
    cases second
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hz)
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hz)
  have hreg (t : ℝ) (ht : t ∈ Ioc r q) : t ∈ Ico 0 T :=
    ⟨hr.trans ht.1.le, ht.2.trans_lt (hq.2.trans_lt hs)⟩
  have hGcont := continuousOn_periodicLowMixedRegistrySourceTest S N E hE₀ a ha ha₁ second w hw hw₁ c
    (fun n => hu.continuousOn_velocityFourierCoeff hs n)
  have hGnorm (t : ℝ) (ht : t ∈ Ioc r q) : ‖G t‖ ≤ M :=
    hTest N t (hreg t ht) K S E hE₀ hK hN a ha ha₁ haK second w hw₁
  have hGsupport (t : ℝ) (_ : t ∈ Ioc r q) (z : PeriodicSourceIndex) (hz : z ∉ sourceInputPairs D) :
      physicalPeriodicSourceBasis.repr (G t) z = 0 :=
    finitePeriodicSourceTest_one_repr_eq_zero_of_notMem _ _ z hz
  have hmarked (t : ℝ) (ht : t ∈ Ioc r q) (z : OwnershipSpatialSourceIndex) (hz : z ∈ markedPairs) :
      ‖physicalSourcePacketAnalysis (G t) z‖ ≤ θ := by
    obtain ⟨hzJ, hzmark⟩ := Finset.mem_filter.mp hz
    let cut (n : WaveVector) := if n ∈ D then c t n else 0
    let g := ownershipInverseGradientPacket D (residual z)
    have hVt : ∀ i, ‖periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ cut i‖ ≤ V :=
      hloc K E hE₀ hK a ha ha₁ haK cut _ (Real.sqrt_nonneg _)
        (hu.norm_cutSolenoidalSection_le_initial hν (hreg t ht) D E hE₀ hDE)
    have hg (i : Fin 3) : ‖periodicSolenoidalSectionSignal E hE₀ g i -
        periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ g i‖ ≤ deficit :=
      le_of_sq_le_sq ((norm_sq_periodicLerayLocalizedSectionSignal_sub_le_frame_deficit E hE₀ a ha ha₁ g i).trans
        (hretain (residual z) hzmark (hresidual z hzJ))) hdeficit.le
    rw [physicalSourcePacketAnalysis_apply, ← inner_conj_symm, Complex.norm_conj]
    exact (hpair K S E hE₀ hK (fun k hk => (hN k hk).le) a ha ha₁ haK second w hw hw₁ (c t) z
      B V deficit hB hV hdeficit.le (hBcut E hE₀ D hDbox hDE (opposite z) (hopposite z hzJ)) hVt hg).trans hsmall
  have hcharge' : b ≤ |∫ t in r..q, (⟪G t, F t⟫_ℂ).re| := by
    refine hcharge.trans_eq (congrArg abs (intervalIntegral.integral_congr fun t ht => ?_))
    have ht' : t ∈ Icc r q := by simpa only [uIcc_of_le hq.1.le] using ht
    exact (congrArg Complex.re (hu.lowMixedRegistrySourceTest_pairing
      ⟨hr.trans ht'.1, ht'.2.trans_lt (hq.2.trans_lt hs)⟩ K S N hN E hE₀ hK hS a ha ha₁ haK second w hw hw₁)).symm
  obtain ⟨Q, hQ, hmass⟩ := hpackets D hDbox markedPairs (Finset.filter_subset _ _) G hGcont
    hr hq hb hGnorm hGsupport hmarked hcharge'
  let P := Q.image (fun z => residual z.2)
  let L := Q.image (fun z => opposite z.2)
  have hP : P ⊆ U := by
    intro j hj
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hj
    exact hresidual z.2 (hQ z hz).1
  have hPcut (j : OwnershipInputPacketIndex) (hj : j ∈ P) :
      j ∉ marked ∧ (ownershipInputPacketModes j ∩ D).Nonempty := by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hj
    refine ⟨fun hm => (hQ z hz).2.1 (Finset.mem_filter.mpr ⟨(hQ z hz).1, hm⟩), ?_⟩
    cases second
    · exact (hQ z hz).2.2.1
    · exact (hQ z hz).2.2.2
  have hlen : q - r ≤ s - r := sub_le_sub_right hq.2 _
  have hdq : d ≤ b / (2 * M * Real.sqrt (q - r)) := by
    dsimp only [d]
    have hdenq : 0 < 2 * M * Real.sqrt (q - r) :=
      mul_pos (by positivity) (Real.sqrt_pos.mpr (sub_pos.mpr hq.1))
    exact (div_le_div_of_nonneg_left hmin.le hdenq
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlen) (by positivity))).trans
      (div_le_div_of_nonneg_right hb hdenq.le)
  have hchargeQ := (pow_le_pow_left₀ hd.le hdq 2).trans hmass
  have hQne : Q.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hchargeQ
    exact (sq_pos_of_pos hd).not_ge hchargeQ
  have hcap : (∫ t in Ioc r q, hu.ownershipInputClusterPower L t) ≤ W := by
    calc
      _ ≤ ∫ t in Ioc r q, gradientPower t := hu.integral_ownershipInputClusterPower_le_gradient hr (hq.2.trans_lt hs) L 0
      _ ≤ ∫ t in Ioc r s, gradientPower t := setIntegral_mono_set hGInt (ae_of_all _ hG) (.of_forall (Ioc_subset_Ioc_right hq.2))
      _ ≤ W := le_add_of_nonneg_left hmin.le
  obtain ⟨t, ht, hhit⟩ := hu.exists_earlier_ownership_residual_input_power_of_integral hr hq.1 (hq.2.trans_lt hs) hd hW Q L P second
    (fun _ hz => Finset.mem_image_of_mem _ hz) (fun _ hz => Finset.mem_image_of_mem _ hz) hcap hchargeQ
  refine ⟨P, hP, hQne.image _, hPcut, ?_⟩
  by_cases hreset : hu.ownershipInputClusterPower P r < frontier
  · obtain ⟨t', ht', hrecord'⟩ := hfind P hP t ⟨ht.1, ht.2.le.trans hq.2⟩ hreset hhit
    exact Or.inr ⟨t', ⟨ht'.1, ht'.2.trans_lt ht.2⟩, hrecord'⟩
  · exact Or.inl (le_of_not_gt hreset)

set_option maxHeartbeats 1250000 in
/-- The first charged transition selects an unmarked residual cluster
    when the current hull retains its marked inputs to the fixed tolerance. -/
theorem SolvesOn.exists_lowMixedRegistry_energy_excess_unmarked_crossing_registry {T ν r s minimumCharge : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (hr : 0 ≤ r) (hrs : r < s) (hs : s < T) (hmin : 0 < minimumCharge) (N : ℕ) :
    ∃ deficit > (0 : ℝ), ∃ frontier > (0 : ℝ), ∃ J : Finset OwnershipSpatialSourceIndex,
      let U := ownershipRegistryInputLabels J
      ∃ records : Finset (Finset OwnershipInputPacketIndex × ℝ), records.card ≤ 2 ^ U.card ∧
        (∀ x ∈ records, x.1 ⊆ U ∧ x.2 ∈ Ioc r s ∧ hu.ownershipInputClusterPower x.1 x.2 = frontier ∧
          ∀ t ∈ Ico r x.2, hu.ownershipInputClusterPower x.1 t < frontier) ∧
        ∀ (K : Finset ℤ) (S : Finset ℕ), (∀ k ∈ S, k < N) →
        ∀ (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E),
        (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) → (∀ k ∈ S, periodicDyadicBandModes (k : ℤ) ⊆ E) →
        ∀ (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
        (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
        let D := retainedRegistryInputModes N E
        ∀ {L energy error : ℝ}, 0 ≤ L →
        ∀ (core exterior : Set Phase) (hcore : MeasurableSet core) (hexterior : MeasurableSet exterior),
        let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
        let f (t : ℝ) := periodicSolenoidalSectionSignal E hE₀ (c t)
        let v (t : ℝ) := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ (c t)
        let labels := periodicTransitionLabels L N
        let run := periodicTransitionCellRun r L S f v core exterior hcore hexterior
        ∀ τ : Bool × (WaveVector × WaveVector × WaveVector) → ℝ, (∀ i ∈ labels, minimumCharge ≤ τ i) →
        energy + (∫ t in r..s, periodicMixedTransitionSum (L := L) S (f t) (v t) core exterior hcore hexterior) ≤ error →
        error + (∑ i ∈ labels, τ i) < energy →
        ∃ i ∈ labels, ∃ q ∈ Ioo r s, |run i q| = τ i ∧ (∀ j ∈ labels, ∀ t ∈ Ico r q, |run j t| < τ j) ∧
          ∀ (marked : Finset OwnershipInputPacketIndex),
          (∀ j ∈ marked, j ∈ U →
            let f := periodicSolenoidalSectionSignal E hE₀ (ownershipInverseGradientPacket D j)
            16 * (∑ i : Fin 3, ∫ z, (1 - a z) ^ 2 * ‖periodicDyadicGaussianIsometry (f i) z‖ ^ 2
              ∂periodicMultiscaleMeasure) ≤ deficit ^ 2) →
          ∃ P ⊆ U, P.Nonempty ∧ (∀ j ∈ P, j ∉ marked ∧ (ownershipInputPacketModes j ∩ D).Nonempty) ∧
            (frontier ≤ hu.ownershipInputClusterPower P r ∨ ∃ t ∈ Ioo r q, (P, t) ∈ records) := by
  obtain ⟨_, _, hregistry⟩ := hu.exists_lowMixedRegistry_unmarked_input_crossing_registry hν
  obtain ⟨deficit, hdeficit, frontier, hfrontier, _, J, records, hcard, hrecord, hinput⟩ :=
    hregistry hr hrs hs hmin N
  refine ⟨deficit, hdeficit, frontier, hfrontier, J, records, hcard, hrecord, ?_⟩
  intro K S hN E hE₀ hK hS a ha ha₁ haK D L energy error hL core exterior hcore hexterior c f v labels run τ hτ henergy hgap
  let work := ∫ t in r..s, periodicMixedTransitionSum (L := L) S (f t) (v t) core exterior hcore hexterior
  have hsign : (∑ i ∈ labels, τ i) < -work := by linarith only [henergy, hgap]
  have hexcess := hsign.trans_le (neg_le_abs work)
  have hc (n : WaveVector) : ContinuousOn (fun t => c t n) (Icc r s) :=
    (hu.continuousOn_velocityFourierCoeff hs n).mono (Icc_subset_Icc_left hr)
  have hf := continuousOn_periodicSolenoidalSectionSignal E hE₀ c hc
  have hv := continuousOn_periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ c hc
  obtain ⟨i, hi, q, hq, hhit, hfirst⟩ := exists_first_periodicTransitionCell_crossing hrs.le hL S N
    (fun k hk => (hN k hk).le) f v hf hv core exterior hcore hexterior τ (fun i hi => hmin.trans_le (hτ i hi)) hexcess
  refine ⟨i, hi, q, hq, hhit, hfirst, ?_⟩
  intro marked hretain
  let cell := periodicTransitionCell L core exterior hcore hexterior i
  exact hinput K S hN E hE₀ hK hS a ha ha₁ haK marked hretain i.1 (fun k l m => (cell k l m).indicator (fun _ => 1))
    (fun k l m => measurable_const.indicator (measurableSet_periodicTransitionCell L core exterior hcore hexterior i k l m))
    (fun k l m z => by
      classical
      change ‖(cell k l m).indicator (fun _ => (1 : ℂ)) z‖ ≤ 1
      rw [Set.indicator_apply]
      split <;> simp)
    ⟨hq.1, hq.2.le⟩ (hτ i hi) hhit.ge

end NavierStokes
