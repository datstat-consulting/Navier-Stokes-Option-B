import PeriodicFloorSaturation
import PeriodicFloorMaskRetention

/-!
# Realizing packet retention above the hull floor

The floor constrains the active scales of the paired soft union. Every
finite packet cut with frequencies at least four times the floor has a
complete cover in those scales. Once a hull contains a shoulder in each
covering shell, one amplitude controls the deficits of the whole finite
family, including after further shoulders are added.
-/

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NavierStokes

local notation "Phase" => PeriodicFramePhase
local notation "PacketPoint" => PacketTorus × WaveVector

/-- Choose one amplitude for a finite family of hull states. Each state
    need only carry shoulders on the dyadic bands of the packets marked
    in that state, after intersecting their modes with the retained cut. -/
theorem exists_pairedSoftUnion_amplitude_retains_supported_packets {ι α : Type*}
    (states : Finset α) (K : Finset ℤ) (E D : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (hDE : D ⊆ E)
    (H : α → ℤ → Finset ι) (P : α → Finset OwnershipInputPacketIndex) (ρ : ℤ → ι → PacketPoint → ℝ) (L : ℝ)
    (hρ : ∀ x ∈ states, ∀ k ∈ K, ∀ j ∈ H x k, Measurable (ρ k j))
    (hcover : ∀ x ∈ states, ∀ j ∈ P x, ∀ n ∈ D ∩ ownershipInputPacketModes j,
      ∀ k, n ∈ periodicDyadicBandModes k → k ∈ K ∧ (H x k).Nonempty)
    {deficit : ℝ} (hdeficit : 0 < deficit) :
    ∃ A₀ ≥ (0 : ℝ), ∀ A ≥ A₀, ∀ x ∈ states, ∀ j ∈ P x,
      let f := periodicSolenoidalSectionSignal E hE₀ (ownershipInverseGradientPacket D j)
      let a := periodicPairedSoftUnionMask K (H x) ρ A L
      16 * (∑ i : Fin 3, ∫ z, (1 - a z) ^ 2 * ‖periodicDyadicGaussianIsometry (f i) z‖ ^ 2
        ∂periodicMultiscaleMeasure) ≤ deficit ^ 2 := by
  classical
  let g (j : OwnershipInputPacketIndex) (i : Fin 3) :=
    periodicDyadicGaussianIsometry (periodicSolenoidalSectionSignal E hE₀ (ownershipInverseGradientPacket D j) i)
  have hstate (x : α) (hx : x ∈ states) : ∃ A₀ ≥ (0 : ℝ), ∀ A ≥ A₀, ∀ j ∈ P x,
      16 * (∑ i : Fin 3, ∫ z, (1 - periodicPairedSoftUnionMask K (H x) ρ A L z) ^ 2 * ‖g j i z‖ ^ 2
        ∂periodicMultiscaleMeasure) ≤ deficit ^ 2 := by
    let Kx := K.filter (fun k => (H x k).Nonempty)
    have hKx : Kx ⊆ K := Finset.filter_subset _ _
    let J := (P x).product (Finset.univ : Finset (Fin 3))
    have hg (p : OwnershipInputPacketIndex × Fin 3) (hp : p ∈ J) :
        ∀ᵐ z ∂periodicMultiscaleMeasure, z.1 ∉ Kx → g p.1 p.2 z = 0 := by
      let Dj := D ∩ ownershipInputPacketModes p.1
      have hDjE : Dj ⊆ E := Finset.inter_subset_left.trans hDE
      have hDj₀ : (0 : WaveVector) ∉ Dj := fun h => hE₀ (hDjE h)
      have hzero (n : WaveVector) (hn : n ∉ Dj) : ownershipInverseGradientPacket D p.1 n = 0 := by
        by_cases hnD : n ∈ D
        · have hnPacket : n ∉ ownershipInputPacketModes p.1 := fun h => hn (Finset.mem_inter.mpr ⟨hnD, h⟩)
          ext i
          simp only [ownershipInverseGradientPacket, if_pos hnD,
            ownershipInputPacketFourier_eq_zero_of_notMem p.1 n i hnPacket, zero_div, Pi.zero_apply]
        · exact if_neg hnD
      have hCov (n : WaveVector) (hn : n ∈ Dj) (k : ℤ) (hk : n ∈ periodicDyadicBandModes k) : k ∈ Kx :=
        Finset.mem_filter.mpr (hcover x hx p.1 (Finset.mem_product.mp hp).1 n hn k hk)
      dsimp only [g]
      rw [periodicSolenoidalSectionSignal_eq_on_support hDj₀ hE₀ hDjE _ hzero p.2]
      exact periodicDyadicGaussianIsometry_ae_eq_zero_off_cover Kx Dj hDj₀ hCov
        (fun n => lerayMode n (ownershipInverseGradientPacket D p.1 n) p.2)
    obtain ⟨A₀, hA₀, hamp⟩ := exists_pairedSoftUnion_amplitude_for_finite_supported_coefficients Kx (H x) ρ L
      (fun k hk => hρ x hx k (hKx hk)) (fun k hk => (Finset.mem_filter.mp hk).2)
      J (fun p => g p.1 p.2) hg (ε := deficit ^ 2 / 48) (by positivity)
    refine ⟨A₀, hA₀, fun A hA j hj => ?_⟩
    calc
      _ ≤ 16 * ∑ _ : Fin 3, deficit ^ 2 / 48 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
        hamp K hKx (H x) (fun _ _ => Finset.Subset.rfl) (hρ x hx) A hA (j, i)
          (Finset.mem_product.mpr ⟨hj, Finset.mem_univ _⟩)) (by norm_num)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]; ring
  have hlarge (x : α) (hx : x ∈ states) : ∀ᶠ A₀ : ℝ in atTop, ∀ A ≥ A₀, ∀ j ∈ P x,
      16 * (∑ i : Fin 3, ∫ z, (1 - periodicPairedSoftUnionMask K (H x) ρ A L z) ^ 2 * ‖g j i z‖ ^ 2
        ∂periodicMultiscaleMeasure) ≤ deficit ^ 2 := by
    obtain ⟨A₀, _, hA₀⟩ := hstate x hx
    exact (eventually_ge_atTop A₀).mono fun b hb A hA => hA₀ A (hb.trans hA)
  obtain ⟨A₀, hA₀, hall⟩ := ((eventually_ge_atTop (0 : ℝ)).and ((Finset.eventually_all states).mpr hlarge)).exists
  exact ⟨A₀, hA₀, fun A hA x hx => hall x hx A hA⟩

/-- A shoulder on each band of a finite cut retains every plane-wave
    input to the cut's source kernel. -/
theorem exists_pairedSoftUnion_amplitude_retains_planeModes {ι : Type*}
    (K : Finset ℤ) (E D : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (hDE : D ⊆ E)
    (H : ℤ → Finset ι) (ρ : ℤ → ι → PacketPoint → ℝ) (L : ℝ)
    (hρ : ∀ k ∈ K, ∀ j ∈ H k, Measurable (ρ k j))
    (hcover : ∀ n ∈ D, ∀ k, n ∈ periodicDyadicBandModes k → k ∈ K ∧ (H k).Nonempty)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ A₀ ≥ (0 : ℝ), ∀ A ≥ A₀,
      let a := periodicPairedSoftUnionMask K H ρ A L
      let ha := periodicPairedSoftUnionMask_measurable K H ρ A L hρ
      ∀ ha₁ : ∀ z, |a z| ≤ 1,
      ∀ z ∈ D.product (Finset.univ : Finset (Fin 3)), ∀ i,
        ‖periodicSolenoidalSectionSignal E hE₀ (periodicSourcePlaneMode z) i -
          periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ (periodicSourcePlaneMode z) i‖ ≤ δ := by
  classical
  let K₀ := K.filter (fun k => (H k).Nonempty)
  let J := (D.product (Finset.univ : Finset (Fin 3))).product (Finset.univ : Finset (Fin 3))
  let g (p : (WaveVector × Fin 3) × Fin 3) :=
    periodicDyadicGaussianIsometry (periodicSolenoidalSectionSignal E hE₀ (periodicSourcePlaneMode p.1) p.2)
  have hK₀ : K₀ ⊆ K := Finset.filter_subset _ _
  have hD₀ : (0 : WaveVector) ∉ D := fun h => hE₀ (hDE h)
  have hCov (n : WaveVector) (hn : n ∈ D) (k : ℤ) (hk : n ∈ periodicDyadicBandModes k) : k ∈ K₀ :=
    Finset.mem_filter.mpr (hcover n hn k hk)
  have hg (p : (WaveVector × Fin 3) × Fin 3) (hp : p ∈ J) :
      ∀ᵐ z ∂periodicMultiscaleMeasure, z.1 ∉ K₀ → g p z = 0 := by
    have hpD := (Finset.mem_product.mp (Finset.mem_product.mp hp).1).1
    have hsupp (n : WaveVector) (hn : n ∉ D) : periodicSourcePlaneMode p.1 n = 0 :=
      if_neg (fun (h : n = p.1.1) => hn (h.symm ▸ hpD))
    dsimp only [g]
    rw [periodicSolenoidalSectionSignal_eq_on_support hD₀ hE₀ hDE _ hsupp p.2]
    exact periodicDyadicGaussianIsometry_ae_eq_zero_off_cover K₀ D hD₀ hCov
      (fun n => lerayMode n (periodicSourcePlaneMode p.1 n) p.2)
  obtain ⟨A₀, hA₀, hamp⟩ := exists_pairedSoftUnion_amplitude_for_finite_supported_coefficients K₀ H ρ L
    (fun k hk => hρ k (hK₀ hk)) (fun k hk => (Finset.mem_filter.mp hk).2) J g hg
    (ε := δ ^ 2 / 48) (by positivity)
  refine ⟨A₀, hA₀, ?_⟩
  intro A hA a ha ha₁ p hp i
  apply le_of_sq_le_sq _ hδ.le
  refine (norm_sq_periodicLerayLocalizedSectionSignal_sub_le_frame_deficit E hE₀ a ha ha₁ (periodicSourcePlaneMode p) i).trans ?_
  calc
    _ ≤ 16 * ∑ _ : Fin 3, δ ^ 2 / 48 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
      hamp K hK₀ H (fun _ _ => Finset.Subset.rfl) hρ A hA (p, j) (Finset.mem_product.mpr ⟨hp, Finset.mem_univ _⟩)) (by norm_num)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]; ring

set_option maxHeartbeats 950000 in
/-- With a shoulder on every covering shell, one amplitude makes the
    deficits small for every inverse-gradient packet cut above the
    separated floor. The choice is uniform in the padded section and
    persists as the static hull grows. -/
theorem exists_pairedSoftUnion_retains_separated_floor_packets (U : Finset WaveVector)
    (hU₀ : (0 : WaveVector) ∉ U) (M : ℝ) (hU : ∀ n ∈ U, 4 * M ≤ frequencyMagnitude n)
    (P : Finset OwnershipInputPacketIndex) :
    ∃ K : Finset ℤ, (∀ k ∈ K, M ≤ periodicDyadicScale k) ∧
      (∀ n ∈ U, ∀ k, n ∈ periodicDyadicBandModes k → k ∈ K) ∧
      ∀ {ι : Type*} (H : ℤ → Finset ι) (ρ : ℤ → ι → PacketPoint → ℝ) (L : ℝ),
      (∀ k ∈ K, ∀ j ∈ H k, Measurable (ρ k j)) → (∀ k ∈ K, (H k).Nonempty) → ∀ δ > (0 : ℝ),
      ∃ A ≥ (0 : ℝ), ∀ (K' : Finset ℤ), K ⊆ K' → ∀ (H' : ℤ → Finset ι),
        (∀ k ∈ K, H k ⊆ H' k) → (∀ k ∈ K', ∀ j ∈ H' k, Measurable (ρ k j)) →
        ∀ A' : ℝ, A ≤ A' → ∀ (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
          (D : Finset WaveVector), D ⊆ U → D ⊆ E → ∀ j ∈ P,
        let f := periodicSolenoidalSectionSignal E hE₀ (ownershipInverseGradientPacket D j)
        let a := periodicPairedSoftUnionMask K' H' ρ A' L
        16 * (∑ i : Fin 3, ∫ z, (1 - a z) ^ 2 * ‖periodicDyadicGaussianIsometry (f i) z‖ ^ 2
          ∂periodicMultiscaleMeasure) ≤ δ ^ 2 := by
  classical
  obtain ⟨K, hFloor, hCover⟩ := exists_periodicDyadicScaleCover_above_floor U M hU
  refine ⟨K, hFloor, hCover, ?_⟩
  intro ι H ρ L hρ hH δ hδ
  let labels := (U.powerset.product P).product (Finset.univ : Finset (Fin 3))
  let g (z : (Finset WaveVector × OwnershipInputPacketIndex) × Fin 3) :=
    periodicDyadicGaussianIsometry (periodicSolenoidalSectionSignal U hU₀
      (ownershipInverseGradientPacket z.1.1 z.1.2) z.2)
  have hg (z : (Finset WaveVector × OwnershipInputPacketIndex) × Fin 3) (_ : z ∈ labels) :
      ∀ᵐ x ∂periodicMultiscaleMeasure, x.1 ∉ K → g z x = 0 :=
    periodicDyadicGaussianIsometry_ae_eq_zero_off_cover K U hU₀ hCover
      (fun n => lerayMode n (ownershipInverseGradientPacket z.1.1 z.1.2 n) z.2)
  obtain ⟨A, hA, hdef⟩ := exists_pairedSoftUnion_amplitude_for_finite_supported_coefficients K H ρ L hρ hH
    labels g hg (ε := δ ^ 2 / 48) (by positivity)
  refine ⟨A, hA, ?_⟩
  intro K' hK H' hH' hρ' A' hA' E hE₀ D hDU hDE j hj f a
  have hD₀ : (0 : WaveVector) ∉ D := fun h => hU₀ (hDU h)
  have hzero (n : WaveVector) (hn : n ∉ D) : ownershipInverseGradientPacket D j n = 0 := if_neg hn
  have hSignal (i : Fin 3) : f i = periodicSolenoidalSectionSignal U hU₀ (ownershipInverseGradientPacket D j) i :=
    (periodicSolenoidalSectionSignal_eq_on_support hD₀ hE₀ hDE _ hzero i).trans
      (periodicSolenoidalSectionSignal_eq_on_support hD₀ hU₀ hDU _ hzero i).symm
  have hterm (i : Fin 3) : (∫ z, (1 - a z) ^ 2 * ‖periodicDyadicGaussianIsometry (f i) z‖ ^ 2
      ∂periodicMultiscaleMeasure) ≤ δ ^ 2 / 48 := by
    rw [hSignal i]
    exact hdef K' hK H' hH' hρ' A' hA' ((D, j), i)
      (Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hDU, hj⟩, Finset.mem_univ _⟩)
  calc
    _ ≤ 16 * ∑ _ : Fin 3, δ ^ 2 / 48 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hterm i) (by norm_num)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]; ring

set_option maxHeartbeats 1400000 in
/-- On a fixed regular block the separated high residual is uniformly
    subthreshold once an initial soft union has one shoulder in each
    covering shell and sufficiently large amplitude. The same amplitude
    works for further hull insertions, all padded sections, and all
    bounded selectors on the retained shells. -/
theorem SolvesOn.exists_pairedSoftUnion_separated_floor_work_lt {T ν r s b : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (hr : 0 ≤ r) (hrs : r < s) (hs : s < T) (hb : 0 < b) (N : ℕ) (M : ℝ) :
    ∃ K : Finset ℤ, (∀ k ∈ K, M ≤ periodicDyadicScale k) ∧
      ∀ {ι : Type*} (H : ℤ → Finset ι) (ρ : ℤ → ι → PacketPoint → ℝ) (L : ℝ),
      (∀ k ∈ K, ∀ j ∈ H k, Measurable (ρ k j)) → (∀ k ∈ K, (H k).Nonempty) →
      ∃ A : ℝ, ∃ hA : 0 ≤ A, ∀ (K' : Finset ℤ), K ⊆ K' → ∀ (H' : ℤ → Finset ι),
      (∀ k ∈ K, H k ⊆ H' k) → ∀ hρ' : ∀ k ∈ K', ∀ j ∈ H' k, Measurable (ρ k j),
      ∀ (A' : ℝ) (hA' : A ≤ A'), ∀ (S : Finset ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E),
      (∀ k ∈ K', periodicDyadicBandModes k ⊆ E) → (∀ k ∈ S, k ≤ N) →
      ∀ (second : Bool) (w : ℕ → ℕ → ℕ → PacketPoint × PacketPoint × PacketPoint → ℂ),
      (∀ k l m, Measurable (w k l m)) → (∀ k l m z, ‖w k l m z‖ ≤ 1) → ∀ q ∈ Ioc r s,
      let a := periodicPairedSoftUnionMask K' H' ρ A' L
      let ha := periodicPairedSoftUnionMask_measurable K' H' ρ A' L hρ'
      let ha₁ := periodicPairedSoftUnionMask_abs_le_one K' H' ρ (L := L) (hA.trans hA')
      let G (t : ℝ) := periodicFloorHighResidualSourceTest M S N E hE₀ a ha ha₁ second w
        (velocityFourierCoeff (fun x => u (x, t))) (4 * M)
      |∫ t in r..q, (⟪G t, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re| < b := by
  classical
  obtain ⟨C, hC, W, hW, _, _, J, _, _, _, hfind⟩ :=
    hu.exists_floorHighResidual_new_input_record hν hr hrs hs hb N
  let P := ownershipRegistryInputLabels J
  let U := annularCutoffModes (4 * periodicDyadicScale (N : ℤ))
  let Uhigh := U.filter (fun n => 4 * M < frequencyMagnitude n)
  have hU₀ : (0 : WaveVector) ∉ U := zero_notMem_annularCutoffModes _
  have hUhigh₀ : (0 : WaveVector) ∉ Uhigh := fun h => hU₀ (Finset.filter_subset _ _ h)
  obtain ⟨B, hB, hNorm⟩ := exists_uniform_norm_inverseGradientPacket_cuts U hU₀ P
  let cost := C * B * Real.sqrt (J.card : ℝ) * W * (s - r)
  let δ := b / (8 * (cost + 1))
  have hcost : 0 ≤ cost := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC hB) (Real.sqrt_nonneg _)) hW.le)
    (sub_nonneg.mpr hrs.le)
  have hδ : 0 < δ := div_pos hb (mul_pos (by norm_num) (by linarith only [hcost]))
  have herror : C * B * δ * Real.sqrt (J.card : ℝ) * W * (s - r) ≤ b / 8 := by
    calc
      _ = δ * cost := by dsimp only [cost]; ring
      _ ≤ δ * (cost + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le
      _ = _ := by dsimp only [δ]; field_simp [show cost + 1 ≠ 0 by linarith only [hcost]]
  have hUhigh (n : WaveVector) (hn : n ∈ Uhigh) : 4 * M ≤ frequencyMagnitude n := (Finset.mem_filter.mp hn).2.le
  obtain ⟨K, hK, _, hRetain⟩ := exists_pairedSoftUnion_retains_separated_floor_packets Uhigh hUhigh₀ M hUhigh P
  refine ⟨K, hK, ?_⟩
  intro ι H ρ L hρ hH
  obtain ⟨A, hA, hDeficit⟩ := hRetain H ρ L hρ hH δ hδ
  refine ⟨A, hA, ?_⟩
  intro K' hKK H' hHH hρ' A' hAA S E hE₀ hEK hS second w hw hw₁ q hq a ha ha₁ G
  let D := retainedRegistryInputModes N E
  let Dₗ := D.filter (fun n => frequencyMagnitude n ≤ M)
  let Dₕ := D.filter (fun n => 4 * M < frequencyMagnitude n)
  have hDU : D ⊆ U := retainedRegistryInputModes_subset_cutoff N E hE₀
  have hDE : D ⊆ E := Finset.filter_subset _ _
  have hLow (z : OwnershipSpatialSourceIndex) (hz : z ∈ J) (i : Fin 3) :
      ‖periodicSolenoidalSectionSignal E hE₀ (ownershipInverseGradientPacket Dₗ (if second then z.1 else z.2)) i‖ ≤ B := by
    apply hNorm E hE₀ Dₗ ((Finset.filter_subset _ _).trans hDU) ((Finset.filter_subset _ _).trans hDE) _ _ i
    cases second
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hz)
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hz)
  have hDₕ : Dₕ ⊆ Uhigh := fun n hn => Finset.mem_filter.mpr ⟨hDU (Finset.mem_filter.mp hn).1, (Finset.mem_filter.mp hn).2⟩
  have hHigh (j : OwnershipInputPacketIndex) (hj : j ∈ P) :
      16 * (∑ i : Fin 3, ∫ x, (1 - a x) ^ 2 * ‖periodicDyadicGaussianIsometry
        (periodicSolenoidalSectionSignal E hE₀ (ownershipInverseGradientPacket Dₕ j) i) x‖ ^ 2
        ∂periodicMultiscaleMeasure) ≤ δ ^ 2 :=
    hDeficit K' hKK H' hHH hρ' A' hAA E hE₀ Dₕ hDₕ ((Finset.filter_subset _ _).trans hDE) j hj
  by_contra! hcharge
  obtain ⟨Q, hQ, hne, hnew, _⟩ := hfind M (4 * M) K' S E hE₀ hEK hS a ha ha₁
    (fun k hk z => by simp only [a, periodicPairedSoftUnionMask, periodicSoftUnionMask, if_neg hk])
    second w hw hw₁ P B δ hB hδ.le hLow hHigh herror hq le_rfl hcharge
  obtain ⟨j, hj⟩ := hne
  exact (hnew j hj).1 (hQ hj)

set_option maxHeartbeats 1350000 in
/-- A single saturated hull controls the complete floor remainder on
    every far-output selector, uniformly over partial intervals and
    further insertions into the hull. -/
theorem SolvesOn.exists_pairedSoftUnion_far_output_remainder_work_lt {T ν r s b : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (hr : 0 ≤ r) (hrs : r < s) (hs : s < T) (hb : 0 < b) (N : ℕ) (M : ℝ) (hM : 0 ≤ M) :
    ∃ K : Finset ℤ, (∀ k ∈ K, M ≤ periodicDyadicScale k) ∧
      ∀ {ι : Type*} (H : ℤ → Finset ι) (ρ : ℤ → ι → PacketPoint → ℝ) (L : ℝ),
      (∀ k ∈ K, ∀ j ∈ H k, Measurable (ρ k j)) → (∀ k ∈ K, (H k).Nonempty) →
      ∃ A : ℝ, ∃ hA : 0 ≤ A, ∀ (K' : Finset ℤ), K ⊆ K' → ∀ (H' : ℤ → Finset ι),
      (∀ k ∈ K, H k ⊆ H' k) → ∀ hρ' : ∀ k ∈ K', ∀ j ∈ H' k, Measurable (ρ k j),
      ∀ (A' : ℝ) (hA' : A ≤ A'), ∀ (S : Finset ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E),
      (∀ k ∈ K', periodicDyadicBandModes k ⊆ E) → (∀ k ∈ S, k ≤ N) →
      ∀ (core : Set Phase), MeasurableSet core →
      ∀ (w : ℕ → ℕ → ℕ → PacketPoint × PacketPoint × PacketPoint → ℂ),
      (∀ k l m, Measurable (w k l m)) → (∀ k l m z, ‖w k l m z‖ ≤ 1) →
      (∀ k ∈ S, ∀ l ∈ S, ∀ m ∈ S, (2 : ℝ) ^ m < 64 * M → ∀ z, w k l m z = 0) → ∀ q ∈ Ioc r s,
      let a := periodicPairedSoftUnionMask K' H' ρ A' L
      let ha := periodicPairedSoftUnionMask_measurable K' H' ρ A' L hρ'
      let ha₁ := periodicPairedSoftUnionMask_abs_le_one K' H' ρ (L := L) (hA.trans hA')
      let G (t : ℝ) := periodicFloorRemainderSourceTest M S N E hE₀ a ha ha₁ core w
        (velocityFourierCoeff (fun x => u (x, t)))
      |∫ t in r..q, (⟪G t, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re| < b := by
  obtain ⟨K, hK, hsmall⟩ := hu.exists_pairedSoftUnion_separated_floor_work_lt hν hr hrs hs (half_pos hb) N M
  refine ⟨K, hK, ?_⟩
  intro ι H ρ L hρ hH
  obtain ⟨A, hA, hcontrol⟩ := hsmall H ρ L hρ hH
  refine ⟨A, hA, ?_⟩
  intro K' hKK H' hHH hρ' A' hAA S E hE₀ hEK hS core hcore w hw hw₁ hfar q hq a ha ha₁ G
  let w₁ (k l m : ℕ) := ({z : PacketPoint × PacketPoint × PacketPoint | ((l : ℤ), z.2.1) ∈ core}ᶜ).indicator (w k l m)
  let w₀ (k l m : ℕ) := ({z : PacketPoint × PacketPoint × PacketPoint | ((k : ℤ), z.1) ∈ core}ᶜ).indicator (w k l m)
  have hw₁m (k l m : ℕ) : Measurable (w₁ k l m) :=
    (hw k l m).indicator (hcore.preimage (measurable_const.prodMk (measurable_fst.comp measurable_snd))).compl
  have hw₀m (k l m : ℕ) : Measurable (w₀ k l m) :=
    (hw k l m).indicator (hcore.preimage (measurable_const.prodMk measurable_fst)).compl
  have hnorm (U : Set (PacketPoint × PacketPoint × PacketPoint)) (k l m : ℕ)
      (z : PacketPoint × PacketPoint × PacketPoint) : ‖U.indicator (w k l m) z‖ ≤ 1 := by
    classical
    rw [Set.indicator_apply]
    split <;> simp [hw₁]
  have hw₁b (k l m : ℕ) (z : PacketPoint × PacketPoint × PacketPoint) : ‖w₁ k l m z‖ ≤ 1 :=
    hnorm _ k l m z
  have hw₀b (k l m : ℕ) (z : PacketPoint × PacketPoint × PacketPoint) : ‖w₀ k l m z‖ ≤ 1 :=
    hnorm _ k l m z
  let F := normalizedFourierSourceAt hu zero_lt_one 0
  let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
  let f₁ (t : ℝ) := (⟪periodicFloorHighResidualSourceTest M S N E hE₀ a ha ha₁ true w₁ (c t) (4 * M), F t⟫_ℂ).re
  let f₀ (t : ℝ) := (⟪periodicFloorHighResidualSourceTest M S N E hE₀ a ha ha₁ false w₀ (c t) (4 * M), F t⟫_ℂ).re
  have h₁ : |∫ t in r..q, f₁ t| < b / 2 :=
    hcontrol K' hKK H' hHH hρ' A' hAA S E hE₀ hEK hS true w₁ hw₁m hw₁b q hq
  have h₀ : |∫ t in r..q, f₀ t| < b / 2 :=
    hcontrol K' hKK H' hHH hρ' A' hAA S E hE₀ hEK hS false w₀ hw₀m hw₀b q hq
  have hc (n : WaveVector) := hu.continuousOn_velocityFourierCoeff hs n
  have hF := hu.continuousOn_physicalPeriodicSource hs
  have hcont₁ : ContinuousOn f₁ (Icc 0 s) := Complex.continuous_re.comp_continuousOn
    ((continuousOn_periodicFloorHighResidualSourceTest M S N E hE₀ a ha ha₁ true w₁ hw₁m hw₁b c hc (4 * M)).inner hF)
  have hcont₀ : ContinuousOn f₀ (Icc 0 s) := Complex.continuous_re.comp_continuousOn
    ((continuousOn_periodicFloorHighResidualSourceTest M S N E hE₀ a ha ha₁ false w₀ hw₀m hw₀b c hc (4 * M)).inner hF)
  have hsub : Icc r q ⊆ Icc 0 s := fun _ ht => ⟨hr.trans ht.1, ht.2.trans hq.2⟩
  have hI₁ := (hcont₁.mono hsub).intervalIntegrable_of_Icc (μ := volume) hq.1.le
  have hI₀ := (hcont₀.mono hsub).intervalIntegrable_of_Icc (μ := volume) hq.1.le
  have haK (k : ℤ) (hk : k ∉ K') (z : PacketPoint) : a (k, z) = 0 := by
    simp only [a, periodicPairedSoftUnionMask, periodicSoftUnionMask, if_neg hk]
  have heq : (∫ t in r..q, (⟪G t, F t⟫_ℂ).re) = (∫ t in r..q, f₁ t) + ∫ t in r..q, f₀ t := by
    rw [← intervalIntegral.integral_add hI₁ hI₀]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hq.1.le] at ht
    have he := hu.floorRemainderSourceTest_pairing_eq_separated_of_far_output
      ⟨hr.trans ht.1, (ht.2.trans hq.2).trans_lt hs⟩ hM K' S N E hE₀ a ha ha₁ haK
      core hcore w hw hw₁ hfar
    exact congrArg Complex.re he
  rw [heq]
  exact (abs_add_le _ _).trans_lt ((add_lt_add h₁ h₀).trans_eq (by ring))

end NavierStokes
