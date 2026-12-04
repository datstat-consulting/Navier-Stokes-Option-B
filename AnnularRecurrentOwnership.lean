import AnnularRecurrentRegistry
import OwnershipVelocityParent

/-!
# Ownership of recurrent transition sources

The transposed cell test acts on the physical two-input source. Its finite
Fourier support determines which input packet bands can carry its charge.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

local notation "CellLabel" => Bool × (WaveVector × WaveVector × WaveVector)

private noncomputable def annularTransitionKernel (K : Finset ℤ) (cutoff L : ℝ) (u : Velocity)
    (S : Finset ℕ) (j : CellLabel) (t : ℝ) : PeriodicSourceIndex → ℂ :=
  let D := annularCutoffModes cutoff
  let hD₀ := zero_notMem_annularCutoffModes cutoff
  let a := annularVisitSoftUnionMask K
  let ha := annularVisitSoftUnionMask_measurable K
  let ha₁ := annularVisitSoftUnionMask_abs_le_one K
  let v := periodicLerayLocalizedSectionSignal D hD₀ a ha ha₁ (annularCutoffVelocityModes cutoff u t)
  periodicMixedSourceKernel S D hD₀ a ha ha₁ v j.1
    (fun a b c => (annularTransitionCell L j a b c).indicator (fun _ => 1))

/-- Two independent nonzero inputs from the physical cutoff. -/
noncomputable def annularCutoffInputPairs (cutoff : ℝ) : Finset PeriodicSourceIndex :=
  let D := (annularCutoffModes cutoff).product (Finset.univ : Finset (Fin 3))
  D.product D

theorem mem_annularCutoffInputPairs {cutoff : ℝ} {z : PeriodicSourceIndex} :
    z ∈ annularCutoffInputPairs cutoff ↔
      z.1.1 ∈ annularCutoffModes cutoff ∧ z.2.1 ∈ annularCutoffModes cutoff := by
  simp [annularCutoffInputPairs]

private noncomputable def physicalFiniteSourceWeight (H : PeriodicSourceIndex → ℂ)
    (z : PeriodicSourceIndex) : ℂ :=
  (starRingEnd ℂ) (H z) / ((frequencyMagnitude z.1.1 : ℂ) * (frequencyMagnitude z.2.1 : ℂ))

/-- On the physical counting lattice the finite source test is the synthesis
    of its inverse-gradient-weighted Fourier kernel. -/
theorem finitePeriodicSourceTest_one_eq_sum (J : Finset PeriodicSourceIndex)
    (H : PeriodicSourceIndex → ℂ) :
    (finitePeriodicSourceTest 1 J H : PhysicalPeriodicSource) =
      ∑ z ∈ J, physicalFiniteSourceWeight H z • physicalPeriodicSourceBasis z := by
  classical
  let weight := physicalFiniteSourceWeight H
  let ψ := (↑J : Set PeriodicSourceIndex).indicator weight
  let μ := (normalizedFrequencyMeasure (1 : ℝ)).prod (normalizedFrequencyMeasure 1)
  have hψ : (finitePeriodicSourceTest 1 J H : PeriodicSourceIndex → ℂ) =ᶠ[ae μ] ψ := by
    unfold finitePeriodicSourceTest
    have heq : (fun z : PeriodicSourceIndex => (1 : ℂ) ^ 4 * (starRingEnd ℂ) (H z) /
        ((frequencyMagnitude z.1.1 : ℂ) * (frequencyMagnitude z.2.1 : ℂ))) = weight := by
      funext z
      simp [weight, physicalFiniteSourceWeight]
    change _ =ᶠ[ae μ] ψ
    rw [show ψ = (↑J : Set PeriodicSourceIndex).indicator (fun z : PeriodicSourceIndex =>
      (1 : ℂ) ^ 4 * (starRingEnd ℂ) (H z) /
        ((frequencyMagnitude z.1.1 : ℂ) * (frequencyMagnitude z.2.1 : ℂ))) from
      congrArg (fun f : PeriodicSourceIndex → ℂ => (↑J : Set PeriodicSourceIndex).indicator f) heq.symm]
    exact MemLp.coeFn_toLp _
  have hsum (z : PeriodicSourceIndex) :
      (↑(∑ i ∈ J, weight i • physicalPeriodicSourceBasis i : PhysicalPeriodicSource) :
        PeriodicSourceIndex → ℂ) z = ψ z := by
    rw [← physicalPeriodicSourceBasis_repr, map_sum, lp.coeFn_sum, Finset.sum_apply]
    simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, HilbertBasis.repr_self]
    dsimp only [ψ]
    by_cases hz : z ∈ J
    · rw [Finset.sum_eq_single_of_mem z hz, Set.indicator_of_mem hz]
      · simp
      · intro i _ hi
        simp [hi.symm]
    · rw [Set.indicator_of_notMem hz]
      apply Finset.sum_eq_zero
      intro i hi
      simp [show z ≠ i from fun he => hz (he.symm ▸ hi)]
  exact Lp.ext (hψ.mono fun z hz => hz.trans (hsum z).symm)

theorem continuousOn_finitePeriodicSourceTest_one {I : Set ℝ} (J : Finset PeriodicSourceIndex)
    (H : ℝ → PeriodicSourceIndex → ℂ) (hH : ∀ z ∈ J, ContinuousOn (fun t => H t z) I) :
    ContinuousOn (fun t => finitePeriodicSourceTest 1 J (H t)) I := by
  simp_rw [finitePeriodicSourceTest_one_eq_sum]
  apply continuousOn_finset_sum
  intro z hz
  exact ((Complex.conjCLE.continuous.comp_continuousOn (hH z hz)).div_const _).smul continuousOn_const

theorem finitePeriodicSourceTest_one_repr_eq_zero_of_notMem (J : Finset PeriodicSourceIndex)
    (H : PeriodicSourceIndex → ℂ) (z : PeriodicSourceIndex) (hz : z ∉ J) :
    physicalPeriodicSourceBasis.repr (finitePeriodicSourceTest 1 J H) z = 0 := by
  classical
  rw [finitePeriodicSourceTest_one_eq_sum, map_sum, lp.coeFn_sum, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i hi
  simp [HilbertBasis.repr_self, lp.coeFn_single, show z ≠ i from fun h => hz (h.symm ▸ hi)]

private theorem SolvesOn.continuousOn_annularTransitionSourceTest {T ν r s cutoff L : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hr : 0 ≤ r) (hs : s < T) (K : Finset ℤ) (S : Finset ℕ) (j : CellLabel) :
    ContinuousOn (fun t => annularTransitionSourceTest K cutoff 1 L u S j t) (Icc r s) := by
  let D := annularCutoffModes cutoff
  let hD₀ := zero_notMem_annularCutoffModes cutoff
  let a := annularVisitSoftUnionMask K
  let ha := annularVisitSoftUnionMask_measurable K
  let ha₁ := annularVisitSoftUnionMask_abs_le_one K
  let c := annularCutoffVelocityModes cutoff u
  let v (t : ℝ) := periodicLerayLocalizedSectionSignal D hD₀ a ha ha₁ (c t)
  have hc (n : WaveVector) : ContinuousOn (fun t => c t n) (Icc r s) := by
    by_cases hn : n ∈ D
    · have heq (t : ℝ) : c t n = velocityFourierCoeff (fun x => u (x, t)) n := if_pos hn
      simp_rw [heq]
      exact (hu.continuousOn_velocityFourierCoeff hs n).mono (Icc_subset_Icc_left hr)
    · have heq (t : ℝ) : c t n = 0 := if_neg hn
      simp_rw [heq]
      exact continuousOn_const
  have hv (i : Fin 3) : ContinuousOn (fun t => v t i) (Icc r s) :=
    continuousOn_periodicLerayLocalizedSectionSignal D hD₀ a ha ha₁ c hc i
  have hkernel (z : PeriodicSourceIndex) :
      ContinuousOn (fun t => annularTransitionKernel K cutoff L u S j t z) (Icc r s) := by
    unfold annularTransitionKernel periodicMixedSourceKernel
    apply continuousOn_periodicDyadicConvectionAnalysisSum
    · intro i k
      fin_cases i
      · exact continuousOn_const
      · exact continuousOn_const
      · exact hv k
    · exact fun a b c => measurable_const.indicator (measurableSet_annularTransitionCell L j a b c)
    · intro a b c x
      classical
      rw [Set.indicator_apply]
      split <;> simp
  exact continuousOn_finitePeriodicSourceTest_one (annularCutoffInputPairs cutoff)
    (annularTransitionKernel K cutoff L u S j) (fun z _ => hkernel z)

private theorem exists_finite_supported_frame_charge {H Γ : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (V : H →ₗᵢ[ℂ] lp (fun _ : Γ => ℂ) 2) (F G : H)
    (P : Set Γ) (hP : ∀ j ∉ P, V G j = 0) (hcharge : 0 < ‖⟪G, F⟫_ℂ‖) :
    ∃ J : Finset Γ, (↑J : Set Γ) ⊆ P ∧
      ‖⟪G, F⟫_ℂ‖ ^ 2 / 2 ≤ ‖G‖ ^ 2 * ∑ j ∈ J, ‖V F j‖ ^ 2 := by
  classical
  let g := V G
  let f := V F
  let w (j : Γ) := if j ∈ P then ‖G‖ ^ 2 * ‖f j‖ ^ 2 else 0
  have hg : HasSum (fun j => ‖g j‖ ^ 2) (‖G‖ ^ 2) := by
    have hs : Summable (fun j => ‖g j‖ ^ 2) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp g)
    convert hs.hasSum using 1
    simpa only [g, ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometry.norm_map] using
      (lp.norm_rpow_eq_tsum (by norm_num) g)
  have hf : Summable (fun j => ‖f j‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp f)
  have hw₀ (j : Γ) : 0 ≤ w j := by
    dsimp only [w]
    split <;> positivity
  have hwle (j : Γ) : w j ≤ ‖G‖ ^ 2 * ‖f j‖ ^ 2 := by
    dsimp only [w]
    split
    · exact le_rfl
    · positivity
  have hw : Summable w := (hf.mul_left (‖G‖ ^ 2)).of_nonneg_of_le hw₀ hwle
  have hsum (J : Finset Γ) : ‖G‖ ^ 2 * (∑ j ∈ J.filter (· ∈ P), ‖f j‖ ^ 2) = ∑ j ∈ J, w j := by
    simp only [Finset.mul_sum, Finset.sum_filter, w, mul_ite, mul_zero]
  have hfin (J : Finset Γ) : ‖∑ j ∈ J, ⟪g j, f j⟫_ℂ‖ ^ 2 ≤ ∑ j ∈ J, w j := by
    let K := J.filter (· ∈ P)
    have hfg : (∑ j ∈ K, ⟪g j, f j⟫_ℂ) = ∑ j ∈ J, ⟪g j, f j⟫_ℂ := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j hj hjK
      have hz := hP j (fun hp => hjK (Finset.mem_filter.mpr ⟨hj, hp⟩))
      change g j = 0 at hz
      rw [hz, inner_zero_left]
    rw [← hfg]
    calc
      _ ≤ (∑ j ∈ K, ‖g j‖ * ‖f j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ => norm_inner_le_norm _ _)) 2
      _ ≤ (∑ j ∈ K, ‖g j‖ ^ 2) * ∑ j ∈ K, ‖f j‖ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq K (fun j => ‖g j‖) (fun j => ‖f j‖)
      _ ≤ ‖G‖ ^ 2 * ∑ j ∈ K, ‖f j‖ ^ 2 :=
        mul_le_mul_of_nonneg_right ((hg.summable.sum_le_tsum K (fun _ _ => sq_nonneg _)).trans_eq hg.tsum_eq)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = _ := hsum J
  have hpair : HasSum (fun j => ⟪g j, f j⟫_ℂ) ⟪G, F⟫_ℂ := by
    rw [← V.inner_map_map G F, lp.inner_eq_tsum]
    exact (lp.summable_inner g f).hasSum
  have hlim₀ : Tendsto (fun J : Finset Γ => ‖∑ j ∈ J, ⟪g j, f j⟫_ℂ‖ ^ 2)
      atTop (𝓝 (‖⟪G, F⟫_ℂ‖ ^ 2)) := hpair.norm.pow 2
  have htotal : ‖⟪G, F⟫_ℂ‖ ^ 2 ≤ ∑' j, w j :=
    le_of_tendsto_of_tendsto hlim₀ hw.hasSum (Eventually.of_forall hfin)
  have hlt := (half_lt_self (sq_pos_of_pos hcharge)).trans_le htotal
  obtain ⟨J, hJ⟩ := ((tendsto_order.mp hw.hasSum).1 _ hlt).exists
  refine ⟨J.filter (· ∈ P), fun j hj => (Finset.mem_filter.mp hj).2, ?_⟩
  exact hJ.le.trans_eq (hsum J).symm

private theorem SolvesOn.inner_annularTransitionSourceTest_one {T ν t : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (ht : t ∈ Ico 0 T) (K : Finset ℤ) (cutoff L : ℝ) (S : Finset ℕ) (j : CellLabel) :
    ⟪annularTransitionSourceTest K cutoff 1 L u S j t, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ =
      periodicDyadicConvectionAnalysisSum S (annularMixedCutoffSignals K cutoff u t j.1)
        (fun a b c => (annularTransitionCell L j a b c).indicator (fun _ => 1)) := by
  have hclock : physicalTime 1 0 t = t := by simp [physicalTime]
  have ht' : physicalTime 1 0 t ∈ Ico 0 T := by rwa [hclock]
  have hw := hu.smoothPeriodicSolenoidal_slice ht
  rw [normalizedFourierSourceAt, dif_pos ht']
  have h := periodicMixedConvectionAnalysisSum_eq_inner_finiteSourceTest hw.1 hw.2.1 zero_lt_one S
    (annularCutoffModes cutoff) (zero_notMem_annularCutoffModes cutoff) (annularVisitSoftUnionMask K)
    (annularVisitSoftUnionMask_measurable K) (annularVisitSoftUnionMask_abs_le_one K) j.1
    (fun a b c => (annularTransitionCell L j a b c).indicator (fun _ => 1))
    (fun a b c => measurable_const.indicator (measurableSet_annularTransitionCell L j a b c))
    (fun a b c z => by
      classical
      change ‖(annularTransitionCell L j a b c).indicator (fun _ => (1 : ℂ)) z‖ ≤ 1
      rw [Set.indicator_apply]
      split <;> simp)
  simpa only [hclock] using h.symm

theorem norm_toLp_annularSource_le {r s M : ℝ} (hrs : r < s) (hM : 0 ≤ M)
    {g : ℝ → PhysicalPeriodicSource} (hg : MemLp g 2 (ownershipTimeMeasure r s))
    (hbound : ∀ᵐ t ∂ownershipTimeMeasure r s, ‖g t‖ ≤ M) :
    ‖hg.toLp g‖ ≤ M * Real.sqrt (s - r) := by
  let μ := ownershipTimeMeasure r s
  have hμ : μ univ = ENNReal.ofReal (s - r) := by
    dsimp only [μ, ownershipTimeMeasure]
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
  have hμ₀ : μ ≠ 0 := by
    intro hz
    have hzero : (0 : Measure ℝ) univ = 0 := by simp
    rw [hz, hzero] at hμ
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hrs)).ne' hμ.symm
  letI : IsFiniteMeasure μ := ⟨by rw [hμ]; exact ENNReal.ofReal_lt_top⟩
  have hm : MemLp (fun _ : ℝ => M) 2 μ := memLp_const M
  have hconst : ‖hm.toLp (fun _ => M)‖ = M * Real.sqrt (s - r) := by
    rw [Lp.norm_toLp, eLpNorm_const _ (by norm_num) hμ₀, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, hμ,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hrs.le), ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow,
      ← ofReal_norm_eq_enorm, ENNReal.toReal_ofReal (norm_nonneg _), Real.norm_of_nonneg hM]
  rw [← hconst]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hbound, hg.coeFn_toLp, hm.coeFn_toLp] with t ht hg' hm'
  rwa [hg', hm', Real.norm_of_nonneg hM]

private theorem inner_physicalSourcePacketAtom_basis_eq_zero_of_disjoint
    (z : OwnershipSpatialSourceIndex) (i : PeriodicSourceIndex)
    (hdis : ¬(i.1.1 ∈ ownershipInputPacketModes z.1 ∧ i.2.1 ∈ ownershipInputPacketModes z.2)) :
    ⟪physicalSourcePacketAtom z, physicalPeriodicSourceBasis i⟫_ℂ = 0 := by
  rw [← inner_conj_symm, ← HilbertBasis.repr_apply_apply,
    physicalPeriodicSourceBasis_repr, physicalSourcePacketAtom_fourier]
  by_cases h₁ : i.1.1 ∈ ownershipInputPacketModes z.1
  · have h₂ : i.2.1 ∉ ownershipInputPacketModes z.2 := fun h => hdis ⟨h₁, h⟩
    rw [ownershipInputPacketFourier_eq_zero_of_notMem z.2 i.2.1 i.2.2 h₂, mul_zero, map_zero]
  · rw [ownershipInputPacketFourier_eq_zero_of_notMem z.1 i.1.1 i.1.2 h₁, zero_mul, map_zero]

/-- A packet pairs with a finite source only where both input modes
    occur in its packet bands and the source kernel can be nonzero. -/
theorem inner_physicalSourcePacketAtom_finitePeriodicSourceTest_eq_zero_of_no_pair
    (J : Finset PeriodicSourceIndex) (H : PeriodicSourceIndex → ℂ) (z : OwnershipSpatialSourceIndex)
    (hzero : ∀ i ∈ J, i.1.1 ∈ ownershipInputPacketModes z.1 → i.2.1 ∈ ownershipInputPacketModes z.2 → H i = 0) :
    ⟪physicalSourcePacketAtom z, finitePeriodicSourceTest 1 J H⟫_ℂ = 0 := by
  classical
  rw [finitePeriodicSourceTest_one_eq_sum, inner_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  by_cases h : i.1.1 ∈ ownershipInputPacketModes z.1 ∧ i.2.1 ∈ ownershipInputPacketModes z.2
  · simp [physicalFiniteSourceWeight, hzero i hi h.1 h.2]
  · rw [inner_smul_right, inner_physicalSourcePacketAtom_basis_eq_zero_of_disjoint z i h, mul_zero]

theorem inner_physicalSourcePacketAtom_finitePeriodicSourceTest_eq_zero_of_disjoint
    (D : Finset WaveVector) (J : Finset PeriodicSourceIndex)
    (hJ : ∀ i ∈ J, i.1.1 ∈ D ∧ i.2.1 ∈ D) (H : PeriodicSourceIndex → ℂ)
    (z : OwnershipSpatialSourceIndex)
    (hdis : ¬((ownershipInputPacketModes z.1 ∩ D).Nonempty ∧
      (ownershipInputPacketModes z.2 ∩ D).Nonempty)) :
    ⟪physicalSourcePacketAtom z, finitePeriodicSourceTest 1 J H⟫_ℂ = 0 := by
  refine inner_physicalSourcePacketAtom_finitePeriodicSourceTest_eq_zero_of_no_pair J H z ?_
  intro i hi h₀ h₁
  exact (hdis ⟨⟨i.1.1, Finset.mem_inter.mpr ⟨h₀, (hJ i hi).1⟩⟩,
    ⟨i.2.1, Finset.mem_inter.mpr ⟨h₁, (hJ i hi).2⟩⟩⟩).elim

/-- An ownership packet must meet the Fourier support in each input slot
    to pair with a finite source test. -/
theorem inner_physicalSourcePacketAtom_eq_zero_of_disjoint_input_support
    (D₀ D₁ : Finset WaveVector) (J : Finset PeriodicSourceIndex)
    (hJ : ∀ i ∈ J, i.1.1 ∈ D₀ ∧ i.2.1 ∈ D₁) (G : PhysicalPeriodicSource)
    (hG : ∀ i ∉ J, physicalPeriodicSourceBasis.repr G i = 0) (z : OwnershipSpatialSourceIndex)
    (hdis : ¬((ownershipInputPacketModes z.1 ∩ D₀).Nonempty ∧ (ownershipInputPacketModes z.2 ∩ D₁).Nonempty)) :
    ⟪physicalSourcePacketAtom z, G⟫_ℂ = 0 := by
  classical
  have hsum : (∑ i ∈ J, physicalPeriodicSourceBasis.repr G i • physicalPeriodicSourceBasis i) = G := by
    calc
      _ = ∑' i, physicalPeriodicSourceBasis.repr G i • physicalPeriodicSourceBasis i := by
        symm
        apply tsum_eq_sum
        intro i hi
        rw [hG i hi, zero_smul]
      _ = G := (physicalPeriodicSourceBasis.hasSum_repr G).tsum_eq
  conv_lhs => rw [← hsum]
  rw [inner_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hp : ¬(i.1.1 ∈ ownershipInputPacketModes z.1 ∧ i.2.1 ∈ ownershipInputPacketModes z.2) :=
    fun h => hdis ⟨⟨i.1.1, Finset.mem_inter.mpr ⟨h.1, (hJ i hi).1⟩⟩,
      ⟨i.2.1, Finset.mem_inter.mpr ⟨h.2, (hJ i hi).2⟩⟩⟩
  rw [inner_smul_right, inner_physicalSourcePacketAtom_basis_eq_zero_of_disjoint z i hp, mul_zero]

theorem inner_physicalSourcePacketAtom_eq_zero_of_disjoint_support
    (D : Finset WaveVector) (J : Finset PeriodicSourceIndex)
    (hJ : ∀ i ∈ J, i.1.1 ∈ D ∧ i.2.1 ∈ D) (G : PhysicalPeriodicSource)
    (hG : ∀ i ∉ J, physicalPeriodicSourceBasis.repr G i = 0) (z : OwnershipSpatialSourceIndex)
    (hdis : ¬((ownershipInputPacketModes z.1 ∩ D).Nonempty ∧ (ownershipInputPacketModes z.2 ∩ D).Nonempty)) :
    ⟪physicalSourcePacketAtom z, G⟫_ℂ = 0 :=
  inner_physicalSourcePacketAtom_eq_zero_of_disjoint_input_support D D J hJ G hG z hdis

private theorem inner_annularTransitionSourceTest_eq_zero_of_disjoint {cutoff : ℝ}
    (K : Finset ℤ) (L : ℝ) (u : Velocity) (S : Finset ℕ) (j : CellLabel) (t : ℝ)
    (z : OwnershipSpatialSourceIndex)
    (hdis : ¬((ownershipInputPacketModes z.1 ∩ annularCutoffModes cutoff).Nonempty ∧
      (ownershipInputPacketModes z.2 ∩ annularCutoffModes cutoff).Nonempty)) :
    ⟪physicalSourcePacketAtom z, annularTransitionSourceTest K cutoff 1 L u S j t⟫_ℂ = 0 :=
  inner_physicalSourcePacketAtom_finitePeriodicSourceTest_eq_zero_of_disjoint
    (annularCutoffModes cutoff) (annularCutoffInputPairs cutoff)
    (fun _ hi => mem_annularCutoffInputPairs.mp hi) (annularTransitionKernel K cutoff L u S j t) z hdis

/-- A physical source test supported on two cutoff inputs retains a finite
    part of its charge on the corresponding ownership packet bands. -/
theorem SolvesOn.exists_spatially_supported_ownership_packet_charge {T ν r s b M : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hr : 0 ≤ r) (hrs : r < s) (hs : s < T) (hb : 0 < b)
    (admissible : OwnershipSpatialSourceIndex → Prop) (g : ℝ → PhysicalPeriodicSource)
    (hg : MemLp g 2 (ownershipTimeMeasure r s))
    (hbound : ‖hg.toLp g‖ ≤ M)
    (hspan : ∀ t ∈ Ioc r s, ∀ z : OwnershipSpatialSourceIndex,
      ¬admissible z → ⟪physicalSourcePacketAtom z, g t⟫_ℂ = 0)
    (hcharge : b ≤ ‖∫ t in Ioc r s, ⟪g t, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖) :
    ∃ P : Finset OwnershipInteractionPacketIndex,
      (∀ z ∈ P, admissible z.2) ∧
        b ^ 2 / 2 ≤ M ^ 2 *
          ∑ z ∈ P, ‖∫ t in Ioc r s, ⟪ownershipInteractionPacketAtom (r := r) (s := s) z t,
            normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2 := by
  classical
  let I := Ioc r s
  let μ := ownershipTimeMeasure r s
  let F := normalizedFourierSourceAt hu zero_lt_one 0
  let hF := hu.memLp_physicalPeriodicSource hr hs
  let F₂ := hF.toLp F
  let G := hg.toLp g
  let V := ownershipInteractionPacketAnalysis hrs
  let A : Set OwnershipInteractionPacketIndex := {z | admissible z.2}
  have hG (z : OwnershipInteractionPacketIndex) (hz : z ∉ A) : V G z = 0 := by
    rw [ownershipInteractionPacketAnalysis_apply hrs, L2.inner_def]
    refine (integral_congr_ae ?_).trans (show (∫ _ : ℝ, (0 : ℂ) ∂μ) = 0 by simp)
    filter_upwards [hg.coeFn_toLp, ownershipInteractionPacketAtom_ae (r := r) (s := s) z,
      ae_restrict_mem (show MeasurableSet I from measurableSet_Ioc)] with t hgt hat ht
    rw [hat, show G t = g t from hgt, inner_smul_left, hspan t ht z.2 hz, mul_zero]
  have hpair : ⟪G, F₂⟫_ℂ = ∫ t in I, ⟪g t, F t⟫_ℂ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp, hF.coeFn_toLp] with t hgt hft
    rw [show G t = g t from hgt, show F₂ t = F t from hft]
  have hforce := hcharge.trans_eq (congrArg norm hpair.symm)
  obtain ⟨P, hP, hmass⟩ := exists_finite_supported_frame_charge V F₂ G A hG (hb.trans_le hforce)
  refine ⟨P, fun z hz => hP hz, ?_⟩
  have hatom (z : OwnershipInteractionPacketIndex) :
      V F₂ z = ∫ t in I, ⟪ownershipInteractionPacketAtom (r := r) (s := s) z t, F t⟫_ℂ := by
    rw [ownershipInteractionPacketAnalysis_apply hrs, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hF.coeFn_toLp] with t hft
    rw [show F₂ t = F t from hft]
  change b ^ 2 / 2 ≤ M ^ 2 * ∑ z ∈ P, ‖∫ t in I, ⟪ownershipInteractionPacketAtom (r := r) (s := s) z t, F t⟫_ℂ‖ ^ 2
  simp_rw [← hatom]
  exact ((div_le_div_of_nonneg_right (pow_le_pow_left₀ hb.le hforce 2) (by norm_num)).trans hmass).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hbound 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem SolvesOn.exists_band_supported_ownership_packet_charge {T ν r s b M : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hr : 0 ≤ r) (hrs : r < s) (hs : s < T) (hb : 0 < b)
    (D : Finset WaveVector) (g : ℝ → PhysicalPeriodicSource) (hg : MemLp g 2 (ownershipTimeMeasure r s))
    (hbound : ‖hg.toLp g‖ ≤ M)
    (hspan : ∀ t ∈ Ioc r s, ∀ z : OwnershipSpatialSourceIndex,
      ¬((ownershipInputPacketModes z.1 ∩ D).Nonempty ∧ (ownershipInputPacketModes z.2 ∩ D).Nonempty) →
        ⟪physicalSourcePacketAtom z, g t⟫_ℂ = 0)
    (hcharge : b ≤ ‖∫ t in Ioc r s, ⟪g t, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖) :
    ∃ P : Finset OwnershipInteractionPacketIndex,
      (∀ z ∈ P, (ownershipInputPacketModes z.2.1 ∩ D).Nonempty ∧ (ownershipInputPacketModes z.2.2 ∩ D).Nonempty) ∧
        b ^ 2 / 2 ≤ M ^ 2 *
          ∑ z ∈ P, ‖∫ t in Ioc r s, ⟪ownershipInteractionPacketAtom (r := r) (s := s) z t,
            normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2 :=
  hu.exists_spatially_supported_ownership_packet_charge hr hrs hs hb
    (fun z => (ownershipInputPacketModes z.1 ∩ D).Nonempty ∧ (ownershipInputPacketModes z.2 ∩ D).Nonempty)
    g hg hbound hspan hcharge

/-- A spatial registry extracts a prescribed Fourier source charge on
    its assigned labels, subject to the test's packet support. -/
def SolvesOn.HasSpatialChargeRegistry {T ν : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (a t charge bound : ℝ) (pairs : Finset PeriodicSourceIndex) (labels : Set OwnershipSpatialSourceIndex) : Prop :=
  let F := normalizedFourierSourceAt hu zero_lt_one 0
  ∀ (g : ℝ → PhysicalPeriodicSource) (hg : MemLp g 2 (ownershipTimeMeasure a t)),
    ‖hg.toLp g‖ ≤ bound →
    (∀ᵐ q ∂ownershipTimeMeasure a t, ∀ i ∉ pairs, physicalPeriodicSourceBasis.repr (g q) i = 0) →
    ∀ admissible : OwnershipSpatialSourceIndex → Prop,
    (∀ q ∈ Ioc a t, ∀ z, ¬admissible z → ⟪physicalSourcePacketAtom z, g q⟫_ℂ = 0) →
    charge ≤ ‖∫ q in Ioc a t, ⟪g q, F q⟫_ℂ‖ →
    ∃ Q : Finset OwnershipInteractionPacketIndex,
      (∀ z ∈ Q, z.2 ∈ labels ∧ admissible z.2) ∧
      (charge / (2 * bound)) ^ 2 ≤
        ∑ z ∈ Q, ‖∫ q in Ioc a t, ⟪ownershipInteractionPacketAtom (r := a) (s := t) z q, F q⟫_ℂ‖ ^ 2

theorem SolvesOn.hasSpatialChargeRegistry_univ {T ν a t charge bound : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (ha : 0 ≤ a) (hat : a < t) (ht : t < T) (hcharge : 0 < charge) (hbound : 0 < bound)
    (pairs : Finset PeriodicSourceIndex) :
    hu.HasSpatialChargeRegistry a t charge bound pairs Set.univ := by
  intro g hg hgBound _ admissible hspan hwork
  obtain ⟨Q, hQ, hp⟩ := hu.exists_spatially_supported_ownership_packet_charge ha hat ht hcharge
    admissible g hg hgBound hspan hwork
  refine ⟨Q, fun z hz => ⟨Set.mem_univ _, hQ z hz⟩, ?_⟩
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hbound)
  rw [show bound ^ 2 * (charge / (2 * bound)) ^ 2 = charge ^ 2 / 4 by field_simp; norm_num]
  exact (by nlinarith only [sq_nonneg charge] : charge ^ 2 / 4 ≤ charge ^ 2 / 2).trans hp

set_option maxHeartbeats 1300000 in
/-- The same finite list works for every subinterval and every test with
    the given support, norm bound, and minimum charge. -/
theorem SolvesOn.exists_spatialChargeRegistry_on_prefix {T ν s charge bound : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hs : s < T) (hcharge : 0 < charge) (hbound : 0 < bound) (pairs : Finset PeriodicSourceIndex) :
    ∃ J : Finset OwnershipSpatialSourceIndex, ∀ {a t : ℝ}, 0 ≤ a → a < t → t ≤ s →
      hu.HasSpatialChargeRegistry a t charge bound pairs (J : Set OwnershipSpatialSourceIndex) := by
  classical
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hu.continuousOn_physicalPeriodicSource hs)
  let cap := max 1 C
  let sourceBound := cap * Real.sqrt (max 1 s)
  have hcap : 0 < cap := zero_lt_one.trans_le (le_max_left _ _)
  have hsourceBound : 0 < sourceBound :=
    mul_pos hcap (Real.sqrt_pos.mpr (zero_lt_one.trans_le (le_max_left _ _)))
  let ε := charge / (4 * (bound * sourceBound + 1))
  have hε : 0 < ε := by dsimp only [ε]; positivity
  obtain ⟨J, hJ⟩ := exists_finite_ownership_packet_spatial_registry pairs hε
  refine ⟨J, ?_⟩
  intro a t ha hat ht g hg hgBound hgsupport admissible hspan hwork
  let F := normalizedFourierSourceAt hu zero_lt_one 0
  let μ := ownershipTimeMeasure a t
  let G := hg.toLp g
  have hF := hu.memLp_physicalPeriodicSource ha (ht.trans_lt hs)
  let F₂ := hF.toLp F
  let V := ownershipInteractionPacketAnalysis hat
  have hFa : ∀ᵐ q ∂μ, ‖F q‖ ≤ cap := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (Ioc a t) from measurableSet_Ioc)] with q hq
    exact (hC q ⟨ha.trans hq.1.le, hq.2.trans ht⟩).trans (le_max_right _ _)
  have hnormF : ‖F₂‖ ≤ sourceBound := by
    refine (norm_toLp_annularSource_le hat hcap.le hF hFa).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      ((sub_le_self t ha).trans (ht.trans (le_max_right _ _)))) hcap.le
  have hsupport : ∀ᵐ q ∂μ, ∀ i ∉ pairs, physicalPeriodicSourceBasis.repr (G q) i = 0 := by
    filter_upwards [hg.coeFn_toLp, hgsupport] with q hq hsupp
    simpa only [G, hq] using hsupp
  have hV (z : OwnershipInteractionPacketIndex) (hz : z.2 ∉ {j | admissible j}) : V G z = 0 := by
    rw [ownershipInteractionPacketAnalysis_apply hat, L2.inner_def]
    refine (integral_congr_ae ?_).trans (show (∫ _ : ℝ, (0 : ℂ) ∂μ) = 0 by simp)
    filter_upwards [hg.coeFn_toLp, ownershipInteractionPacketAtom_ae (r := a) (s := t) z,
      ae_restrict_mem (show MeasurableSet (Ioc a t) from measurableSet_Ioc)] with q hgq hzq hq
    rw [hzq, show G q = g q from hgq, inner_smul_left, hspan q hq z.2 hz, mul_zero]
  have hpair : ⟪G, F₂⟫_ℂ = ∫ q in Ioc a t, ⟪g q, F q⟫_ℂ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp, hF.coeFn_toLp] with q hgq hFq
    rw [show G q = g q from hgq, show F₂ q = F q from hFq]
  have herror : ε * ‖G‖ * ‖F₂‖ ≤ charge / 4 := calc
    _ ≤ ε * bound * sourceBound := mul_le_mul (mul_le_mul_of_nonneg_left hgBound hε.le)
      hnormF (norm_nonneg _) (by positivity)
    _ ≤ ε * (bound * sourceBound + 1) := by rw [mul_assoc]; gcongr; linarith
    _ = _ := by dsimp only [ε]; field_simp
  obtain ⟨Q, hQ, hmass⟩ := hJ hat G F₂ hsupport {j | admissible j} hV hcharge
    (hwork.trans_eq (congrArg norm hpair.symm)) herror
  have hcoeff (z : OwnershipInteractionPacketIndex) :
      V F₂ z = ∫ q in Ioc a t, ⟪ownershipInteractionPacketAtom (r := a) (s := t) z q, F q⟫_ℂ := by
    rw [ownershipInteractionPacketAnalysis_apply hat, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hF.coeFn_toLp] with q hq
    rw [show F₂ q = F q from hq]
  refine ⟨Q, fun z hz => hQ z hz, ?_⟩
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hbound)
  rw [show bound ^ 2 * (charge / (2 * bound)) ^ 2 = (charge / 2) ^ 2 by field_simp]
  calc
    _ ≤ bound ^ 2 * ∑ z ∈ Q, ‖V F₂ z‖ ^ 2 :=
      hmass.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hgBound 2)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    _ = _ := congrArg (fun x : ℝ => bound ^ 2 * x)
      (Finset.sum_congr rfl (fun z _ => congrArg (fun x : ℂ => ‖x‖ ^ 2) (hcoeff z)))

/-- The charged transition form emits a finite ownership bundle. Each of
    the two input packet bands of every retained label meets the physical
    cutoff of that same transition test. -/
theorem SolvesOn.annularTransitionRun_emits_cutoff_ownership_packets {T ν r s δ : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hr : 0 ≤ r) (hrs : r < s) (hs : s < T) (hδ : 0 < δ)
    (K : Finset ℤ) (cutoff L : ℝ) (S : Finset ℕ) (j : CellLabel)
    (hcharge : δ ≤ |annularTransitionRun K cutoff r L u S j s|) :
    ∃ M > (0 : ℝ),
      (∀ t ∈ Icc r s, ‖annularTransitionSourceTest K cutoff 1 L u S j t‖ ≤ M) ∧
      ∃ J : Finset OwnershipInteractionPacketIndex,
        (∀ z ∈ J, (ownershipInputPacketModes z.2.1 ∩ annularCutoffModes cutoff).Nonempty ∧
          (ownershipInputPacketModes z.2.2 ∩ annularCutoffModes cutoff).Nonempty) ∧
        (δ / (2 * M * Real.sqrt (s - r))) ^ 2 ≤
          ∑ z ∈ J, ‖∫ t in Ioc r s, ⟪ownershipInteractionPacketAtom (r := r) (s := s) z t,
            normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2 := by
  classical
  let g := annularTransitionSourceTest K cutoff 1 L u S j
  let F := normalizedFourierSourceAt hu zero_lt_one 0
  let I := Ioc r s
  let μ := ownershipTimeMeasure r s
  let V := ownershipInteractionPacketAnalysis hrs
  have hcont := hu.continuousOn_annularTransitionSourceTest (cutoff := cutoff) (L := L) hr hs K S j
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let M := max 1 M₀
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hbound (t : ℝ) (ht : t ∈ Icc r s) : ‖g t‖ ≤ M := (hM₀ t ht).trans (le_max_right _ _)
  haveI : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr ((measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne
  have hboundAE : ∀ᵐ t ∂μ, ‖g t‖ ≤ M := by
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Ioc)] with t ht
    exact hbound t (Ioc_subset_Icc_self ht)
  have hg : MemLp g 2 μ :=
    MemLp.of_bound ((hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) M hboundAE
  have hF := hu.memLp_physicalPeriodicSource hr hs
  let G := hg.toLp g
  let F₂ := hF.toLp F
  let W (t : ℝ) := periodicDyadicConvectionAnalysisSum S (annularMixedCutoffSignals K cutoff u t j.1)
    (fun a b c => (annularTransitionCell L j a b c).indicator (fun _ => 1))
  have hWI : Integrable W μ := by
    refine (L2.integrable_inner (𝕜 := ℂ) G F₂).congr ?_
    filter_upwards [hg.coeFn_toLp, hF.coeFn_toLp, ae_restrict_mem (show MeasurableSet I from measurableSet_Ioc)]
      with t hgt hft ht
    rw [show G t = g t from hgt, show F₂ t = F t from hft]
    exact hu.inner_annularTransitionSourceTest_one ⟨hr.trans ht.1.le, ht.2.trans_lt hs⟩ K cutoff L S j
  have hinner : ⟪G, F₂⟫_ℂ = ∫ t in I, W t := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp, hF.coeFn_toLp, ae_restrict_mem (show MeasurableSet I from measurableSet_Ioc)]
      with t hgt hft ht
    rw [show G t = g t from hgt, show F₂ t = F t from hft]
    exact hu.inner_annularTransitionSourceTest_one ⟨hr.trans ht.1.le, ht.2.trans_lt hs⟩ K cutoff L S j
  have hreal : (∫ t in I, W t).re = annularTransitionRun K cutoff r L u S j s := by
    calc
      _ = ∫ t in I, (W t).re := (Complex.reCLM.integral_comp_comm hWI).symm
      _ = _ := by rw [← intervalIntegral.integral_of_le hrs.le]; rfl
  have hpos : δ ≤ ‖⟪G, F₂⟫_ℂ‖ := by
    rw [hinner]
    exact (hcharge.trans_eq (congrArg abs hreal.symm)).trans (Complex.abs_re_le_norm _)
  let P : Set OwnershipInteractionPacketIndex := {z |
    (ownershipInputPacketModes z.2.1 ∩ annularCutoffModes cutoff).Nonempty ∧
    (ownershipInputPacketModes z.2.2 ∩ annularCutoffModes cutoff).Nonempty}
  have hP (z : OwnershipInteractionPacketIndex) (hz : z ∉ P) : V G z = 0 := by
    rw [ownershipInteractionPacketAnalysis_apply hrs, L2.inner_def]
    refine (integral_congr_ae ?_).trans (show (∫ _ : ℝ, (0 : ℂ) ∂μ) = 0 by simp)
    filter_upwards [hg.coeFn_toLp, ownershipInteractionPacketAtom_ae (r := r) (s := s) z] with t hgt hat
    rw [hat, show G t = g t from hgt, inner_smul_left,
      inner_annularTransitionSourceTest_eq_zero_of_disjoint K L u S j t z.2 hz, mul_zero]
  obtain ⟨J, hJ, hsum⟩ := exists_finite_supported_frame_charge V F₂ G P hP (hδ.trans_le hpos)
  have hG : ‖G‖ ≤ M * Real.sqrt (s - r) := norm_toLp_annularSource_le hrs hM.le hg hboundAE
  have hδsum : δ ^ 2 / 2 ≤ (M * Real.sqrt (s - r)) ^ 2 * ∑ z ∈ J, ‖V F₂ z‖ ^ 2 :=
    ((div_le_div_of_nonneg_right (pow_le_pow_left₀ hδ.le hpos 2) (by norm_num)).trans hsum).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hG 2)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hatom (z : OwnershipInteractionPacketIndex) :
      V F₂ z = ∫ t in I, ⟪ownershipInteractionPacketAtom (r := r) (s := s) z t, F t⟫_ℂ := by
    rw [ownershipInteractionPacketAnalysis_apply hrs, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hF.coeFn_toLp] with t ht
    rw [show F₂ t = F t from ht]
  refine ⟨M, hM, hbound, J, fun z hz => hJ hz, ?_⟩
  change (δ / (2 * M * Real.sqrt (s - r))) ^ 2 ≤
    ∑ z ∈ J, ‖∫ t in I, ⟪ownershipInteractionPacketAtom (r := r) (s := s) z t, F t⟫_ℂ‖ ^ 2
  simp_rw [← hatom]
  have hlen : 0 < Real.sqrt (s - r) := Real.sqrt_pos.mpr (sub_pos.mpr hrs)
  have hmul : (M * Real.sqrt (s - r)) ^ 2 * (δ / (2 * M * Real.sqrt (s - r))) ^ 2 = δ ^ 2 / 4 := by
    field_simp [hM.ne', hlen.ne']
    ring
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (mul_pos hM hlen))
  rw [hmul]
  exact (by nlinarith only [sq_nonneg δ] : δ ^ 2 / 4 ≤ δ ^ 2 / 2).trans hδsum

theorem ownershipInputPacket_frequency_le_of_cutoff_overlap {cutoff : ℝ}
    {z : OwnershipInputPacketIndex}
    (h : (ownershipInputPacketModes z ∩ annularCutoffModes cutoff).Nonempty)
    {n : WaveVector} (hn : n ∈ ownershipInputPacketModes z) : frequencyMagnitude n ≤ 4 * cutoff := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨hm₁, hm₂⟩ := Finset.mem_inter.mp hm
  obtain ⟨hm₀, hfreq⟩ := mem_annularCutoffModes.mp hm₂
  obtain ⟨z | z, i⟩ := z
  · exact (hm₀ (Finset.mem_singleton.mp hm₁)).elim
  · have hlo := (mem_periodicDyadicBandModes.mp (show m ∈ periodicDyadicBandModes z.1 from hm₁)).1
    have hhi := (mem_periodicDyadicBandModes.mp (show n ∈ periodicDyadicBandModes z.1 from hn)).2
    linarith only [hfreq, hlo, hhi]

/-- Input-cluster activity before a transition hit, with a fixed velocity
    detector at the cluster's first crossing if the reset is subthreshold. -/
def AnnularTransitionInputParent {T ν : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (K : Finset ℤ) (cutoff L r s δ : ℝ) (S : Finset ℕ) (j : CellLabel) : Prop :=
    ∃ (M E : ℝ), 0 < M ∧ 0 < E ∧
      (∀ t ∈ Icc r s, ‖annularTransitionSourceTest K cutoff 1 L u S j t‖ ≤ M) ∧
      (∀ t ∈ Icc r s, cellIntegral 0 (gradientSquared (fun x => u (x, t))) ≤ E) ∧
      ∃ P : Finset OwnershipInputPacketIndex,
        (∀ z ∈ P, (ownershipInputPacketModes z ∩ annularCutoffModes cutoff).Nonempty) ∧
        let D := ownershipInputClusterModes P
        let d := δ / (2 * M * Real.sqrt (s - r))
        let b := d / (4 * Real.sqrt (s - r))
        (∀ n ∈ D, frequencyMagnitude n ≤ 4 * cutoff) ∧
        (∃ t ∈ Ioc r (s - d ^ 2 / (4 * E ^ 2)), b ≤ hu.ownershipInputClusterPower P t) ∧
        (b ≤ hu.ownershipInputClusterPower P r ∨
          ∃ q ∈ Ioc r (s - d ^ 2 / (4 * E ^ 2)), ∃ v : WaveVector → ComplexVelocity,
            (∀ k ∉ D, v k = 0) ∧ (∀ k, waveDot k (v k) = 0) ∧ (∑ k ∈ D, ∑ i : Fin 3, ‖v k i‖ ^ 2) = 1 ∧
            Real.sqrt b / (4 * cutoff) ≤ (periodicBandPairing D v (velocityFourierCoeff (fun x => u (x, q)))).re ∧
            ∀ t ∈ Ico r q, ‖periodicBandPairing D v (velocityFourierCoeff (fun x => u (x, t)))‖ <
              (periodicBandPairing D v (velocityFourierCoeff (fun x => u (x, q)))).re)

/-- A transition charge creates earlier activity in the input packet bands
    of the actual transposed test. -/
theorem SolvesOn.annularTransitionRun_earlier_velocity_parent {T ν r s δ cutoff : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hr : 0 ≤ r) (hrs : r < s) (hs : s < T) (hδ : 0 < δ) (hcutoff : 0 < cutoff)
    (K : Finset ℤ) (L : ℝ) (S : Finset ℕ) (j : CellLabel)
    (hcharge : δ ≤ |annularTransitionRun K cutoff r L u S j s|) :
    AnnularTransitionInputParent hu K cutoff L r s δ S j := by
  classical
  obtain ⟨M, hM, hMbound, J, hJ, hpacket⟩ := hu.annularTransitionRun_emits_cutoff_ownership_packets
    hr hrs hs hδ K cutoff L S j hcharge
  obtain ⟨E₀, hE₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hu.continuousOn_physicalPeriodicSource hs).mono (Icc_subset_Icc_left hr))
  let E := max 1 E₀
  have hE : 0 < E := zero_lt_one.trans_le (le_max_left _ _)
  have hcap (t : ℝ) (ht : t ∈ Icc r s) : cellIntegral 0 (gradientSquared (fun x => u (x, t))) ≤ E := by
    have hclock : physicalTime 1 0 t = t := by simp [physicalTime]
    have hreg : physicalTime 1 0 t ∈ Ico 0 T := by
      rw [hclock]
      exact ⟨hr.trans ht.1, ht.2.trans_lt hs⟩
    have hnorm := hE₀ t ht
    rw [normalizedFourierSourceAt, dif_pos hreg, norm_normalizedFourierSource _ _ zero_lt_one 0,
      inv_one, one_mul, hclock] at hnorm
    exact hnorm.trans (le_max_right _ _)
  let P := (J.image fun z => z.2.1) ∪ (J.image fun z => z.2.2)
  have hP (z : OwnershipInteractionPacketIndex) (hz : z ∈ J) : z.2.1 ∈ P ∧ z.2.2 ∈ P :=
    ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz), Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)⟩
  have hoverlap (z : OwnershipInputPacketIndex) (hz : z ∈ P) :
      (ownershipInputPacketModes z ∩ annularCutoffModes cutoff).Nonempty := by
    rcases Finset.mem_union.mp hz with hz' | hz'
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz'
      exact (hJ w hw).1
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz'
      exact (hJ w hw).2
  let d := δ / (2 * M * Real.sqrt (s - r))
  have hd : 0 < d := by dsimp only [d]; positivity [sub_pos.mpr hrs]
  let b := d / (4 * Real.sqrt (s - r))
  have hb : 0 < b := by dsimp only [b]; positivity [sub_pos.mpr hrs]
  have hband (n : WaveVector) (hn : n ∈ ownershipInputClusterModes P) : frequencyMagnitude n ≤ 4 * cutoff := by
    obtain ⟨z, hz, hn'⟩ := Finset.mem_biUnion.mp hn
    exact ownershipInputPacket_frequency_le_of_cutoff_overlap (hoverlap z hz) hn'
  have hearlier := hu.exists_earlier_ownership_input_cluster hr hrs hs hd hE J P hP hcap hpacket
  refine ⟨M, E, hM, hE, hMbound, hcap, P, hoverlap, hband, hearlier, ?_⟩
  by_cases hreset : hu.ownershipInputClusterPower P r < b
  · right
    obtain ⟨q, hq, hhit, hfirst⟩ :=
      hu.exists_earlier_ownership_input_first_crossing hr hrs hs hd hE J P hP hcap hreset hpacket
    have hqT := (hq.2.trans (sub_le_self _ (by positivity))).trans_lt hs
    exact ⟨q, hq, hu.exists_velocity_test_at_input_cluster_first_crossing hr hq.1.le hqT hb
      (by positivity) P hband hhit hfirst⟩
  · exact Or.inl (le_of_not_gt hreset)

/-- The first cell hit of a recurrent block has its own earlier input
    cluster and reset-or-velocity-parent alternative. -/
theorem SolvesOn.recurrent_annular_transition_input_parent {T ν R : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {base : Space} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀) (hmean : spatialMean u₀ = 0) (hR : 1 < R)
    (w : ℕ → AnnularCoreStoppingInterval (T := T) (ν := ν) u base)
    (hchrono : ∀ n, (w n).paid.right < (w (n + 1)).paid.left)
    (hscale : Tendsto (fun n => (w n).paid.scale) atTop atTop)
    (hright : Tendsto (fun n => (w n).paid.right) atTop (𝓝 T))
    (roots shell : ℕ → ℕ) (hroots : StrictMono roots)
    (hvisit : Tendsto (fun k => shellOccupation (fun n => (w n).paid.scale) R (roots k) (shell k)) atTop atTop) :
    let scale (n : ℕ) := (w n).paid.scale
    let Λ (k : ℕ) := R ^ shell k * scale (roots k)
    ∃ r ∈ Ico 0 T, ∀ N : ℕ, ∀ᶠ k in atTop, ∃ J : Finset ℕ,
      (↑J : Set ℕ) = RelativeShell scale R (roots k) (shell k) ∧ N ≤ J.card ∧
      let K := annularVisitBands w J
      let cutoff := 16 * R * Real.sqrt (Λ k) * Λ k
      ∃ (S : Finset ℕ) (m : ℕ) (L δ : ℝ), (∀ l ∈ S, l ≤ m) ∧ 0 < L ∧ 0 < δ ∧
        ∃ j ∈ annularTransitionLabels L m, ∃ q ∈ Ioo r T, (∀ i ∈ J, q < (w i).paid.right) ∧
          |annularTransitionRun K cutoff r L u S j q| = δ ∧
          (∀ i ∈ annularTransitionLabels L m, ∀ t ∈ Ico r q, |annularTransitionRun K cutoff r L u S i t| < δ) ∧
          AnnularTransitionInputParent hu K cutoff L r q δ S j := by
  intro scale Λ
  have hRpos := zero_lt_one.trans hR
  obtain ⟨r, hr, htail⟩ := hu.recurrent_annular_transition_crossing_after_reset
    hν hu₀ hmean hR w hchrono hscale hright roots shell hroots hvisit
  refine ⟨r, hr, fun N => (htail N).mono ?_⟩
  intro k hk
  obtain ⟨J, hJ, hcard, b, hb, hmarked, S, m, L, δ, hS, hL, hδ, _, _, j, hj, q, hq, hhit, hfirst⟩ := hk
  have hΛpos : 0 < Λ k := mul_pos (pow_pos hRpos _) (w (roots k)).paid.scalePositive
  have hcutoff : 0 < 16 * R * Real.sqrt (Λ k) * Λ k := by positivity
  refine ⟨J, hJ, hcard, S, m, L, δ, hS, hL, hδ, j, hj, q, ⟨hq.1, hq.2.trans hb.2⟩,
    fun i hi => hq.2.trans_le (hmarked i hi), hhit, hfirst, ?_⟩
  exact hu.annularTransitionRun_earlier_velocity_parent hr.1 hq.1 (hq.2.trans hb.2) hδ hcutoff
    (annularVisitBands w J) L S j hhit.ge

end NavierStokes
