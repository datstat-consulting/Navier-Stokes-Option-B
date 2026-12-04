import PeriodicDiscreteConvectionPhysicalBound
import PeriodicDiscreteWeightedConvectionCollar

namespace NavierStokes

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize
local notation "GridLabel" => GridPhase × Fin 3

/-- A Fourier gate with no nonzero mode on an analysis shell annihilates
    the corresponding factor of the sampled kernel. -/
theorem periodicDiscreteWeightedConvectionKernel_eq_zero_of_inactive_slot
    (E : Finset WaveVector) (p : Fin 3 → WaveVector → ℂ) (z : Fin 3 → GridLabel) (a : Fin 3)
    (hOff : ∀ n ∈ periodicDyadicBandModes (z a).1.1, p a n = 0) :
    periodicDiscreteWeightedConvectionKernel E p (z 0) (z 1) (z 2) = 0 := by
  have hModes : periodicWeightedConvectionModes p a (z a) = 0 := by
    funext n
    by_cases hn : n ∈ periodicDyadicBandModes (z a).1.1
    · rw [periodicWeightedConvectionModes, hOff n hn, zero_smul, Pi.zero_apply]
    · rw [periodicWeightedConvectionModes, periodicDiscreteSolenoidalPacketModes_eq_zero_of_notMem _ _ hn,
        smul_zero, Pi.zero_apply]
  change periodicRawConvectionWork E E
    (periodicWeightedConvectionModes p 0 (z 0)) (periodicWeightedConvectionModes p 1 (z 1))
    (periodicWeightedConvectionModes p 2 (z 2)) = 0
  fin_cases a
  · change periodicWeightedConvectionModes p 0 (z 0) = 0 at hModes
    simp [periodicRawConvectionWork, hModes]
  · change periodicWeightedConvectionModes p 1 (z 1) = 0 at hModes
    simp [periodicRawConvectionWork, hModes]
  · change periodicWeightedConvectionModes p 2 (z 2) = 0 at hModes
    simp [periodicRawConvectionWork, hModes]

/-- The original labels whose bands meet the support of a Fourier gate. -/
noncomputable def periodicConvectionActiveGridLabels (p : WaveVector → ℂ) (J : Finset GridPhase) :
    Finset GridPhase := by
  classical
  exact J.filter fun z => ∃ n ∈ periodicDyadicBandModes z.1, p n ≠ 0

theorem mem_periodicConvectionActiveGridLabels (p : WaveVector → ℂ) (J : Finset GridPhase)
    (z : GridPhase) : z ∈ periodicConvectionActiveGridLabels p J ↔
      z ∈ J ∧ ∃ n ∈ periodicDyadicBandModes z.1, p n ≠ 0 := by
  classical
  exact Finset.mem_filter

/-- Deleting inactive shells leaves the selected signed sum unchanged,
    including when the selector depends on the output anchor. -/
theorem periodicDiscreteWeightedConvectionSelected_eq_activeLabels
    (E : Finset WaveVector) (p : Fin 3 → WaveVector → ℂ) (J₀ J₁ J₂ : Finset GridPhase)
    (f : Fin 3 → Fin 3 → PeriodicMeanZeroL2) (w : GridPhase → GridPhase → GridPhase → ℂ) :
    periodicDiscreteWeightedConvectionSelected E p J₀ J₁ J₂ f w =
      periodicDiscreteWeightedConvectionSelected E p (periodicConvectionActiveGridLabels (p 0) J₀)
        (periodicConvectionActiveGridLabels (p 1) J₁) (periodicConvectionActiveGridLabels (p 2) J₂) f w := by
  classical
  let active (i : Fin 3) (J : Finset GridPhase) := periodicConvectionActiveGridLabels (p i) J
  have hsub (i : Fin 3) (J : Finset GridPhase) : active i J ⊆ J :=
    fun z hz => (mem_periodicConvectionActiveGridLabels (p i) J z).mp hz |>.1
  have hoff (z : Fin 3 → GridLabel) (i : Fin 3) (J : Finset GridPhase) (hz : (z i).1 ∈ J)
      (hNot : (z i).1 ∉ active i J) :
      periodicDiscreteWeightedConvectionKernel E p (z 0) (z 1) (z 2) = 0 :=
    periodicDiscreteWeightedConvectionKernel_eq_zero_of_inactive_slot E p z i fun n hn =>
      not_ne_iff.mp fun hp => hNot ((mem_periodicConvectionActiveGridLabels (p i) J (z i).1).mpr ⟨hz, n, hn, hp⟩)
  unfold periodicDiscreteWeightedConvectionSelected
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  let T (x y z : GridPhase) := w x y z * periodicDiscreteWeightedConvectionKernel E p (x, i) (y, j) (z, l) *
    periodicDiscreteConvectionRegistryProduct f i j l x y z
  change (∑ x ∈ J₀, ∑ y ∈ J₁, ∑ z ∈ J₂, T x y z) =
    ∑ x ∈ active 0 J₀, ∑ y ∈ active 1 J₁, ∑ z ∈ active 2 J₂, T x y z
  calc
    _ = ∑ x ∈ active 0 J₀, ∑ y ∈ J₁, ∑ z ∈ J₂, T x y z := by
      symm
      apply Finset.sum_subset (hsub 0 J₀)
      intro x hx hx'
      refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ => ?_
      have h : periodicDiscreteWeightedConvectionKernel E p (x, i) (y, j) (z, l) = 0 :=
        hoff ![(x, i), (y, j), (z, l)] 0 J₀ hx hx'
      simp only [T, h, mul_zero, zero_mul]
    _ = ∑ x ∈ active 0 J₀, ∑ y ∈ active 1 J₁, ∑ z ∈ J₂, T x y z := by
      refine Finset.sum_congr rfl fun x _ => ?_
      symm
      apply Finset.sum_subset (hsub 1 J₁)
      intro y hy hy'
      refine Finset.sum_eq_zero fun z _ => ?_
      have h : periodicDiscreteWeightedConvectionKernel E p (x, i) (y, j) (z, l) = 0 :=
        hoff ![(x, i), (y, j), (z, l)] 1 J₁ hy hy'
      simp only [T, h, mul_zero, zero_mul]
    _ = _ := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      symm
      apply Finset.sum_subset (hsub 2 J₂)
      intro z hz hz'
      have h : periodicDiscreteWeightedConvectionKernel E p (x, i) (y, j) (z, l) = 0 :=
        hoff ![(x, i), (y, j), (z, l)] 2 J₂ hz hz'
      simp only [T, h, mul_zero, zero_mul]

/-- A gate supported between two frequencies selects only shells whose
    scales lie in the corresponding fixed enlargement. -/
theorem periodicConvectionActiveGridLabels_scale {M B : ℝ} {p : WaveVector → ℂ}
    (hgate : ∀ n, p n ≠ 0 → M < frequencyMagnitude n ∧ frequencyMagnitude n ≤ B)
    {J : Finset GridPhase} {z : GridPhase} (h : z ∈ periodicConvectionActiveGridLabels p J) :
    M / 4 < periodicDyadicScale z.1 ∧ periodicDyadicScale z.1 < B := by
  obtain ⟨_, n, hn, hpn⟩ := (mem_periodicConvectionActiveGridLabels p J z).mp h
  obtain ⟨hLo, hHi⟩ := mem_periodicDyadicBandModes.mp hn
  obtain ⟨hM, hB⟩ := hgate n hpn
  exact ⟨by linarith only [hM, hHi], hLo.trans_le hB⟩

/-- The full analysis bands meeting any gate supported in the given finite
    mode set fit in one preassigned mean-zero Fourier section. -/
theorem exists_periodicConvectionPaddedSection (D : Finset WaveVector) (hD₀ : (0 : WaveVector) ∉ D) :
    ∃ E : Finset WaveVector, (0 : WaveVector) ∉ E ∧ D ⊆ E ∧
      ∀ (p : WaveVector → ℂ), (∀ n, p n ≠ 0 → n ∈ D) → ∀ J : Finset GridPhase,
      ∀ z ∈ periodicConvectionActiveGridLabels p J,
        0 < z.1 ∧ periodicDyadicBandModes z.1 ⊆ E := by
  classical
  obtain ⟨K, hK⟩ := exists_periodicDyadicScaleCover D
  let E := D ∪ K.biUnion periodicDyadicBandModes
  refine ⟨E, ?_, Finset.subset_union_left, ?_⟩
  · exact fun h => (Finset.mem_union.mp h).elim hD₀ fun h₀ => by
      obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp h₀
      exact periodicDyadicBandModes_zero_notMem k hk
  · intro p hp J z hz
    obtain ⟨_, n, hn, hpn⟩ := (mem_periodicConvectionActiveGridLabels p J z).mp hz
    refine ⟨lt_of_not_ge (fun h => ?_), fun q hq => Finset.mem_union_right _ ?_⟩
    · rw [periodicDyadicBandModes_eq_empty_of_nonpos h] at hn
      exact Finset.notMem_empty _ hn
    · exact Finset.mem_biUnion.mpr ⟨z.1, hK n (hp n hpn) z.1 hn, hq⟩

end NavierStokes
