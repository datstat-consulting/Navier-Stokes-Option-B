import PeriodicAffineUniformLowPair
import PeriodicAffineUniformPacketRegistry

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

/-- Restricting a finite source test to a subfamily leaves precisely the
    complementary finite source test. -/
theorem finitePeriodicSourceTest_one_sub_of_subset
    (J K : Finset PeriodicSourceIndex) (hK : K ⊆ J) (H : PeriodicSourceIndex → ℂ) :
    (finitePeriodicSourceTest 1 J H : PhysicalPeriodicSource) - finitePeriodicSourceTest 1 K H =
      finitePeriodicSourceTest 1 (J \ K) H := by
  classical
  simp only [finitePeriodicSourceTest_one_eq_sum]
  rw [← Finset.sum_sdiff hK]
  abel

/-- A packet with both inputs below the floor is orthogonal to the source
    test after its two-low Fourier input pairs have been removed. -/
theorem inner_physicalSourcePacketAtom_highInputTest_eq_zero
    {floor : ℝ} (hfloor : 0 < floor) (J : Finset PeriodicSourceIndex)
    (hJ : ∀ i ∈ J, i.1.1 ≠ 0 ∧ i.2.1 ≠ 0)
    (H : PeriodicSourceIndex → ℂ) (z : OwnershipSpatialSourceIndex)
    (hbelow₀ : ¬ ownershipInputPacketAboveFloor floor z.1)
    (hbelow₁ : ¬ ownershipInputPacketAboveFloor floor z.2) :
    ⟪physicalSourcePacketAtom z,
      finitePeriodicSourceTest 1 (J \ (J ∩ annularCutoffInputPairs (4 * floor))) H⟫_ℂ = 0 := by
  apply inner_physicalSourcePacketAtom_finitePeriodicSourceTest_eq_zero_of_no_pair
  intro i hi h₀ h₁
  have hiJ := (Finset.mem_sdiff.mp hi).1
  have hiNot := (Finset.mem_sdiff.mp hi).2
  have hfreq₀ : frequencyMagnitude i.1.1 < 4 * floor :=
    ownershipInputPacket_modes_lt_four_floor_of_not_above hfloor z.1 hbelow₀ i.1.1 h₀
  have hfreq₁ : frequencyMagnitude i.2.1 < 4 * floor :=
    ownershipInputPacket_modes_lt_four_floor_of_not_above hfloor z.2 hbelow₁ i.2.1 h₁
  have hiLow : i ∈ annularCutoffInputPairs (4 * floor) := mem_annularCutoffInputPairs.mpr
    ⟨mem_annularCutoffModes.mpr ⟨(hJ i hiJ).1, hfreq₀.le⟩,
      mem_annularCutoffModes.mpr ⟨(hJ i hiJ).2, hfreq₁.le⟩⟩
  exact (hiNot (Finset.mem_inter.mpr ⟨hiJ, hiLow⟩)).elim

/-- Cutting both inputs at the lower frequency is the intersection of the
    original input pairs with the two-low frequency set. -/
theorem affineResidualInputPairs_inter_twoLow {low M : ℝ} (hle : low ≤ M)
    (S : Finset WaveVector) :
    affineResidualInputPairs M S ∩ annularCutoffInputPairs low =
      affineResidualInputPairs low (S ∩ annularCutoffModes low) := by
  have hmono : annularCutoffModes low ⊆ annularCutoffModes M := by
    intro n hn
    obtain ⟨hn0, hnle⟩ := mem_annularCutoffModes.mp hn
    exact mem_annularCutoffModes.mpr ⟨hn0, hnle.trans hle⟩
  ext i
  constructor
  · intro h
    obtain ⟨hJ, hLow⟩ := Finset.mem_inter.mp h
    have hleft := (mem_annularCutoffInputPairs.mp hLow).1
    have hright := (mem_annularCutoffInputPairs.mp hLow).2
    have hS := (Finset.mem_product.mp (Finset.mem_product.mp hJ).2).1
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hleft, Finset.mem_univ _⟩,
      Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨hS, hright⟩, Finset.mem_univ _⟩⟩
  · intro h
    have hleft := (Finset.mem_product.mp (Finset.mem_product.mp h).1).1
    have hright := (Finset.mem_product.mp (Finset.mem_product.mp h).2).1
    have hS := (Finset.mem_inter.mp hright).1
    have hrightLow := (Finset.mem_inter.mp hright).2
    refine Finset.mem_inter.mpr ⟨?_, mem_annularCutoffInputPairs.mpr ⟨hleft, hrightLow⟩⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hmono hleft, Finset.mem_univ _⟩,
      Finset.mem_product.mpr ⟨hS, Finset.mem_univ _⟩⟩

/-- The full moving test splits exactly into its two-low part and the
    complementary source test. -/
theorem affineMovingResidualPhysicalTest_sub_twoLow
    {low M : ℝ} (hle : low ≤ M) (scale : ℝˣ) (origin : ℝ) (S : Finset WaveVector)
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : ℝ → Space → Space) (q : ℝ) :
    affineMovingResidualPhysicalTest scale origin M S center e Ψ q -
      affineMovingResidualPhysicalTest scale origin low (S ∩ annularCutoffModes low) center e Ψ q =
    finitePeriodicSourceTest 1
      (affineResidualInputPairs M S \ (affineResidualInputPairs M S ∩ annularCutoffInputPairs low))
      (affineResidualSourceKernel scale (e (normalizedTime scale origin q))
        (center (normalizedTime scale origin q)) (Ψ (normalizedTime scale origin q))) := by
  unfold affineMovingResidualPhysicalTest
  rw [← affineResidualInputPairs_inter_twoLow hle S]
  exact finitePeriodicSourceTest_one_sub_of_subset _ _ Finset.inter_subset_left _

end NavierStokes
