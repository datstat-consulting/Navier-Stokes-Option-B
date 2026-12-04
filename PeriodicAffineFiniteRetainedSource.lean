import PeriodicAffineCanonicalInputBounds
import PeriodicAffineTwoSidedInputSupport

open Filter MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace Topology

namespace NavierStokes

private theorem periodicSourceTest_eq_finite_of_kernel_zero_off
    (H : PeriodicSourceIndex → ℂ) (hH : Summable (periodicSourceKernelWeight H))
    (J : Finset PeriodicSourceIndex) (hzero : ∀ z ∉ J, H z = 0) :
    periodicSourceTest zero_lt_one H hH = finitePeriodicSourceTest 1 J H := by
  classical
  unfold periodicSourceTest finitePeriodicSourceTest
  apply MemLp.toLp_congr
  refine Eventually.of_forall fun z => ?_
  let density (v : PeriodicSourceIndex) :=
    (1 : ℂ) ^ 4 * (starRingEnd ℂ) (H v) /
      ((frequencyMagnitude v.1.1 : ℂ) * (frequencyMagnitude v.2.1 : ℂ))
  change density z = (↑J : Set PeriodicSourceIndex).indicator density z
  by_cases hin : z ∈ J
  · exact (Set.indicator_of_mem hin density).symm
  · rw [Set.indicator_of_notMem hin]
    simp only [density, hzero z hin, map_zero, mul_zero, zero_div]

private theorem twoSidedInput_remainder_eq_cutoff (M R : ℝ) (g : PhysicalPeriodicSource) :
    let h₁ := measurableSet_physicalLargeInputSet R
    let h₂ := measurableSet_physicalSmallInputSet M
    let f := g - cutoffL2 h₁ g
    f - cutoffL2 h₂ f = cutoffL2 (h₁.compl.inter h₂.compl) g := by
  classical
  intro h₁ h₂ f
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub g (cutoffL2 h₁ g), Lp.coeFn_sub f (cutoffL2 h₂ f),
    ae_cutoffL2_eq h₁ g, ae_cutoffL2_eq h₂ f, ae_cutoffL2_eq (h₁.compl.inter h₂.compl) g]
    with z hsub₁ hsub₂ hlarge hsmall hkeep
  change f z = g z - cutoffL2 h₁ g z at hsub₁
  change (f - cutoffL2 h₂ f) z = f z - cutoffL2 h₂ f z at hsub₂
  rw [hsub₂, hsmall, hkeep]
  by_cases hb : z ∈ physicalSmallInputSet M
  · have hnot : z ∉ (physicalLargeInputSet R)ᶜ ∩ (physicalSmallInputSet M)ᶜ :=
      fun hz => hz.2 hb
    rw [Set.indicator_of_mem hb, sub_self, Set.indicator_of_notMem hnot]
  · rw [Set.indicator_of_notMem hb, sub_zero, hsub₁, hlarge]
    by_cases ha : z ∈ physicalLargeInputSet R
    · have hnot : z ∉ (physicalLargeInputSet R)ᶜ ∩ (physicalSmallInputSet M)ᶜ :=
        fun hz => hz.1 ha
      rw [Set.indicator_of_mem ha, sub_self, Set.indicator_of_notMem hnot]
    · have hmem : z ∈ (physicalLargeInputSet R)ᶜ ∩ (physicalSmallInputSet M)ᶜ := ⟨ha, hb⟩
      rw [Set.indicator_of_notMem ha, sub_zero, Set.indicator_of_mem hmem]

noncomputable def affineRetainedInputModes (M R : ℝ) : Finset WaveVector :=
  (annularCutoffModes R).filter (fun n => M < frequencyMagnitude n ∧ frequencyMagnitude n < R)

theorem mem_affineRetainedInputModes {M R : ℝ} (hM : 0 ≤ M) {n : WaveVector} :
    n ∈ affineRetainedInputModes M R ↔ M < frequencyMagnitude n ∧ frequencyMagnitude n < R := by
  refine ⟨fun hn => (Finset.mem_filter.mp hn).2, ?_⟩
  intro hn
  have hn₀ : n ≠ 0 := by
    intro hz
    have hpos := hM.trans_lt hn.1
    rw [hz, frequencyMagnitude, waveLengthSq_zero, Real.sqrt_zero, mul_zero] at hpos
    exact (lt_irrefl 0 hpos)
  exact Finset.mem_filter.mpr ⟨mem_annularCutoffModes.mpr ⟨hn₀, hn.2.le⟩, hn⟩

set_option maxHeartbeats 7700000 in
/-- The actual two-sided cutoff of the canonical high-convection source
    is exactly the sum of the finite derivative-kernel tests on the
    retained first and second inputs. -/
theorem AffineHighDerivativeSourceBundle.twoSidedInput_remainder_eq_finite
    {scale M R : ℝ} (hM : 0 ≤ M) {e : Space ≃L[ℝ] Space} {center : Space}
    {θ : Space → Space} {S : Set WaveVector} {g : PhysicalPeriodicSource}
    (hg : AffineHighDerivativeSourceBundle scale e center θ S g) :
    let K := affineRetainedInputModes M R
    let N := K.filter (fun n => n ∈ S)
    let f := g - cutoffL2 (measurableSet_physicalLargeInputSet R) g
    f - cutoffL2 (measurableSet_physicalSmallInputSet M) f =
      ∑ ji : Fin 3 × Fin 3, finitePeriodicSourceTest 1 ((N.product {ji.1}).product (K.product {ji.2}))
        (affineHighDerivativeKernel scale e center θ S ji.1 ji.2) := by
  classical
  intro K N f
  let A := (physicalLargeInputSet R)ᶜ ∩ (physicalSmallInputSet M)ᶜ
  let hA : MeasurableSet A :=
    (measurableSet_physicalLargeInputSet R).compl.inter (measurableSet_physicalSmallInputSet M).compl
  let H (ji : Fin 3 × Fin 3) := affineHighDerivativeKernel scale e center θ S ji.1 ji.2
  obtain ⟨hk, rfl⟩ := hg
  have hActive (z : PeriodicSourceIndex) : z ∈ A ↔ z.1.1 ∈ K ∧ z.2.1 ∈ K := by
    rw [mem_affineRetainedInputModes hM, mem_affineRetainedInputModes hM]
    change (¬ R ≤ max (frequencyMagnitude z.1.1) (frequencyMagnitude z.2.1)) ∧
      (¬ min (frequencyMagnitude z.1.1) (frequencyMagnitude z.2.1) ≤ M) ↔ _
    simp only [not_le, max_lt_iff, lt_min_iff]
    tauto
  have hQual (ji : Fin 3 × Fin 3) (z : PeriodicSourceIndex) :
      z ∈ (N.product {ji.1}).product (K.product {ji.2}) ↔
        z ∈ A ∧ z.1.1 ∈ S ∧ z.1.2 = ji.1 ∧ z.2.2 = ji.2 := by
    constructor
    · intro hz
      obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hz
      obtain ⟨hn, hj⟩ := Finset.mem_product.mp h₁
      obtain ⟨hm, hi⟩ := Finset.mem_product.mp h₂
      obtain ⟨hnK, hnS⟩ := Finset.mem_filter.mp hn
      exact ⟨(hActive z).mpr ⟨hnK, hm⟩, hnS, Finset.mem_singleton.mp hj, Finset.mem_singleton.mp hi⟩
    · rintro ⟨ha, hs, hj, hi⟩
      obtain ⟨hn, hm⟩ := (hActive z).mp ha
      exact Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hn, hs⟩, Finset.mem_singleton.mpr hj⟩,
          Finset.mem_product.mpr ⟨hm, Finset.mem_singleton.mpr hi⟩⟩
  have hExact (ji : Fin 3 × Fin 3) :
      A.indicator (H ji) =
        (↑((N.product {ji.1}).product (K.product {ji.2})) : Set PeriodicSourceIndex).indicator (H ji) := by
    funext z
    by_cases hh : z.1.1 ∈ S ∧ z.1.2 = ji.1 ∧ z.2.2 = ji.2
    · by_cases ha : z ∈ A
      · have hm := (hQual ji z).mpr ⟨ha, hh⟩
        rw [Set.indicator_of_mem ha, Set.indicator_of_mem hm]
      · have hm : z ∉ (N.product {ji.1}).product (K.product {ji.2}) :=
          fun hm => ha ((hQual ji z).mp hm).1
        rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem hm]
    · have hz : H ji z = 0 := by simp [H, affineHighDerivativeKernel, hh]
      by_cases ha : z ∈ A
      · have hm : z ∉ (N.product {ji.1}).product (K.product {ji.2}) :=
          fun hm => hh ((hQual ji z).mp hm).2
        rw [Set.indicator_of_mem ha, Set.indicator_of_notMem hm, hz]
      · have hm : z ∉ (N.product {ji.1}).product (K.product {ji.2}) :=
          fun hm => ha ((hQual ji z).mp hm).1
        rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem hm]
  have hTail (ji : Fin 3 × Fin 3) : Summable (periodicSourceKernelWeight (A.indicator (H ji))) := by
    refine (hk ji.1 ji.2).of_nonneg_of_le (fun z => by unfold periodicSourceKernelWeight; positivity) ?_
    intro z
    by_cases h : z ∈ A
    · simp only [periodicSourceKernelWeight, Set.indicator_of_mem h, H, le_refl]
    · simp only [periodicSourceKernelWeight, Set.indicator_of_notMem h, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
        zero_div]
      positivity
  have hMaskedFinite (ji : Fin 3 × Fin 3) :
      periodicSourceTest zero_lt_one (A.indicator (H ji)) (hTail ji) =
        finitePeriodicSourceTest 1 ((N.product {ji.1}).product (K.product {ji.2})) (H ji) := by
    have hFiniteOuter (H₁ H₂ : PeriodicSourceIndex → ℂ) (J : Finset PeriodicSourceIndex)
        (hEq : H₁ = (↑J : Set PeriodicSourceIndex).indicator H₂) :
        finitePeriodicSourceTest 1 J H₁ = finitePeriodicSourceTest 1 J H₂ := by
      classical
      unfold finitePeriodicSourceTest
      apply MemLp.toLp_congr
      refine Eventually.of_forall fun z => ?_
      let density (H₀ : PeriodicSourceIndex → ℂ) (v : PeriodicSourceIndex) :=
        (1 : ℂ) ^ 4 * (starRingEnd ℂ) (H₀ v) /
          ((frequencyMagnitude v.1.1 : ℂ) * (frequencyMagnitude v.2.1 : ℂ))
      change (↑J : Set PeriodicSourceIndex).indicator (density H₁) z =
        (↑J : Set PeriodicSourceIndex).indicator (density H₂) z
      by_cases hin : z ∈ J
      · rw [Set.indicator_of_mem hin, Set.indicator_of_mem hin]
        have hEqz := congrFun hEq z
        rw [Set.indicator_of_mem hin] at hEqz
        simp only [density, hEqz]
      · rw [Set.indicator_of_notMem hin, Set.indicator_of_notMem hin]
    let J := (N.product {ji.1}).product (K.product {ji.2})
    have hzero (z : PeriodicSourceIndex) (hz : z ∉ J) : A.indicator (H ji) z = 0 := by
      rw [hExact ji, Set.indicator_of_notMem hz]
    exact (periodicSourceTest_eq_finite_of_kernel_zero_off _ (hTail ji) J hzero).trans
      (hFiniteOuter _ _ J (hExact ji))
  change f - cutoffL2 (measurableSet_physicalSmallInputSet M) f =
    ∑ ji : Fin 3 × Fin 3, finitePeriodicSourceTest 1 ((N.product {ji.1}).product (K.product {ji.2})) (H ji)
  rw [twoSidedInput_remainder_eq_cutoff]
  rw [cutoffL2_periodicSourceTest_one_finset_indicator Finset.univ hA H (fun q => hk q.1 q.2) hTail]
  exact Finset.sum_congr rfl fun ji _ => hMaskedFinite ji

#print axioms AffineHighDerivativeSourceBundle.twoSidedInput_remainder_eq_finite

end NavierStokes
