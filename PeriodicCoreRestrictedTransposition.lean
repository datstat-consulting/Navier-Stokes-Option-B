import PeriodicCoreRestrictedSource
import AnnularRecurrentOwnership

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Classical

namespace NavierStokes

/-- Zero input frequencies contribute no atom to a physical finite source
    test, so they may be removed without changing the test. -/
theorem finitePeriodicSourceTest_one_filter_nonzero (J : Finset PeriodicSourceIndex)
    (H : PeriodicSourceIndex → ℂ) :
    (finitePeriodicSourceTest 1 J H : PhysicalPeriodicSource) =
      finitePeriodicSourceTest 1 (J.filter fun z => z.1.1 ≠ 0 ∧ z.2.1 ≠ 0) H := by
  classical
  rw [finitePeriodicSourceTest_one_eq_sum, finitePeriodicSourceTest_one_eq_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hm : z.1.1 = 0 <;> by_cases hn : z.2.1 = 0
  · change ((starRingEnd ℂ) (H z) / ((frequencyMagnitude z.1.1 : ℂ) *
        (frequencyMagnitude z.2.1 : ℂ))) • physicalPeriodicSourceBasis z = _
    simp [hm, hn, frequencyMagnitude]
  · change ((starRingEnd ℂ) (H z) / ((frequencyMagnitude z.1.1 : ℂ) *
        (frequencyMagnitude z.2.1 : ℂ))) • physicalPeriodicSourceBasis z = _
    simp [hm, hn, frequencyMagnitude]
  · change ((starRingEnd ℂ) (H z) / ((frequencyMagnitude z.1.1 : ℂ) *
        (frequencyMagnitude z.2.1 : ℂ))) • physicalPeriodicSourceBasis z = _
    simp [hm, hn, frequencyMagnitude]
  · simp [hm, hn]

/-- Truncating both inputs of an absolutely summable convolution converges
    to the ordered full convolution. -/
theorem tendsto_projectedConvection_two_restrict (a b : WaveVector → ComplexVelocity)
    (ha : Summable fun k => ‖a k‖) (hb : Summable fun k => ‖b k‖) (k : WaveVector) :
    let cut (D : Finset WaveVector) (c : WaveVector → ComplexVelocity) (m : WaveVector) :=
      if m ∈ D then c m else 0
    Tendsto (fun D => fullProjectedConvection (cut D a) (cut D b) k) atTop
      (𝓝 (fullProjectedConvection a b k)) := by
  classical
  intro cut
  let E (D : Finset WaveVector) := D.filter (fun m => k - m ∈ D)
  have hE : Tendsto E atTop atTop := by
    apply tendsto_atTop.mpr
    intro S
    filter_upwards [eventually_ge_atTop (S ∪ S.image (k - ·))] with D hD
    exact fun m hm => Finset.mem_filter.mpr
      ⟨hD (Finset.mem_union_left _ hm), hD (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm))⟩
  have hcut (D : Finset WaveVector) : fullProjectedConvection (cut D a) (cut D b) k =
      lerayMode k (frequencyUnit • ∑ m ∈ E D, convectionSummand k a b m) := by
    unfold fullProjectedConvection
    rw [tsum_eq_sum (s := E D)]
    · congr 2
      apply Finset.sum_congr rfl
      intro m hm
      obtain ⟨h₀, h₁⟩ := Finset.mem_filter.mp hm
      simp only [convectionSummand, cut, if_pos h₀, if_pos h₁]
    · intro m hm
      by_cases h : m ∈ D
      · have h' : k - m ∉ D := fun h' => hm (Finset.mem_filter.mpr ⟨h, h'⟩)
        simp [convectionSummand, cut, h']
      · simp [convectionSummand, cut, h]
  have hs := (summable_norm_convectionSummand ha hb k).of_norm.hasSum
  have hsum : Tendsto (fun D => ∑ m ∈ E D, convectionSummand k a b m) atTop
      (𝓝 (∑' m, convectionSummand k a b m)) := hs.comp hE
  have hlim : Tendsto (fun D => lerayModeCLM k (frequencyUnit • ∑ m ∈ E D, convectionSummand k a b m))
      atTop (𝓝 (lerayModeCLM k (frequencyUnit • ∑' m, convectionSummand k a b m))) :=
    (lerayModeCLM k).continuous.continuousAt.tendsto.comp (tendsto_const_nhds.smul hsum)
  simp_rw [hcut]
  simpa only [fullProjectedConvection, lerayModeCLM_apply] using hlim

/-- A finite physical source test exactly transposes separately masked
    first and second inputs. -/
theorem inner_finiteRestrictedConvectionSourceTest_eq_mixed {u : Space → Space}
    (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) (hper : PeriodicField u)
    (hmean : velocityFourierCoeff u 0 = 0)
    (D O : Finset WaveVector) (A B : Set WaveVector) (v : WaveVector → ComplexVelocity)
    (hv : ∀ k ∈ O, waveDot k (v k) = 0) :
    let J := (D.product (Finset.univ : Finset (Fin 3))).product (D.product (Finset.univ : Finset (Fin 3)))
    let S : Set PeriodicSourceIndex := {z | z.1.1 ∈ A ∧ z.2.1 ∈ B}
    let a (k : WaveVector) := if k ∈ D ∧ k ∈ A then velocityFourierCoeff u k else 0
    let b (k : WaveVector) := if k ∈ D ∧ k ∈ B then velocityFourierCoeff u k else 0
    ⟪finitePeriodicSourceTest 1 J (restrictedConvectionSourceKernel O v S),
      normalizedFourierSource hu hper zero_lt_one⟫_ℂ =
      ∑ i : Fin 3, ⟪periodicModeSynthesis O (fun k => v k i),
        periodicModeSynthesis O (fun k => fullProjectedConvection a b k i)⟫_ℂ := by
  classical
  intro J S a b
  have hJ (z : PeriodicSourceIndex) (hz : z ∈ J.filter fun z => z.1.1 ≠ 0 ∧ z.2.1 ≠ 0) :
      z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 := (Finset.mem_filter.mp hz).2
  rw [finitePeriodicSourceTest_one_filter_nonzero J, inner_finitePeriodicSourceTest_normalizedFourierSource
    hu hper zero_lt_one _ hJ,
    ← sum_fullConvectionSourceKernel_eq_mixed_convection D O a b v
      (fun k hk => by simp [a, hk]) (fun k hk => by simp [b, hk]) hv]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z hz
  have hD : z.1.1 ∈ D ∧ z.2.1 ∈ D := by simpa [J] using hz
  by_cases hm : z.1.1 = 0 <;> by_cases hn : z.2.1 = 0 <;>
    by_cases hA : z.1.1 ∈ A <;> by_cases hB : z.2.1 ∈ B <;>
    simp [restrictedConvectionSourceKernel, S, a, b, hD.1, hD.2, hm, hn, hA, hB, hmean]

/-- Exact physical source transposition for arbitrary ordered Fourier input
    masks, including masks with infinite exterior support. -/
theorem inner_periodicRestrictedConvectionSourceTest_eq_mixed {u : Space → Space}
    (hu : SmoothPeriodicSolenoidal u) (hmean : velocityFourierCoeff u 0 = 0)
    (O : Finset WaveVector) (hO : 0 ∉ O) (A B : Set WaveVector)
    (v : WaveVector → ComplexVelocity) (hv : ∀ k ∈ O, waveDot k (v k) = 0) :
    let S : Set PeriodicSourceIndex := {z | z.1.1 ∈ A ∧ z.2.1 ∈ B}
    let a (k : WaveVector) := if k ∈ A then velocityFourierCoeff u k else 0
    let b (k : WaveVector) := if k ∈ B then velocityFourierCoeff u k else 0
    ⟪periodicRestrictedConvectionSourceTest zero_lt_one O hO v S,
      normalizedFourierSource hu.1 hu.2.1 zero_lt_one⟫_ℂ =
      ∑ i : Fin 3, ⟪periodicModeSynthesis O (fun k => v k i),
        periodicModeSynthesis O (fun k => fullProjectedConvection a b k i)⟫_ℂ := by
  classical
  intro S a b
  let c := velocityFourierCoeff u
  let J (D : Finset WaveVector) : Finset PeriodicSourceIndex :=
    (D.product (Finset.univ : Finset (Fin 3))).product (D.product (Finset.univ : Finset (Fin 3)))
  let cut (D : Finset WaveVector) (x : WaveVector → ComplexVelocity) (k : WaveVector) :=
    if k ∈ D then x k else 0
  let P (x y : WaveVector → ComplexVelocity) := ∑ i : Fin 3, ⟪periodicModeSynthesis O (fun k => v k i),
    periodicModeSynthesis O (fun k => fullProjectedConvection x y k i)⟫_ℂ
  have hc : Summable fun k => ‖c k‖ := by
    simpa only [c, waveWeight, pow_zero, one_mul] using summable_weighted_velocityFourierCoeff hu 0
  have ha : Summable fun k => ‖a k‖ := hc.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
    by_cases hk : k ∈ A <;> simp [a, c, hk])
  have hb : Summable fun k => ‖b k‖ := hc.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
    by_cases hk : k ∈ B <;> simp [b, c, hk])
  have hP : Tendsto (fun D => P (cut D a) (cut D b)) atTop (𝓝 (P a b)) := by
    simp only [P, inner_periodicModeSynthesis_eq_modePairing]
    apply tendsto_finset_sum
    intro i _
    apply tendsto_finset_sum
    intro k _
    exact tendsto_const_nhds.mul ((continuous_apply i).continuousAt.tendsto.comp
      (tendsto_projectedConvection_two_restrict a b ha hb k))
  have hJ : Tendsto J atTop atTop := by
    apply tendsto_atTop.mpr
    intro F
    let D := F.image (fun z => z.1.1) ∪ F.image (fun z => z.2.1)
    filter_upwards [eventually_ge_atTop D] with E hE
    intro z hz
    have h₀ : z.1.1 ∈ D := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz)
    have h₁ : z.2.1 ∈ D := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)
    simpa [J] using And.intro (hE h₀) (hE h₁)
  have heq (D : Finset WaveVector) :
      ⟪finitePeriodicSourceTest 1 (J D) (restrictedConvectionSourceKernel O v S),
        normalizedFourierSource hu.1 hu.2.1 zero_lt_one⟫_ℂ = P (cut D a) (cut D b) := by
    have h := inner_finiteRestrictedConvectionSourceTest_eq_mixed hu.1 hu.2.1 hmean D O A B v hv
    simpa only [J, S, P, cut, a, b, ← ite_and] using h
  have hlim := ((tendsto_finitePeriodicSourceTest zero_lt_one _
    (summable_weight_restrictedConvectionSourceKernel O hO v S)).comp hJ).inner (𝕜 := ℂ)
      (tendsto_const_nhds (x := normalizedFourierSource hu.1 hu.2.1 zero_lt_one))
  change Tendsto (fun D => ⟪finitePeriodicSourceTest 1 (J D) (restrictedConvectionSourceKernel O v S),
    normalizedFourierSource hu.1 hu.2.1 zero_lt_one⟫_ℂ) atTop
    (𝓝 ⟪periodicRestrictedConvectionSourceTest zero_lt_one O hO v S,
      normalizedFourierSource hu.1 hu.2.1 zero_lt_one⟫_ℂ) at hlim
  simp_rw [heq] at hlim
  exact tendsto_nhds_unique hlim hP

end NavierStokes
