import PeriodicFiniteSourceTest

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

private def mixedPairEmbedding : ((WaveVector × WaveVector) × (Fin 3 × Fin 3)) ↪ PeriodicSourceIndex :=
  ⟨fun x => ((x.1.2, x.2.1), (x.1.1 - x.1.2, x.2.2)), by
    rintro ⟨⟨k, m⟩, ⟨i, j⟩⟩ ⟨⟨k', m'⟩, ⟨i', j'⟩⟩ h
    obtain ⟨hm, hi, hn, hj⟩ := by simpa only [Prod.mk.injEq, and_assoc] using h
    subst m' i' j'
    have hk : k = k' := by
      calc
        k = (k - m) + m := (sub_add_cancel _ _).symm
        _ = (k' - m) + m := congrArg (· + m) hn
        _ = k' := sub_add_cancel _ _
    rw [hk]⟩

private def mixedPairs (D O : Finset WaveVector) : Finset PeriodicSourceIndex :=
  (((O ×ˢ D).filter fun km => km.1 - km.2 ∈ D) ×ˢ (Finset.univ : Finset (Fin 3 × Fin 3))).map
    mixedPairEmbedding

private theorem mem_mixedPairs_iff {D O : Finset WaveVector} {z : PeriodicSourceIndex} :
    z ∈ mixedPairs D O ↔ z.1.1 ∈ D ∧ z.2.1 ∈ D ∧ z.1.1 + z.2.1 ∈ O := by
  constructor
  · intro hz
    obtain ⟨⟨⟨k, m⟩, i, j⟩, hx, rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨hkm, _⟩ := Finset.mem_product.mp hx
    obtain ⟨hprod, hn⟩ := Finset.mem_filter.mp hkm
    obtain ⟨hk, hm⟩ := Finset.mem_product.mp hprod
    exact ⟨hm, hn, by simpa only [mixedPairEmbedding, Function.Embedding.coeFn_mk, add_sub_cancel] using hk⟩
  · intro ⟨hm, hn, hk⟩
    have hsub : z.1.1 + z.2.1 - z.1.1 = z.2.1 := by abel
    refine Finset.mem_map.mpr ⟨((z.1.1 + z.2.1, z.1.1), (z.1.2, z.2.2)), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hk, hm⟩, hsub.symm ▸ hn⟩,
        Finset.mem_univ _⟩
    · simp only [mixedPairEmbedding, Function.Embedding.coeFn_mk, hsub]

private noncomputable def mixedKernel (v : WaveVector → ComplexVelocity) (z : PeriodicSourceIndex) : ℂ :=
  let k := z.1.1 + z.2.1
  frequencyUnit * (k z.1.2 : ℂ) * (starRingEnd ℂ) (v k z.2.2)

private theorem sum_mixedKernel_eq_convection (D O : Finset WaveVector)
    (a b v : WaveVector → ComplexVelocity) (ha : ∀ k ∉ D, a k = 0) (hb : ∀ k ∉ D, b k = 0)
    (hv : ∀ k ∈ O, waveDot k (v k) = 0) :
    (∑ z ∈ mixedPairs D O, a z.1.1 z.1.2 * b z.2.1 z.2.2 * mixedKernel v z) =
      ∑ i : Fin 3, ⟪periodicModeSynthesis O (fun k => v k i),
        periodicModeSynthesis O (fun k => fullProjectedConvection a b k i)⟫_ℂ := by
  rw [inner_periodicModeSynthesis_projectedConvection_eq_sum D O a b v ha hv]
  let f (x : (WaveVector × WaveVector) × (Fin 3 × Fin 3)) :=
    a x.1.2 x.2.1 * b (x.1.1 - x.1.2) x.2.2 *
      (frequencyUnit * (x.1.1 x.2.1 : ℂ) * (starRingEnd ℂ) (v x.1.1 x.2.2))
  let P : Finset (Fin 3 × Fin 3) := Finset.univ
  unfold mixedPairs
  rw [Finset.sum_map]
  calc
    _ = ∑ x ∈ ((O ×ˢ D).filter fun km => km.1 - km.2 ∈ D) ×ˢ P, f x := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [mixedPairEmbedding, Function.Embedding.coeFn_mk, mixedKernel, add_sub_cancel, f]
    _ = ∑ x ∈ (O ×ˢ D) ×ˢ P, f x := by
      simp only [Finset.sum_product, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro m _
      by_cases h : k - m ∈ D
      · rw [if_pos h]
      · simp [h, f, hb _ h]
    _ = _ := by
      simp only [P, Finset.sum_product, f]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro m _
      rw [← Finset.univ_product_univ, Finset.sum_product, waveDot]
      simp only [Finset.mul_sum, Finset.sum_mul]
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- The padded physical source kernel transposes the two mixed input
    sections separately, preserving their order in the convection term. -/
theorem sum_fullConvectionSourceKernel_eq_mixed_convection (D O : Finset WaveVector)
    (a b v : WaveVector → ComplexVelocity) (ha : ∀ k ∉ D, a k = 0) (hb : ∀ k ∉ D, b k = 0)
    (hv : ∀ k ∈ O, waveDot k (v k) = 0) :
    let J := (D.product (Finset.univ : Finset (Fin 3))).product (D.product (Finset.univ : Finset (Fin 3)))
    (∑ z ∈ J, a z.1.1 z.1.2 * b z.2.1 z.2.2 * fullConvectionSourceKernel O v z) =
      ∑ i : Fin 3, ⟪periodicModeSynthesis O (fun k => v k i),
        periodicModeSynthesis O (fun k => fullProjectedConvection a b k i)⟫_ℂ := by
  classical
  intro J
  have hJ : mixedPairs D O = J.filter (fun z => z.1.1 + z.2.1 ∈ O) := by
    ext z
    rcases z with ⟨⟨k, i⟩, ⟨l, j⟩⟩
    simp [mem_mixedPairs_iff, J, and_assoc]
  rw [← sum_mixedKernel_eq_convection D O a b v ha hb hv, hJ, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : z.1.1 + z.2.1 ∈ O
  · simp only [fullConvectionSourceKernel, Set.indicator_of_mem
      (show z ∈ {z | z.1.1 + z.2.1 ∈ O} from hz), if_pos hz]
    rfl
  · simp [fullConvectionSourceKernel, hz]

end NavierStokes
