import PeriodicAffineHighDerivativeFrameBound
import PeriodicAffineHighKernelBundleBound
import PeriodicAffineHighDerivativeEnergy
import AffineCompactGradientSupBound

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

/-- The portion of a bilinear kernel above the cutoff on either input. -/
noncomputable def largeInputSourceKernel (R : ℝ) (H : PeriodicSourceIndex → ℂ) :
    PeriodicSourceIndex → ℂ :=
  {z : PeriodicSourceIndex | R ≤ max (frequencyMagnitude z.1.1) (frequencyMagnitude z.2.1)}.indicator H

set_option maxHeartbeats 4500000 in
/-- A pairwise input restriction is summed by output frequency using its
    convolution bound at each output. -/
theorem sum_periodicSourceKernelWeight_le_restricted_input
    (eligible : WaveVector → WaveVector → Prop) (J : Finset PeriodicSourceIndex)
    (H : PeriodicSourceIndex → ℂ) (Z : WaveVector → ℝ)
    (hH : ∀ z, ‖H z‖ ≤ Z (z.1.1 + z.2.1)) (C : WaveVector → ℝ)
    (hC : ∀ k (D : Finset WaveVector), (∀ m ∈ D, eligible m (k - m)) →
      (∑ m ∈ D, (frequencyMagnitude m ^ 2)⁻¹ * (frequencyMagnitude (k - m) ^ 2)⁻¹) ≤ C k) :
    (∑ z ∈ J, periodicSourceKernelWeight ({z : PeriodicSourceIndex | eligible z.1.1 z.2.1}.indicator H) z) ≤
      ∑ k ∈ J.image (fun z => z.1.1 + z.2.1), 9 * (Z k ^ 2 * C k) := by
  classical
  let out (z : PeriodicSourceIndex) := z.1.1 + z.2.1
  let tail := J.filter (fun z => eligible z.1.1 z.2.1)
  let O := J.image out
  let weight := periodicSourceKernelWeight H
  let P : Finset (Fin 3 × Fin 3) := Finset.univ
  have htail : (∑ z ∈ J, periodicSourceKernelWeight ({z : PeriodicSourceIndex | eligible z.1.1 z.2.1}.indicator H) z) =
      ∑ z ∈ tail, weight z := by
    rw [show tail = J.filter (fun z => eligible z.1.1 z.2.1) from rfl, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : eligible z.1.1 z.2.1
    · rw [if_pos hz]
      have hzmem : z ∈ {q : PeriodicSourceIndex | eligible q.1.1 q.2.1} := hz
      simp only [Set.indicator_of_mem hzmem, weight, periodicSourceKernelWeight]
    · rw [if_neg hz]
      have hzmem : z ∉ {q : PeriodicSourceIndex | eligible q.1.1 q.2.1} := hz
      simp only [Set.indicator_of_notMem hzmem, periodicSourceKernelWeight,
        norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div]
  have hfiber (k : WaveVector) :
      (∑ z ∈ tail.filter (fun z => out z = k), weight z) ≤ 9 * (Z k ^ 2 * C k) := by
    let Jk := tail.filter (fun z => out z = k)
    let D := Jk.image fun z => z.1.1
    let e : PeriodicSourceIndex ↪ (WaveVector × (Fin 3 × Fin 3)) × WaveVector :=
      ⟨fun z => ((z.1.1, z.1.2, z.2.2), z.2.1), by
        rintro ⟨⟨m, i⟩, ⟨n, j⟩⟩ ⟨⟨m', i'⟩, ⟨n', j'⟩⟩ h
        obtain ⟨⟨hm, hi, hj⟩, hn⟩ := by simpa only [Prod.mk.injEq] using h
        simp only [hm, hi, hj, hn]⟩
    let W (m : WaveVector) := (frequencyMagnitude m ^ 2)⁻¹ * (frequencyMagnitude (k - m) ^ 2)⁻¹
    have hD (m : WaveVector) (hm : m ∈ D) : eligible m (k - m) := by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hm
      have heq : k - z.1.1 = z.2.1 := by
        rw [← (Finset.mem_filter.mp hz).2]
        dsimp only [out]
        abel
      rw [heq]
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2
    let enc : (WaveVector × (Fin 3 × Fin 3)) ↪
        (WaveVector × (Fin 3 × Fin 3)) × WaveVector :=
      ⟨fun x => (x, k - x.1), fun _ _ h => congrArg Prod.fst h⟩
    have hsub : Jk.map e ⊆ (D ×ˢ P).map enc := by
      intro v hv
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hv
      have heq : k - z.1.1 = z.2.1 := by
        rw [← (Finset.mem_filter.mp hz).2]
        dsimp only [out]
        abel
      exact Finset.mem_map.mpr ⟨(z.1.1, z.1.2, z.2.2),
        Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hz, Finset.mem_univ _⟩,
        by simp only [e, enc, Function.Embedding.coeFn_mk, heq]⟩
    let f (v : (WaveVector × (Fin 3 × Fin 3)) × WaveVector) := Z k ^ 2 * W v.1.1
    have hterm (z : PeriodicSourceIndex) (hz : z ∈ Jk) : weight z ≤ f (e z) := by
      have houtput := (Finset.mem_filter.mp hz).2
      have heq : k - z.1.1 = z.2.1 := by rw [← houtput]; dsimp only [out]; abel
      have hm : ‖H z‖ ≤ Z k := (hH z).trans_eq (congrArg Z houtput)
      change periodicSourceKernelWeight H z ≤ Z k ^ 2 * W z.1.1
      simp only [W, heq, periodicSourceKernelWeight, div_eq_mul_inv, mul_inv_rev]
      rw [mul_comm ((frequencyMagnitude z.2.1 ^ 2)⁻¹)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hm 2) (by positivity)
    calc
      _ ≤ ∑ v ∈ Jk.map e, f v := by rw [Finset.sum_map]; exact Finset.sum_le_sum hterm
      _ ≤ ∑ v ∈ (D ×ˢ P).map enc, f v :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => by dsimp only [f, W]; positivity)
      _ = 9 * (Z k ^ 2 * ∑ m ∈ D, W m) := by
        rw [Finset.sum_map, Finset.sum_product]
        simp only [f, enc, Function.Embedding.coeFn_mk, Finset.sum_const, nsmul_eq_mul]
        have hp : (P.card : ℝ) = 9 := by norm_num [P, Fintype.card_prod, Fintype.card_fin]
        rw [hp, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 9 * (Z k ^ 2 * C k) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hC k D hD) (sq_nonneg _)) (by norm_num)
  have hpart : (∑ z ∈ tail, weight z) =
      ∑ k ∈ O, ∑ z ∈ tail.filter (fun z => out z = k), weight z :=
    (Finset.sum_fiberwise_of_maps_to
      (fun z hz => Finset.mem_image_of_mem out ((Finset.mem_filter.mp hz).1)) weight).symm
  rw [htail, hpart]
  exact Finset.sum_le_sum fun k _ => hfiber k

/-- A source with one large input uses the unweighted square energy of its
    output profile, with one inverse power of the physical input cutoff. -/
theorem sum_periodicSourceKernelWeight_largeInput_le
    {R : ℝ} (hR : 1 ≤ R) (J : Finset PeriodicSourceIndex)
    (H : PeriodicSourceIndex → ℂ) (Z : WaveVector → ℝ)
    (hH : ∀ z, ‖H z‖ ≤ Z (z.1.1 + z.2.1)) :
    (∑ z ∈ J, periodicSourceKernelWeight (largeInputSourceKernel R H) z) ≤
      (180 / R) * ∑ k ∈ J.image (fun z => z.1.1 + z.2.1), Z k ^ 2 := by
  refine (sum_periodicSourceKernelWeight_le_restricted_input
    (fun m n => R ≤ max (frequencyMagnitude m) (frequencyMagnitude n)) J H Z hH
    (fun _ => 20 / R) (fun k D hD => sum_inv_frequency_sq_convolution_le_of_large_input D k hR hD)).trans_eq ?_
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [div_eq_mul_inv, div_eq_mul_inv]
  ring

set_option maxHeartbeats 4500000 in
/-- Affine one-cell sampling bounds the part of the actual convection test
    with either physical input above the cutoff. -/
theorem exists_affineHighDerivativeKernel_largeInput_bound
    {scale cutoff : ℝ} (hscale : 0 < scale) (hcutoff : 1 ≤ cutoff)
    (e : Space ≃L[ℝ] Space) (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (center corner : Space) {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ)
    (hcore : tsupport Ψ ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    (S : Set WaveVector) (j i : Fin 3) :
    let F := affineHighDerivativeProfile scale e Ψ j i
    let H := largeInputSourceKernel cutoff (affineHighDerivativeKernel scale e center Ψ S j i)
    ∃ hk : Summable (periodicSourceKernelWeight H),
      ‖periodicSourceTest zero_lt_one H hk‖ ^ 2 ≤
        (180 * scale ^ 3 / cutoff) * ∫ y, ‖F y‖ ^ 2 := by
  classical
  intro F H
  let Z (k : WaveVector) := ‖affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center F k‖
  have hF : Continuous F := continuous_affineHighDerivativeProfile scale e hΨ j i
  have hFcore := (tsupport_affineHighDerivativeProfile_subset scale e Ψ j i).trans hcore
  have hH (z : PeriodicSourceIndex) :
      ‖affineHighDerivativeKernel scale e center Ψ S j i z‖ ≤ Z (z.1.1 + z.2.1) := by
    by_cases hz : z.1.1 ∈ S ∧ z.1.2 = j ∧ z.2.2 = i
    · simp [affineHighDerivativeKernel, Z, F, hz]
    · simp [affineHighDerivativeKernel, Z, hz]
  have hfinite (J : Finset PeriodicSourceIndex) :
      (∑ z ∈ J, periodicSourceKernelWeight H z) ≤ (180 * scale ^ 3 / cutoff) * ∫ y, ‖F y‖ ^ 2 := by
    calc
      _ ≤ (180 / cutoff) * ∑ k ∈ J.image (fun z => z.1.1 + z.2.1), Z k ^ 2 :=
        sum_periodicSourceKernelWeight_largeInput_le hcutoff J _ Z hH
      _ ≤ (180 / cutoff) * (scale ^ 3 * ∫ y, ‖F y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (sum_sq_affineScalarFourierTest_le hscale e hdet center corner hF hFcore _) (by positivity)
      _ = _ := by rw [div_eq_mul_inv, div_eq_mul_inv]; ring
  have hk : Summable (periodicSourceKernelWeight H) :=
    summable_of_sum_le (fun z => by unfold periodicSourceKernelWeight; positivity) hfinite
  refine ⟨hk, ?_⟩
  simpa only [norm_sq_periodicSourceTest, one_pow, one_mul] using hk.tsum_le_of_sum_le hfinite

set_option maxHeartbeats 7000000 in
/-- Large input work of the original affine test uses its spatial
    derivative energy directly, with constants independent of the
    volume of the chart cutoff. -/
theorem exists_affineSelectedLargeInput_gradientEnergy_le
    {scale E A : ℝ} (hscale : 1 ≤ scale) (hA : 1 ≤ A) (hE : 0 ≤ E)
    (e : Space ≃L[ℝ] Space) (he : ‖e.toContinuousLinearMap‖ ≤ E)
    (hei : ‖e.symm.toContinuousLinearMap‖ ≤ E)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1) (center corner : Space)
    {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) (hc : HasCompactSupport Ψ)
    (hcore : tsupport Ψ ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    (S : Set WaveVector) (I : Finset (Fin 3 × Fin 3)) :
    let C := 180 * (3 * ‖spatialTranspose‖ * E ^ 2) ^ 2 / A
    let kernel (j i : Fin 3) :=
      largeInputSourceKernel (A * scale) (affineHighDerivativeKernel scale e center Ψ S j i)
    ∃ hk : ∀ j i, Summable (periodicSourceKernelWeight (kernel j i)),
      let G : PhysicalPeriodicSource :=
        ∑ q ∈ I, periodicSourceTest zero_lt_one (kernel q.1 q.2) (hk q.1 q.2)
      scale ^ 2 * ‖G‖ ^ 2 ≤ (I.card : ℝ) ^ 2 * C * ∫ y, ‖fderiv ℝ Ψ y‖ ^ 2 := by
  classical
  intro C kernel
  have hApos : 0 < A := zero_lt_one.trans_le hA
  have hscalePos : 0 < scale := zero_lt_one.trans_le hscale
  have hCut : 1 ≤ A * scale := hA.trans (le_mul_of_one_le_right hApos.le hscale)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hPsiInt : Integrable (fun y => ‖fderiv ℝ Ψ y‖ ^ 2) := by
    apply ((hΨ.continuous_fderiv one_ne_zero).norm.pow 2).integrable_of_hasCompactSupport
    exact (hc.fderiv ℝ).mono' (fun y hy => by
      by_contra hn
      exact hy (by simp [image_eq_zero_of_notMem_tsupport hn]))
  have hgradNonneg : 0 ≤ ∫ y, ‖fderiv ℝ Ψ y‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  let U := Real.sqrt (∫ y, ‖fderiv ℝ Ψ y‖ ^ 2)
  have hU : 0 ≤ U := Real.sqrt_nonneg _
  have hsingle (j i : Fin 3) := exists_affineHighDerivativeKernel_largeInput_bound hscalePos hCut e hdet
    center corner hΨ hcore S j i
  choose hk hbound using hsingle
  refine ⟨hk, ?_⟩
  let G (q : Fin 3 × Fin 3) : PhysicalPeriodicSource :=
    periodicSourceTest zero_lt_one (kernel q.1 q.2) (hk q.1 q.2)
  have hpoint (q : Fin 3 × Fin 3) (_ : q ∈ I) : scale ^ 2 * ‖G q‖ ^ 2 ≤ C * U ^ 2 := by
    rw [show U ^ 2 = ∫ y, ‖fderiv ℝ Ψ y‖ ^ 2 from Real.sq_sqrt hgradNonneg]
    let F := affineHighDerivativeProfile scale e Ψ q.1 q.2
    let B := 3 * ‖scale⁻¹ • e.symm (basis q.1)‖ *
      ‖spatialTranspose (scale⁻¹ • e.toContinuousLinearMap) (basis q.2)‖
    let Q := (3 * ‖spatialTranspose‖ * E ^ 2) ^ 2
    have hframe : scale ^ 4 * B ^ 2 ≤ Q :=
      affineHighDerivative_frame_factor_le hscale hE e he hei q.1 q.2
    have hFint : Integrable (fun y => ‖F y‖ ^ 2) := by
      have hcF : HasCompactSupport F := hc.of_isClosed_subset (isClosed_tsupport F)
        (tsupport_affineHighDerivativeProfile_subset scale e Ψ q.1 q.2)
      apply ((continuous_affineHighDerivativeProfile scale e hΨ q.1 q.2).norm.pow 2).integrable_of_hasCompactSupport
      exact hcF.mono' (fun y hy => by
        by_contra hn
        have hz : F y = 0 := image_eq_zero_of_notMem_tsupport hn
        exact hy (by change ‖F y‖ ^ 2 = 0; simp [hz]))
    have hprofile : (∫ y, ‖F y‖ ^ 2) ≤ B ^ 2 * ∫ y, ‖fderiv ℝ Ψ y‖ ^ 2 := by
      rw [← integral_const_mul]
      apply integral_mono hFint (hPsiInt.const_mul _)
      intro y
      have h := norm_affineHighDerivativeProfile_le scale e Ψ q.1 q.2 y
      exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by change (B * _) ^ 2 = _; ring)
    have hcoeff : 0 ≤ 180 * scale ^ 3 / (A * scale) := by positivity
    calc
      _ ≤ scale ^ 2 * ((180 * scale ^ 3 / (A * scale)) * ∫ y, ‖F y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hbound q.1 q.2) (sq_nonneg _)
      _ ≤ scale ^ 2 * ((180 * scale ^ 3 / (A * scale)) * (B ^ 2 * ∫ y, ‖fderiv ℝ Ψ y‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprofile hcoeff) (sq_nonneg _)
      _ = (180 / A) * (scale ^ 4 * B ^ 2) * ∫ y, ‖fderiv ℝ Ψ y‖ ^ 2 := by
        field_simp [hApos.ne', hscalePos.ne']
      _ ≤ (180 / A) * Q * ∫ y, ‖fderiv ℝ Ψ y‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hframe (by positivity)) hgradNonneg
      _ = _ := by dsimp only [C, Q]; ring
  simpa only [U, Real.sq_sqrt hgradNonneg] using
    scaled_norm_finite_bundle_sq_le I G (zero_le_one.trans hscale) hC hU hpoint

set_option maxHeartbeats 4500000 in
/-- The high-advector test above physical input radius `A * scale` has a
    squared source bound smaller by the factor `A⁻¹`. -/
theorem exists_affineSelectedLargeInput_scaledGradient_bound
    {scale E D U A : ℝ} (hscale : 1 ≤ scale) (hA : 1 ≤ A) (hE : 0 ≤ E)
    (hD : 0 ≤ D) (hU : 0 ≤ U)
    (e : Space ≃L[ℝ] Space) (he : ‖e.toContinuousLinearMap‖ ≤ E)
    (hei : ‖e.symm.toContinuousLinearMap‖ ≤ E)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1) (center corner : Space)
    {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) (hc : HasCompactSupport Ψ)
    (hcore : tsupport Ψ ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    (K : Set Space) (hK : IsCompact K) (hKm : MeasurableSet K) (hΨK : tsupport Ψ ⊆ K)
    (hgrad : ∀ y, ‖fderiv ℝ Ψ y‖ ≤ D * U)
    (S : Set WaveVector) (I : Finset (Fin 3 × Fin 3)) :
    let V := (volume K).toReal
    let C := 180 * (3 * ‖spatialTranspose‖ * E ^ 2) ^ 2 * V * D ^ 2 / A
    let kernel (j i : Fin 3) :=
      largeInputSourceKernel (A * scale) (affineHighDerivativeKernel scale e center Ψ S j i)
    ∃ hk : ∀ j i, Summable (periodicSourceKernelWeight (kernel j i)),
      let G : PhysicalPeriodicSource :=
        ∑ q ∈ I, periodicSourceTest zero_lt_one (kernel q.1 q.2) (hk q.1 q.2)
      scale ^ 2 * ‖G‖ ^ 2 ≤ (I.card : ℝ) ^ 2 * C * U ^ 2 := by
  intro V C kernel
  obtain ⟨hk, hEnergy⟩ := exists_affineSelectedLargeInput_gradientEnergy_le
    hscale hA hE e he hei hdet center corner hΨ hc hcore S I
  refine ⟨hk, hEnergy.trans ?_⟩
  have hInt : (∫ y, ‖fderiv ℝ Ψ y‖ ^ 2) ≤ V * (D * U) ^ 2 :=
    integral_sq_fderiv_le_support_volume hΨ hc K hK hKm hΨK (mul_nonneg hD hU) hgrad
  calc
    _ ≤ (I.card : ℝ) ^ 2 * (180 * (3 * ‖spatialTranspose‖ * E ^ 2) ^ 2 / A) * (V * (D * U) ^ 2) :=
      mul_le_mul_of_nonneg_left hInt (by positivity)
    _ = _ := by dsimp only [C]; ring

#print axioms exists_affineSelectedLargeInput_gradientEnergy_le
#print axioms exists_affineSelectedLargeInput_scaledGradient_bound

end NavierStokes
