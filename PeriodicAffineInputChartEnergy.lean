import PeriodicAffineCutoffAdjointSmallInput
import PeriodicAffineHighReceiverCell
import PeriodicAffineCutoffFixedIntervalSource
import PeriodicAffineSmoothInputDissipation

/-!
# Input frequency tails of an affine chart test

The small-input bound uses the receiver's square energy. The large-input
bound uses the square energy of its spatial derivative.
-/

open MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace

namespace NavierStokes

private theorem norm_frequencyUnit_mul_component_le (q : WaveVector) (j : Fin 3) :
    ‖frequencyUnit * (q j : ℂ)‖ ≤ frequencyMagnitude q := by
  have h : |(q j : ℝ)| ≤ Real.sqrt (waveLengthSq q) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [sq_abs, Real.sq_sqrt (waveLengthSq_nonneg q)]
    exact Finset.single_le_sum (fun i _ => sq_nonneg (q i : ℝ)) (Finset.mem_univ j)
  rw [norm_mul, norm_frequencyUnit, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left h (by positivity)

set_option maxHeartbeats 4000000 in
/-- Integration by parts cancels the output derivative against the inverse
    output frequency in the small-input estimate. The remaining debit is
    governed by the receiver's square energy on its same physical cell. -/
theorem exists_affineHighDerivativeKernel_smallInput_receiverEnergy_le
    {scale M : ℝ} (hscale : 0 < scale) (hM : 1 ≤ M)
    (e : Space ≃L[ℝ] Space) (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (center corner : Space) {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) (hcomp : HasCompactSupport Ψ)
    (hcore : tsupport Ψ ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    (S : Set WaveVector) (j i : Fin 3) :
    let H := smallInputSourceKernel M (affineHighDerivativeKernel scale e center Ψ S j i)
    ∃ hk : Summable (periodicSourceKernelWeight H),
      ‖periodicSourceTest zero_lt_one H hk‖ ^ 2 ≤
        (720 * M * scale⁻¹ ^ 3) * ∫ y, |e (Ψ y) i| ^ 2 := by
  classical
  intro H
  let W (n m : WaveVector) := min (frequencyMagnitude n) (frequencyMagnitude m) ≤ M ∧ n + m ≠ 0
  let v (q : WaveVector) := affineHighOutputReceiver scale e center Ψ q i
  let Z (q : WaveVector) := frequencyMagnitude q * ‖v q‖
  let C (q : WaveVector) := 80 * M / frequencyMagnitude q ^ 2
  have hH (z : PeriodicSourceIndex) :
      ‖affineHighDerivativeKernel scale e center Ψ S j i z‖ ≤ Z (z.1.1 + z.2.1) := by
    by_cases hz : z.1.1 ∈ S ∧ z.1.2 = j ∧ z.2.2 = i
    · simp only [affineHighDerivativeKernel, Set.indicator_apply, Set.mem_setOf_eq, if_pos hz]
      rw [affineScalarFourierTest_affineHighDerivativeProfile_eq_receiver scale e center hΨ hcomp,
        norm_mul, norm_neg, norm_star]
      exact mul_le_mul_of_nonneg_right (norm_frequencyUnit_mul_component_le (z.1.1 + z.2.1) j) (norm_nonneg _)
    · simp only [affineHighDerivativeKernel, Set.indicator_apply, Set.mem_setOf_eq, if_neg hz, norm_zero]
      exact mul_nonneg (frequencyMagnitude_nonneg _) (norm_nonneg _)
  have hC (q : WaveVector) (D : Finset WaveVector) (hD : ∀ n ∈ D, W n (q - n)) :
      (∑ n ∈ D, (frequencyMagnitude n ^ 2)⁻¹ * (frequencyMagnitude (q - n) ^ 2)⁻¹) ≤ C q := by
    by_cases hq : q = 0
    · have hD₀ : D = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun n hn =>
        (hD n hn).2 (by rw [add_comm, sub_add_cancel, hq])
      simp [hD₀, hq, C, frequencyMagnitude, waveLengthSq]
    · exact sum_inv_frequency_sq_convolution_le_of_small_input D hq hM fun n hn => (hD n hn).1
  have hFinite (T : Finset PeriodicSourceIndex) :
      (∑ z ∈ T, periodicSourceKernelWeight H z) ≤
        (720 * M * scale⁻¹ ^ 3) * ∫ y, |e (Ψ y) i| ^ 2 := by
    let O := T.image fun z => z.1.1 + z.2.1
    calc
      _ ≤ ∑ q ∈ O, 9 * (Z q ^ 2 * C q) :=
        sum_periodicSourceKernelWeight_le_restricted_input W T _ Z hH C hC
      _ ≤ (720 * M) * ∑ q ∈ O, ‖v q‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun q _ => ?_
        by_cases hq : q = 0
        · simp [Z, C, hq, frequencyMagnitude, waveLengthSq]
          positivity
        have hqpos : 0 < frequencyMagnitude q :=
          mul_pos (mul_pos (by norm_num) Real.pi_pos) (Real.sqrt_pos.mpr (waveLengthSq_pos hq))
        dsimp only [Z, C]
        apply le_of_eq
        field_simp [hqpos.ne']
        ring
      _ ≤ (720 * M) * (scale⁻¹ ^ 3 * ∫ y, |e (Ψ y) i| ^ 2) := mul_le_mul_of_nonneg_left
        (sum_sq_norm_affineHighOutputReceiver_apply_le hscale e hdet center corner hΨ.continuous hcore O i)
        (mul_nonneg (by norm_num) (zero_le_one.trans hM))
      _ = _ := by ring
  have hk : Summable (periodicSourceKernelWeight H) :=
    summable_of_sum_le (fun z => by unfold periodicSourceKernelWeight; positivity) hFinite
  refine ⟨hk, ?_⟩
  simpa only [norm_sq_periodicSourceTest, one_pow, one_mul] using hk.tsum_le_of_sum_le hFinite

/-- The small-input debit applies to the original signed source bundle
    and uses only the chart L² energy of the cutoff receiver. -/
theorem affineHighDerivativeSource_smallInput_receiverEnergy_le
    {scale M : ℝ} (hscale : 0 < scale) (hM : 1 ≤ M)
    (e : Space ≃L[ℝ] Space) (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (center corner : Space) {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) (hcomp : HasCompactSupport Ψ)
    (hcore : tsupport Ψ ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    (S : Set WaveVector) (g : PhysicalPeriodicSource)
    (hg : AffineHighDerivativeSourceBundle scale e center Ψ S g) :
    scale ^ 2 * ‖cutoffL2 (measurableSet_physicalSmallInputSet M) g‖ ^ 2 ≤
      (58320 * (M / scale)) * (∑ i : Fin 3, ∫ y, |e (Ψ y) i| ^ 2) := by
  classical
  obtain ⟨hk, rfl⟩ := hg
  let I : Finset (Fin 3 × Fin 3) := Finset.univ
  let H (q : Fin 3 × Fin 3) := affineHighDerivativeKernel scale e center Ψ S q.1 q.2
  let L := physicalSmallInputSet M
  let Energy := ∑ i : Fin 3, ∫ y, |e (Ψ y) i| ^ 2
  let B := (720 * M * scale⁻¹ ^ 3) * Energy
  have he (i : Fin 3) : 0 ≤ ∫ y, |e (Ψ y) i| ^ 2 := integral_nonneg fun y => sq_nonneg _
  have hB : 0 ≤ B := mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => he i)
  choose hSmall hBound using fun q : Fin 3 × Fin 3 =>
    exists_affineHighDerivativeKernel_smallInput_receiverEnergy_le hscale hM e hdet center corner hΨ hcomp hcore S q.1 q.2
  have hK (q : Fin 3 × Fin 3) : smallInputSourceKernel M (H q) = L.indicator (H q) :=
    smallInput_affineHighDerivativeKernel_eq_cutoff M scale e center hΨ hcomp S q.1 q.2
  let hTail (q : Fin 3 × Fin 3) : Summable (periodicSourceKernelWeight (L.indicator (H q))) := hK q ▸ hSmall q
  let T (q : Fin 3 × Fin 3) := periodicSourceTest zero_lt_one (L.indicator (H q)) (hTail q)
  have hT (q : Fin 3 × Fin 3) : ‖T q‖ ≤ Real.sqrt B := by
    have hTerm : T q = periodicSourceTest zero_lt_one (smallInputSourceKernel M (H q)) (hSmall q) := by
      unfold T
      congr 1
      exact (hK q).symm
    rw [hTerm]
    have h := (hBound q).trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun i _ => he i) (Finset.mem_univ q.2)) (by positivity))
    simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt h
  have hSum : ‖∑ q ∈ I, T q‖ ≤ 9 * Real.sqrt B := by
    calc
      _ ≤ ∑ q ∈ I, ‖T q‖ := norm_sum_le _ _
      _ ≤ ∑ _q ∈ I, Real.sqrt B := Finset.sum_le_sum fun q _ => hT q
      _ = _ := by simp [I, Fintype.card_prod, Fintype.card_fin]
  change scale ^ 2 * ‖cutoffL2 (measurableSet_physicalSmallInputSet M)
    (∑ q ∈ I, periodicSourceTest zero_lt_one (H q) (hk q.1 q.2))‖ ^ 2 ≤ _
  rw [cutoffL2_periodicSourceTest_one_finset_indicator I _ H (fun q => hk q.1 q.2) hTail]
  calc
    _ ≤ scale ^ 2 * (9 * Real.sqrt B) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hSum 2) (sq_nonneg _)
    _ = _ := by
      rw [mul_pow, Real.sq_sqrt hB]
      dsimp only [B, Energy]
      field_simp [hscale.ne']; ring

/-- The original source's large-input projection uses the chart's actual
    derivative energy. Polarization contributes only a fixed factor. -/
theorem affineHighDerivativeSource_largeInput_gradientEnergy_le
    {scale A E : ℝ} (hscale : 1 ≤ scale) (hA : 1 ≤ A) (hE : 0 ≤ E)
    (e : Space ≃L[ℝ] Space) (he : ‖e.toContinuousLinearMap‖ ≤ E)
    (hei : ‖e.symm.toContinuousLinearMap‖ ≤ E)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (center corner : Space) {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) (hcomp : HasCompactSupport Ψ)
    (hcore : tsupport Ψ ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    (S : Set WaveVector) (g : PhysicalPeriodicSource)
    (hg : AffineHighDerivativeSourceBundle scale e center Ψ S g) :
    scale ^ 2 * ‖cutoffL2 (measurableSet_physicalLargeInputSet (A * scale)) g‖ ^ 2 ≤
      81 * (180 * (3 * ‖spatialTranspose‖ * E ^ 2) ^ 2 / A) * ∫ y, ‖fderiv ℝ Ψ y‖ ^ 2 := by
  obtain ⟨hk, rfl⟩ := hg
  let I : Finset (Fin 3 × Fin 3) := Finset.univ
  obtain ⟨hLarge, h⟩ := exists_affineSelectedLargeInput_gradientEnergy_le
    hscale hA hE e he hei hdet center corner hΨ hcomp hcore S I
  let H (q : Fin 3 × Fin 3) := affineHighDerivativeKernel scale e center Ψ S q.1 q.2
  change scale ^ 2 * ‖cutoffL2 (measurableSet_physicalLargeInputSet (A * scale))
    (∑ q ∈ I, periodicSourceTest zero_lt_one (H q) (hk q.1 q.2))‖ ^ 2 ≤ _
  rw [cutoffL2_periodicSourceTest_one_finset_largeInput I _ H (fun q => hk q.1 q.2) (fun q => hLarge q.1 q.2)]
  have hCard : (I.card : ℝ) ^ 2 = 81 := by norm_num [I, Fintype.card_prod, Fintype.card_fin]
  simpa only [hCard] using h

local instance : IsScalarTower ℝ ℂ PhysicalPeriodicSource := IsScalarTower.restrictScalars ℝ ℂ _

set_option maxHeartbeats 4200000 in
/-- The actual two-sided smooth input debit uses only chart receiver and
    derivative energies. Neither constant depends on cutoff support volume. -/
theorem SolvesOn.abs_integral_smoothInput_sourceError_le_dissipation_of_chartEnergy
    {T ν r s origin A M E B₀ B₁ amp k : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T)
    (scale : ℝˣ) (hscale : 1 ≤ (scale : ℝ)) (hA : 1 ≤ A) (hM : 1 ≤ M) (hE : 0 ≤ E)
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hamp : 0 ≤ amp) (hk : 0 < k)
    (a : WaveVector → ℝ) (ha : ∀ q, a q ∈ Icc (0 : ℝ) 1)
    (hGate : ∀ q, q ≠ 0 → 4 * M ≤ frequencyMagnitude q → frequencyMagnitude q ≤ A * (scale : ℝ) → a q = 1)
    (e : ℝ → Space ≃L[ℝ] Space) (center corner : ℝ → Space) (cell : Space)
    {W : Type*} [NormedAddCommGroup W] (w : ℝ → W) (θ : ℝ → Space → Space)
    (S : Set WaveVector) (g : ℝ → PhysicalPeriodicSource) :
    let I := Icc (normalizedTime scale origin r) (normalizedTime scale origin s)
    (∀ τ ∈ I, ‖w τ‖ ≤ amp) →
    (∀ τ ∈ I, ‖(e τ).toContinuousLinearMap‖ ≤ E ∧ ‖(e τ).symm.toContinuousLinearMap‖ ≤ E) →
    (∀ τ ∈ I, LinearMap.det (e τ).toLinearEquiv.toLinearMap = 1) →
    (∀ τ ∈ I, ContDiff ℝ 1 (θ τ) ∧ HasCompactSupport (θ τ)) →
    (∀ τ ∈ I, tsupport (θ τ) ⊆ affinePosition (scale : ℝ) (center τ) (e τ) ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner τ i) (corner τ i + 1)}) →
    (∀ τ ∈ I, (∑ i : Fin 3, ∫ y, |e τ (θ τ y) i| ^ 2) ≤ B₀ * ‖w τ‖ ^ 2) →
    (∀ τ ∈ I, (∫ y, ‖fderiv ℝ (θ τ) y‖ ^ 2) ≤ B₁ * ‖w τ‖ ^ 2) →
    (∀ τ ∈ I, AffineHighDerivativeSourceBundle (scale : ℝ) (e τ) (center τ) (θ τ) S (g τ)) →
    let F := normalizedFourierSourceAt hu zero_lt_one 0
    let G (t : ℝ) := k • ((((scale : ℝ) : ℂ) ^ 2) • g (normalizedTime scale origin t))
    let GRet (t : ℝ) := physicalSourceRealMultiplier (retainedInputPairWeight a)
      (retainedInputPairWeight_mem_Icc ha) (G t)
    let C₁ := 81 * (180 * (3 * ‖spatialTranspose‖ * E ^ 2) ^ 2) * B₁
    let C₂ := 58320 * B₀
    ∀ hG : MemLp G 2 (ownershipTimeMeasure r s),
      (∃ hRet : MemLp GRet 2 (ownershipTimeMeasure r s), ‖hRet.toLp GRet‖ ≤ ‖hG.toLp G‖) ∧
      ν * |(∫ t in Ioc r s, (⟪G t, F t⟫_ℂ).re) - ∫ t in Ioc r s, (⟪GRet t, F t⟫_ℂ).re| ≤
        (k * (scale : ℝ) * amp * (Real.sqrt (C₁ / A) + Real.sqrt (4 * M / (scale : ℝ) * C₂))) *
          (dissipationMeasure T ν cell u (Ioc r s)).toReal := by
  intro I hCap hFrame hdet hθ hCell hNorm hDeriv hSource F G GRet C₁ C₂ hG
  have hScalePos : 0 < (scale : ℝ) := zero_lt_one.trans_le hscale
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  have hApos : 0 < A := zero_lt_one.trans_le hA
  have h₁ : 0 ≤ C₁ / A := div_nonneg (by dsimp only [C₁]; positivity) hApos.le
  have h₂ : 0 ≤ 4 * M / (scale : ℝ) * C₂ := by dsimp only [C₂]; positivity
  have hLarge (τ : ℝ) (hτ : τ ∈ I) :
      (scale : ℝ) ^ 2 * ‖cutoffL2 (measurableSet_physicalLargeInputSet (A * scale)) (g τ)‖ ^ 2 ≤
        (C₁ / A) * ‖w τ‖ ^ 2 := by
    calc
      _ ≤ 81 * (180 * (3 * ‖spatialTranspose‖ * E ^ 2) ^ 2 / A) * ∫ y, ‖fderiv ℝ (θ τ) y‖ ^ 2 :=
        affineHighDerivativeSource_largeInput_gradientEnergy_le hscale hA hE (e τ) (hFrame τ hτ).1
          (hFrame τ hτ).2 (hdet τ hτ) (center τ) (corner τ) (hθ τ hτ).1 (hθ τ hτ).2
          (hCell τ hτ) S (g τ) (hSource τ hτ)
      _ ≤ 81 * (180 * (3 * ‖spatialTranspose‖ * E ^ 2) ^ 2 / A) * (B₁ * ‖w τ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hDeriv τ hτ) (by positivity)
      _ = _ := by dsimp only [C₁]; ring
  have hSmall (τ : ℝ) (hτ : τ ∈ I) :
      (scale : ℝ) ^ 2 * ‖cutoffL2 (measurableSet_physicalSmallInputSet (4 * M)) (g τ)‖ ^ 2 ≤
        (4 * M / (scale : ℝ) * C₂) * ‖w τ‖ ^ 2 := by
    calc
      _ ≤ (58320 * (4 * M / (scale : ℝ))) * (∑ i : Fin 3, ∫ y, |e τ (θ τ y) i| ^ 2) :=
        affineHighDerivativeSource_smallInput_receiverEnergy_le hScalePos (by linarith) (e τ) (hdet τ hτ)
          (center τ) (corner τ) (hθ τ hτ).1 (hθ τ hτ).2 (hCell τ hτ) S (g τ) (hSource τ hτ)
      _ ≤ (58320 * (4 * M / (scale : ℝ))) * (B₀ * ‖w τ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hNorm τ hτ) (by positivity)
      _ = _ := by dsimp only [C₂]; ring
  exact hu.abs_integral_smoothInput_sourceError_le_dissipation hν hr hrs hs scale hscale hMpos
    h₁ h₂ hamp hk a ha hGate w g hCap hLarge hSmall cell hG

end NavierStokes
