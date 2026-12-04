import PeriodicCoreAdjoint
import PeriodicFiniteSourceTest
import OwnershipVelocityParent
import PeriodicConvectionSynthesis

/-!
# Source transposition through the periodic core filter

Both inputs of the retained quadratic term pass through the core filter.
Taking the adjoint in the two input indices transposes that term back to
the original Fourier source. The square sum of the test coefficients is
controlled by the Hilbert norms of the input filters.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

section Kernel

variable {ι : Type*} [Fintype ι]

/-- The bilinear form with source coefficients in the conjugate convention
    used by the complex Hilbert pairing. -/
noncomputable def fourierKernelForm (H : ι → ι → ℂ) (x y : EuclideanSpace ℂ ι) : ℂ :=
  ∑ i, ∑ j, (starRingEnd ℂ) (H i j) * x.ofLp i * y.ofLp j

private noncomputable def fourierKernelAdjointLeft (P : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (H : ι → ι → ℂ) (i j : ι) : ℂ :=
  (P.adjoint (WithLp.toLp 2 (fun k => H k j))).ofLp i

private noncomputable def fourierKernelAdjointRight (P : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (H : ι → ι → ℂ) (i j : ι) : ℂ :=
  (P.adjoint (WithLp.toLp 2 (fun k => H i k))).ofLp j

/-- Pull back the two input slots of a Fourier source test. The kernel is
    written in the convention that the pairing conjugates its coefficients. -/
noncomputable def fourierKernelPullback (P Q : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (H : ι → ι → ℂ) : ι → ι → ℂ :=
  fourierKernelAdjointRight Q (fourierKernelAdjointLeft P H)

private theorem fourierKernelForm_adjointLeft (P : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (H : ι → ι → ℂ) (x y : EuclideanSpace ℂ ι) :
    fourierKernelForm (fourierKernelAdjointLeft P H) x y = fourierKernelForm H (P x) y := by
  unfold fourierKernelForm
  rw [Finset.sum_comm]
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  congr 1
  have h := ContinuousLinearMap.adjoint_inner_left P x (WithLp.toLp 2 (fun i => H i j) : EuclideanSpace ℂ ι)
  simpa only [PiLp.inner_apply, RCLike.inner_apply', WithLp.ofLp_toLp, fourierKernelAdjointLeft] using h.symm

private theorem fourierKernelForm_adjointRight (P : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (H : ι → ι → ℂ) (x y : EuclideanSpace ℂ ι) :
    fourierKernelForm (fourierKernelAdjointRight P H) x y = fourierKernelForm H x (P y) := by
  unfold fourierKernelForm
  apply Finset.sum_congr rfl
  intro i _
  have h := ContinuousLinearMap.adjoint_inner_left P y (WithLp.toLp 2 (H i) : EuclideanSpace ℂ ι)
  simp only [PiLp.inner_apply, RCLike.inner_apply', fourierKernelAdjointRight] at h ⊢
  calc
    _ = x.ofLp i * ∑ j, (starRingEnd ℂ) ((P.adjoint (WithLp.toLp 2 (H i) : EuclideanSpace ℂ ι)).ofLp j) * y.ofLp j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ = x.ofLp i * ∑ j, (starRingEnd ℂ) (H i j) * (P y).ofLp j := congrArg (x.ofLp i * ·) h
    _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring

theorem fourierKernelForm_pullback (P Q : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (H : ι → ι → ℂ) (x y : EuclideanSpace ℂ ι) :
    fourierKernelForm (fourierKernelPullback P Q H) x y = fourierKernelForm H (P x) (Q y) := by
  unfold fourierKernelPullback
  rw [fourierKernelForm_adjointRight, fourierKernelForm_adjointLeft]

private theorem norm_adjoint_apply_le_of_norm_le_one (P : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (hP : ‖P‖ ≤ 1) (v : EuclideanSpace ℂ ι) : ‖P.adjoint v‖ ≤ ‖v‖ := by
  refine (P.adjoint.le_opNorm v).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map P]
  exact mul_le_of_le_one_left (norm_nonneg _) hP

/-- Pullback by two contractions does not increase the square sum of the
    kernel. The two estimates act on columns and rows respectively. -/
theorem fourierKernelPullback_sqNorm_le (P Q : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (hP : ‖P‖ ≤ 1) (hQ : ‖Q‖ ≤ 1) (H : ι → ι → ℂ) :
    (∑ i, ∑ j, ‖fourierKernelPullback P Q H i j‖ ^ 2) ≤ ∑ i, ∑ j, ‖H i j‖ ^ 2 := by
  calc
    _ ≤ ∑ i, ∑ j, ‖fourierKernelAdjointLeft P H i j‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      let v : EuclideanSpace ℂ ι := WithLp.toLp 2 (fourierKernelAdjointLeft P H i)
      have h := pow_le_pow_left₀ (norm_nonneg _) (norm_adjoint_apply_le_of_norm_le_one Q hQ v) 2
      simpa only [EuclideanSpace.norm_sq_eq, fourierKernelPullback, fourierKernelAdjointRight, v,
        WithLp.ofLp_toLp] using h
    _ ≤ _ := by
      rw [Finset.sum_comm]
      nth_rw 2 [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro j _
      let v : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun i => H i j)
      have h := pow_le_pow_left₀ (norm_nonneg _) (norm_adjoint_apply_le_of_norm_le_one P hP v) 2
      simpa only [EuclideanSpace.norm_sq_eq, fourierKernelAdjointLeft, v, WithLp.ofLp_toLp] using h

end Kernel

attribute [local instance] periodicSignalL2_isScalarTower

private theorem periodicCoreModeFilter_complex_smul (O : Finset WaveVector) (p₀ p₂ : WaveVector → ℝ)
    (Q C : PeriodicSignalL2 →L[ℂ] PeriodicSignalL2) (d : ℂ) (x : ModeState O) :
    let P := periodicCoreModeFilter O (periodicCoreSignalFilter O p₀ p₂ (Q.restrictScalars ℝ) (C.restrictScalars ℝ))
    P (d • x) = d • P x := by
  intro P
  have hmode (k : WaveVector) : modeValue O (d • x) k = d • modeValue O x k := by
    by_cases hk : k ∈ O <;> simp [modeValue, hk]
  have hs (j : Fin 3) : periodicModeSynthesis O (fun n => modeValue O (d • x) n j) =
      d • periodicModeSynthesis O (fun n => modeValue O x n j) := by
    simp only [periodicModeSynthesis, hmode, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
  ext1 k
  change periodicCoreModeFilter O (periodicCoreSignalFilter O p₀ p₂ (Q.restrictScalars ℝ) (C.restrictScalars ℝ)) (d • x) k =
    d • periodicCoreModeFilter O (periodicCoreSignalFilter O p₀ p₂ (Q.restrictScalars ℝ) (C.restrictScalars ℝ)) x k
  rw [periodicCoreModeFilter_apply, periodicCoreModeFilter_apply]
  simp only [periodicCoreSignalFilter_apply, hs, map_smul]
  exact (periodicLerayModeLinear k.1).map_smul d _

/-- The four periodic core stages and the outer Leray projection as one
    complex-linear map on the section energy space. -/
noncomputable def periodicCoreComplexFilter (O : Finset WaveVector) (p₀ p₂ : WaveVector → ℝ)
    (Q C : PeriodicSignalL2 →L[ℂ] PeriodicSignalL2) : PeriodicCoreEnergySpace O →L[ℂ] PeriodicCoreEnergySpace O :=
  let E := periodicCoreEnergyEquiv O
  let P := periodicCoreModeFilter O (periodicCoreSignalFilter O p₀ p₂ (Q.restrictScalars ℝ) (C.restrictScalars ℝ))
  LinearMap.toContinuousLinearMap
    ({ toFun := fun x => E (P (E.symm x))
       map_add' := fun x y => by simp only [map_add]
       map_smul' := fun d x => by
         have hx : E.symm (d • x) = d • E.symm x := by funext k i; rfl
         change E (P (E.symm (d • x))) = d • E (P (E.symm x))
         rw [hx, periodicCoreModeFilter_complex_smul O p₀ p₂ Q C d (E.symm x)]
         ext ⟨k, i⟩
         rfl } : PeriodicCoreEnergySpace O →ₗ[ℂ] PeriodicCoreEnergySpace O)

theorem periodicCoreComplexFilter_apply (O : Finset WaveVector) (p₀ p₂ : WaveVector → ℝ)
    (Q C : PeriodicSignalL2 →L[ℂ] PeriodicSignalL2) (x : PeriodicCoreEnergySpace O) :
    periodicCoreComplexFilter O p₀ p₂ Q C x = periodicCoreEnergyEquiv O
      (periodicCoreModeFilter O (periodicCoreSignalFilter O p₀ p₂ (Q.restrictScalars ℝ) (C.restrictScalars ℝ))
        ((periodicCoreEnergyEquiv O).symm x)) := rfl

set_option maxHeartbeats 1200000 in
/-- The actual core filter is contractive in the same energy norm as the
    backward adjoint. The final Leray projection also preserves the bound. -/
theorem norm_periodicCoreComplexFilter_le_one (O : Finset WaveVector) (p₀ p₂ : WaveVector → ℝ)
    (Q C : PeriodicSignalL2 →L[ℂ] PeriodicSignalL2)
    (hp₀ : ∀ k ∈ O, |p₀ k| ≤ 1) (hp₂ : ∀ k ∈ O, |p₂ k| ≤ 1) (hQ : ‖Q‖ ≤ 1) (hC : ‖C‖ ≤ 1) :
    ‖periodicCoreComplexFilter O p₀ p₂ Q C‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  rw [one_mul]
  let E := periodicCoreEnergyEquiv O
  let x := E.symm z
  let P := periodicCoreModeFilter O (periodicCoreSignalFilter O p₀ p₂ (Q.restrictScalars ℝ) (C.restrictScalars ℝ))
  let a (i : Fin 3) := periodicModeSynthesis O (fun k => modeValue O x k i)
  let g (i : Fin 3) := periodicCoreOperator O p₀ p₂ Q C (a i)
  have happly (F : PeriodicSignalL2 →L[ℂ] PeriodicSignalL2) (hF : ‖F‖ ≤ 1) (f : PeriodicSignalL2) : ‖F f‖ ≤ ‖f‖ :=
    (F.le_opNorm f).trans (mul_le_of_le_one_left (norm_nonneg _) hF)
  have hg (i : Fin 3) : ‖g i‖ ≤ ‖a i‖ := by
    exact (happly _ (norm_periodicFourierBandCLM_le O p₂ zero_le_one hp₂) _).trans
      ((happly _ hQ _).trans ((happly _ hC _).trans (happly _ (norm_periodicFourierBandCLM_le O p₀ zero_le_one hp₀) _)))
  have hsum (b : WaveVector → ℝ) : (∑ k : {n // n ∈ O}, b k.1) = ∑ k ∈ O, b k := by
    classical
    rw [show (Finset.univ : Finset {n // n ∈ O}) = O.attach by ext k; simp, Finset.sum_attach]
  have hword (k : {n // n ∈ O}) : P x k = lerayMode k.1 (fun i => periodicModeFunctional k.1 (g i)) := by
    simp only [P, periodicCoreModeFilter_apply, periodicCoreSignalFilter_apply, g, a]
  rw [periodicCoreComplexFilter_apply]
  change ‖E (P x)‖ ≤ ‖z‖
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have hz : E x = z := E.apply_symm_apply z
  rw [← hz]
  change ‖periodicCoreEnergyEquiv O (P x)‖ ^ 2 ≤ ‖periodicCoreEnergyEquiv O x‖ ^ 2
  rw [norm_sq_periodicCoreEnergyEquiv, norm_sq_periodicCoreEnergyEquiv]
  calc
    _ ≤ ∑ k : {n // n ∈ O}, ∑ i : Fin 3, ‖periodicModeFunctional k.1 (g i)‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro k _
      rw [hword k]
      exact sum_sq_norm_lerayMode_le k.1 _
    _ ≤ ∑ i : Fin 3, ‖a i‖ ^ 2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro i _
      rw [hsum (fun k => ‖periodicModeFunctional k (g i)‖ ^ 2)]
      exact (sum_norm_sq_periodicModeFunctional_le O (g i)).trans (pow_le_pow_left₀ (norm_nonneg _) (hg i) 2)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      change ‖periodicModeSynthesis O (fun k => modeValue O x k i)‖ ^ 2 = _
      rw [norm_sq_periodicModeSynthesis, ← hsum (fun k => ‖modeValue O x k i‖ ^ 2)]
      exact Finset.sum_congr rfl fun k _ => congrArg (fun b : ComplexVelocity => ‖b i‖ ^ 2)
        (modeValue_of_mem (a := x) k.2)

private abbrev SectionIndex (O : Finset WaveVector) := {k // k ∈ O} × Fin 3

private def coreSourceIndex (O : Finset WaveVector) : SectionIndex O × SectionIndex O ↪ PeriodicSourceIndex :=
  ⟨fun z => ((z.1.1.1, z.1.2), (z.2.1.1, z.2.2)), by
    rintro ⟨⟨k, i⟩, ⟨l, j⟩⟩ ⟨⟨k', i'⟩, ⟨l', j'⟩⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨⟨Subtype.ext h.1.1, h.1.2⟩, ⟨Subtype.ext h.2.1, h.2.2⟩⟩⟩

private def coreSourceSupport (O : Finset WaveVector) : Finset PeriodicSourceIndex :=
  Finset.univ.map (coreSourceIndex O)

private theorem mem_coreSourceSupport {O : Finset WaveVector} {z : PeriodicSourceIndex} :
    z ∈ coreSourceSupport O ↔ z.1.1 ∈ O ∧ z.2.1 ∈ O := by
  constructor
  · intro hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hz
    exact ⟨i.1.1.2, i.2.1.2⟩
  · rintro ⟨h₀, h₁⟩
    exact Finset.mem_map.mpr ⟨((⟨z.1.1, h₀⟩, z.1.2), (⟨z.2.1, h₁⟩, z.2.2)), Finset.mem_univ _, rfl⟩

private theorem sum_coreSourceSupport {M : Type*} [AddCommMonoid M] (O : Finset WaveVector)
    (f : PeriodicSourceIndex → M) :
    (∑ z ∈ coreSourceSupport O, f z) = ∑ i : SectionIndex O, ∑ j : SectionIndex O, f (coreSourceIndex O (i, j)) := by
  rw [coreSourceSupport, Finset.sum_map, Fintype.sum_prod_type]

private noncomputable def coreBaseDensity (O : Finset WaveVector) (v : WaveVector → ComplexVelocity)
    (i j : SectionIndex O) : ℂ :=
  (starRingEnd ℂ) (fullConvectionSourceKernel O v (coreSourceIndex O (i, j)))

private noncomputable def coreConvectionKernel (O : Finset WaveVector)
    (P : PeriodicCoreEnergySpace O →L[ℂ] PeriodicCoreEnergySpace O) (v : WaveVector → ComplexVelocity)
    (z : PeriodicSourceIndex) : ℂ :=
  if hi : z.1.1 ∈ O then if hj : z.2.1 ∈ O then
    (starRingEnd ℂ) (fourierKernelPullback P P (coreBaseDensity O v) (⟨z.1.1, hi⟩, z.1.2) (⟨z.2.1, hj⟩, z.2.2))
  else 0 else 0

private theorem coreConvectionKernel_apply (O : Finset WaveVector)
    (P : PeriodicCoreEnergySpace O →L[ℂ] PeriodicCoreEnergySpace O) (v : WaveVector → ComplexVelocity)
    (i j : SectionIndex O) :
    coreConvectionKernel O P v (coreSourceIndex O (i, j)) =
      (starRingEnd ℂ) (fourierKernelPullback P P (coreBaseDensity O v) i j) := by
  simp only [coreConvectionKernel, coreSourceIndex, Function.Embedding.coeFn_mk, dif_pos i.1.2, dif_pos j.1.2]

/-- A physical Fourier source test with the same core filter on both input
    slots of the internal convection. -/
noncomputable def periodicCoreConvectionSourceTest (scale : ℝ) (O : Finset WaveVector)
    (P : PeriodicCoreEnergySpace O →L[ℂ] PeriodicCoreEnergySpace O) (v : WaveVector → ComplexVelocity) :=
  finitePeriodicSourceTest scale (coreSourceSupport O) (coreConvectionKernel O P v)

/-- Fourier coefficients of the two-input core source test. -/
noncomputable def periodicCoreSourceKernel (O : Finset WaveVector)
    (P : PeriodicCoreEnergySpace O →L[ℂ] PeriodicCoreEnergySpace O)
    (v : WaveVector → ComplexVelocity) : PeriodicSourceIndex → ℂ :=
  coreConvectionKernel O P v

theorem periodicCoreSourceKernel_apply_of_mem (O : Finset WaveVector)
    (P : PeriodicCoreEnergySpace O →L[ℂ] PeriodicCoreEnergySpace O)
    (v : WaveVector → ComplexVelocity) (i : PeriodicSourceIndex)
    (h₀ : i.1.1 ∈ O) (h₁ : i.2.1 ∈ O) :
    periodicCoreSourceKernel O P v i =
      (starRingEnd ℂ) (fourierKernelPullback P P
        (fun x y => (starRingEnd ℂ) (fullConvectionSourceKernel O v ((x.1.1, x.2), (y.1.1, y.2))))
        (⟨i.1.1, h₀⟩, i.1.2) (⟨i.2.1, h₁⟩, i.2.2)) := by
  simp only [periodicCoreSourceKernel, coreConvectionKernel, dif_pos h₀, dif_pos h₁]
  rfl

/-- An explicit finite representation, with a kernel depending on both
    filtered input slots, for time-dependent source tests. -/
theorem periodicCoreConvectionSourceTest_eq_finite (scale : ℝ) (O : Finset WaveVector)
    (P : PeriodicCoreEnergySpace O →L[ℂ] PeriodicCoreEnergySpace O) (v : WaveVector → ComplexVelocity) :
    periodicCoreConvectionSourceTest scale O P v =
      finitePeriodicSourceTest scale
        ((O.product (Finset.univ : Finset (Fin 3))).product
          (O.product (Finset.univ : Finset (Fin 3)))) (periodicCoreSourceKernel O P v) := by
  unfold periodicCoreConvectionSourceTest periodicCoreSourceKernel
  congr 1
  ext z
  rcases z with ⟨⟨k, i⟩, ⟨l, j⟩⟩
  simp [mem_coreSourceSupport]

/-- Both input indices of the transposed core test lie in the core band.
    The filter may mix modes within that band, so this statement does not
    impose a support condition on the sum of the two input frequencies. -/
theorem periodicCoreConvectionSourceTest_exists_finite (scale : ℝ) (O : Finset WaveVector)
    (P : PeriodicCoreEnergySpace O →L[ℂ] PeriodicCoreEnergySpace O) (v : WaveVector → ComplexVelocity) :
    ∃ H : PeriodicSourceIndex → ℂ,
      periodicCoreConvectionSourceTest scale O P v =
        finitePeriodicSourceTest scale
          ((O.product (Finset.univ : Finset (Fin 3))).product
            (O.product (Finset.univ : Finset (Fin 3)))) H := by
  refine ⟨coreConvectionKernel O P v, ?_⟩
  unfold periodicCoreConvectionSourceTest
  congr 1
  ext z
  rcases z with ⟨⟨k, i⟩, ⟨l, j⟩⟩
  simp [mem_coreSourceSupport]

private theorem coreBaseDensity_pairing (O : Finset WaveVector) (v : WaveVector → ComplexVelocity)
    (hv : ∀ k ∈ O, waveDot k (v k) = 0) (x : PeriodicCoreEnergySpace O) :
    let a := modeValue O ((periodicCoreEnergyEquiv O).symm x)
    fourierKernelForm (coreBaseDensity O v) x x = periodicBandPairing O v (fullProjectedConvection a a) := by
  intro a
  rw [periodicBandPairing_eq_inner, ← sum_fullConvectionSourceKernel_eq_convection O O a v
    (fun _ hk => modeValue_of_notMem (a := (periodicCoreEnergyEquiv O).symm x) hk) hv]
  have hJ : coreSourceSupport O = (O.product (Finset.univ : Finset (Fin 3))).product
      (O.product (Finset.univ : Finset (Fin 3))) := by
    ext z
    rcases z with ⟨⟨k, i⟩, ⟨l, j⟩⟩
    simp [mem_coreSourceSupport]
  rw [← hJ, sum_coreSourceSupport]
  unfold fourierKernelForm
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have ha (i : SectionIndex O) : a i.1.1 i.2 = x.ofLp i :=
    congrArg (fun y : ComplexVelocity => y i.2) (modeValue_of_mem (a := (periodicCoreEnergyEquiv O).symm x) i.1.2)
  simp only [coreBaseDensity, Complex.conj_conj, coreSourceIndex, Function.Embedding.coeFn_mk, ha]
  ring

/-- Testing the original periodic source recovers the convection of the
    filtered velocity, with the pressure projection accounted for by the
    solenoidal output test. -/
theorem inner_periodicCoreConvectionSourceTest_normalizedFourierSource {u : Space → Space}
    (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) (hper : PeriodicField u) {scale : ℝ} (hscale : 0 < scale)
    (O : Finset WaveVector) (hO : 0 ∉ O) (P : PeriodicCoreEnergySpace O →L[ℂ] PeriodicCoreEnergySpace O)
    (v : WaveVector → ComplexVelocity) (hv : ∀ k ∈ O, waveDot k (v k) = 0) :
    let x := periodicCoreEnergyEquiv O (fun k => velocityFourierCoeff u k)
    let a := modeValue O ((periodicCoreEnergyEquiv O).symm (P x))
    ⟪periodicCoreConvectionSourceTest scale O P v, normalizedFourierSource hu hper hscale⟫_ℂ =
      periodicBandPairing O v (fullProjectedConvection a a) := by
  intro x a
  have hJ (z : PeriodicSourceIndex) (hz : z ∈ coreSourceSupport O) : z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 := by
    obtain ⟨h₁, h₂⟩ := mem_coreSourceSupport.mp hz
    exact ⟨fun h => hO (h ▸ h₁), fun h => hO (h ▸ h₂)⟩
  rw [periodicCoreConvectionSourceTest, inner_finitePeriodicSourceTest_normalizedFourierSource hu hper hscale _ hJ,
    sum_coreSourceSupport, ← coreBaseDensity_pairing O v hv (P x), ← fourierKernelForm_pullback]
  unfold fourierKernelForm
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change x.ofLp i * x.ofLp j * coreConvectionKernel O P v (coreSourceIndex O (i, j)) = _
  rw [coreConvectionKernel_apply]
  ring

/-- The physical source pairing for the actual moving core stages, evaluated
    at a fixed time with their current symbols. -/
theorem inner_periodicCoreConvectionSourceTest_of_coreFilter {u : Space → Space}
    (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) (hper : PeriodicField u) {scale : ℝ} (hscale : 0 < scale)
    (O : Finset WaveVector) (hO : 0 ∉ O) (p₀ p₂ : WaveVector → ℝ)
    (Q C : PeriodicSignalL2 →L[ℂ] PeriodicSignalL2) (v : WaveVector → ComplexVelocity)
    (hv : ∀ k ∈ O, waveDot k (v k) = 0) :
    let P := periodicCoreComplexFilter O p₀ p₂ Q C
    let a := modeValue O (periodicCoreModeFilter O
      (periodicCoreSignalFilter O p₀ p₂ (Q.restrictScalars ℝ) (C.restrictScalars ℝ))
      (fun k => velocityFourierCoeff u k))
    ⟪periodicCoreConvectionSourceTest scale O P v, normalizedFourierSource hu hper hscale⟫_ℂ =
      periodicBandPairing O v (fullProjectedConvection a a) := by
  simpa only [periodicCoreComplexFilter_apply, ContinuousLinearEquiv.symm_apply_apply] using
    inner_periodicCoreConvectionSourceTest_normalizedFourierSource hu hper hscale O hO
      (periodicCoreComplexFilter O p₀ p₂ Q C) v hv

/-- On an annular section, the two gradient weights are comparable before
    and after the core filter. The bound is independent of the number of
    Fourier modes, and depends on the normalized annular edges. -/
theorem norm_sq_periodicCoreConvectionSourceTest_le {scale ρ R B : ℝ}
    (hscale : 0 < scale) (hρ : 0 < ρ) (hR : 0 < R)
    (O : Finset WaveVector) (hO : 0 ∉ O)
    (hlo : ∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k) (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale)
    (P : PeriodicCoreEnergySpace O →L[ℂ] PeriodicCoreEnergySpace O) (hP : ‖P‖ ≤ 1)
    (v : WaveVector → ComplexVelocity) (hv : scale ^ 3 * (∑ k ∈ O, ‖v k‖ ^ 2) ≤ B ^ 2) :
    ‖periodicCoreConvectionSourceTest scale O P v‖ ^ 2 ≤ (R / ρ) ^ 4 * (360 * R * B ^ 2) := by
  let J := coreSourceSupport O
  let K := coreConvectionKernel O P v
  let H := fullConvectionSourceKernel O v
  let ω (z : PeriodicSourceIndex) := frequencyMagnitude z.1.1 ^ 2 * frequencyMagnitude z.2.1 ^ 2
  let lo := (ρ * scale) ^ 4
  let hi := (R * scale) ^ 4
  have hlo₀ : 0 < lo := by dsimp only [lo]; positivity
  have hJ (z : PeriodicSourceIndex) (hz : z ∈ J) : z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 := by
    obtain ⟨h₁, h₂⟩ := mem_coreSourceSupport.mp hz
    exact ⟨fun h => hO (h ▸ h₁), fun h => hO (h ▸ h₂)⟩
  have hω (z : PeriodicSourceIndex) (hz : z ∈ J) : lo ≤ ω z ∧ ω z ≤ hi := by
    obtain ⟨h₁, h₂⟩ := mem_coreSourceSupport.mp hz
    have he (d : ℝ) : d ^ 4 = d ^ 2 * d ^ 2 := by ring
    dsimp only [lo, hi, ω]
    rw [he (ρ * scale), he (R * scale)]
    exact ⟨mul_le_mul (pow_le_pow_left₀ (by positivity) (hlo _ h₁) 2)
        (pow_le_pow_left₀ (by positivity) (hlo _ h₂) 2) (sq_nonneg _) (sq_nonneg _),
      mul_le_mul (pow_le_pow_left₀ (frequencyMagnitude_nonneg _) (hhi _ h₁) 2)
        (pow_le_pow_left₀ (frequencyMagnitude_nonneg _) (hhi _ h₂) 2) (sq_nonneg _) (sq_nonneg _)⟩
  have hPullback : (∑ z ∈ J, ‖K z‖ ^ 2) ≤ ∑ z ∈ J, ‖H z‖ ^ 2 := by
    dsimp only [J]
    rw [sum_coreSourceSupport, sum_coreSourceSupport]
    simpa only [coreBaseDensity, K, H, coreConvectionKernel_apply, Complex.norm_conj] using
      fourierKernelPullback_sqNorm_le P P hP hP (coreBaseDensity O v)
  have hUpper : (∑ z ∈ J, ‖K z‖ ^ 2 / ω z) ≤ (∑ z ∈ J, ‖K z‖ ^ 2) / lo := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun z hz => div_le_div_of_nonneg_left (sq_nonneg _) hlo₀ (hω z hz).1
  have hLower : (∑ z ∈ J, ‖H z‖ ^ 2) ≤ hi * (∑ z ∈ J, ‖H z‖ ^ 2 / ω z) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro z hz
    have hzω := hlo₀.trans_le (hω z hz).1
    calc
      ‖H z‖ ^ 2 = ω z * (‖H z‖ ^ 2 / ω z) := by field_simp [hzω.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (hω z hz).2 (div_nonneg (sq_nonneg _) hzω.le)
  have hBase : ‖finitePeriodicSourceTest scale J H‖ ^ 2 ≤ 360 * R * B ^ 2 := by
    refine (norm_sq_finitePeriodicSourceTest_fullConvectionSourceKernel_le hscale J hJ O hO v).trans ?_
    calc
      _ ≤ 360 * scale ^ 2 * ∑ k ∈ O, (R * scale) * ‖v k‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk =>
          mul_le_mul_of_nonneg_right (hhi k hk) (sq_nonneg _)) (by positivity)
      _ = 360 * R * (scale ^ 3 * ∑ k ∈ O, ‖v k‖ ^ 2) := by rw [← Finset.mul_sum]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hv (by positivity)
  change ‖finitePeriodicSourceTest scale J K‖ ^ 2 ≤ _
  rw [norm_sq_finitePeriodicSourceTest hscale J hJ]
  change scale ^ 2 * (∑ z ∈ J, ‖K z‖ ^ 2 / ω z) ≤ _
  calc
    _ ≤ scale ^ 2 * ((∑ z ∈ J, ‖H z‖ ^ 2) / lo) := mul_le_mul_of_nonneg_left
      (hUpper.trans (div_le_div_of_nonneg_right hPullback hlo₀.le)) (sq_nonneg _)
    _ ≤ scale ^ 2 * ((hi * ∑ z ∈ J, ‖H z‖ ^ 2 / ω z) / lo) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hLower hlo₀.le) (sq_nonneg _)
    _ = (R / ρ) ^ 4 * ‖finitePeriodicSourceTest scale J H‖ ^ 2 := by
      rw [norm_sq_finitePeriodicSourceTest hscale J hJ]
      change _ = (R / ρ) ^ 4 * (scale ^ 2 * ∑ z ∈ J, ‖H z‖ ^ 2 / ω z)
      dsimp only [lo, hi]
      field_simp [hscale.ne', hρ.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hBase (by positivity)

/-- Read the energy adjoint as a physical output profile. The coefficient is
    the product of the velocity and time normalizations in the core equation. -/
noncomputable def periodicCoreSourceProfile (O : Finset WaveVector) (scale : ℝ)
    (z : PeriodicCoreEnergySpace O) (k : WaveVector) : ComplexVelocity :=
  ((-(Real.sqrt scale * scale⁻¹ ^ 2) : ℝ) : ℂ) •
    lerayMode k (modeValue O ((periodicCoreEnergyEquiv O).symm z) k)

theorem waveDot_periodicCoreSourceProfile (O : Finset WaveVector) (scale : ℝ)
    (z : PeriodicCoreEnergySpace O) (k : WaveVector) :
    waveDot k (periodicCoreSourceProfile O scale z k) = 0 := by
  simp only [periodicCoreSourceProfile, waveDot_smul, waveDot_lerayMode, mul_zero]

theorem periodicCoreSourceProfile_energy_le {scale : ℝ} (hscale : 0 < scale)
    (O : Finset WaveVector) (z : PeriodicCoreEnergySpace O) :
    scale ^ 3 * (∑ k ∈ O, ‖periodicCoreSourceProfile O scale z k‖ ^ 2) ≤ ‖z‖ ^ 2 := by
  classical
  let d : ℂ := ((-(Real.sqrt scale * scale⁻¹ ^ 2) : ℝ) : ℂ)
  let x := (periodicCoreEnergyEquiv O).symm z
  have hd : scale ^ 3 * ‖d‖ ^ 2 = 1 := by
    dsimp only [d]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, neg_sq, mul_pow, Real.sq_sqrt hscale.le]
    field_simp [hscale.ne']
  have hv (k : WaveVector) : ‖lerayMode k (modeValue O x k)‖ ^ 2 ≤
      ∑ i : Fin 3, ‖modeValue O x k i‖ ^ 2 := by
    refine le_trans ?_ (sum_sq_norm_lerayMode_le k (modeValue O x k))
    let v := lerayMode k (modeValue O x k)
    have hn : 0 ≤ ∑ i : Fin 3, ‖v i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hb : ‖v‖ ≤ Real.sqrt (∑ i : Fin 3, ‖v i‖ ^ 2) := by
      apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
      intro i
      exact (Real.le_sqrt (norm_nonneg _) hn).mpr
        (Finset.single_le_sum (fun j _ => sq_nonneg ‖v j‖) (Finset.mem_univ i))
    simpa only [Real.sq_sqrt hn] using pow_le_pow_left₀ (norm_nonneg _) hb 2
  calc
    _ = (scale ^ 3 * ‖d‖ ^ 2) * (∑ k ∈ O, ‖lerayMode k (modeValue O x k)‖ ^ 2) := by
      change scale ^ 3 * (∑ k ∈ O, ‖d • lerayMode k (modeValue O x k)‖ ^ 2) = _
      simp only [norm_smul, mul_pow, Finset.mul_sum, mul_assoc]
    _ ≤ ∑ k ∈ O, ∑ i : Fin 3, ‖modeValue O x k i‖ ^ 2 := by
      rw [hd, one_mul]
      exact Finset.sum_le_sum fun k _ => hv k
    _ = ‖z‖ ^ 2 := by
      rw [← (periodicCoreEnergyEquiv O).apply_symm_apply z, norm_sq_periodicCoreEnergyEquiv]
      change (∑ k ∈ O, ∑ i : Fin 3, ‖modeValue O x k i‖ ^ 2) = ∑ k : {k // k ∈ O}, ∑ i : Fin 3, ‖x k i‖ ^ 2
      rw [show (Finset.univ : Finset {k // k ∈ O}) = O.attach by ext; simp, ← Finset.sum_attach O]
      exact Finset.sum_congr rfl fun k _ => by rw [modeValue_of_mem x k.2]

private theorem real_inner_periodicCoreQuadraticModes_eq_pairing (O : Finset WaveVector) (scale : ℝ)
    (P : ModeState O →L[ℝ] ModeState O) (c : WaveVector → ComplexVelocity) (z : PeriodicCoreEnergySpace O) :
    let v := modeValue O (P (fun k => c k))
    ⟪periodicCoreEnergyTransport O scale (periodicCoreQuadraticModes scale P c), z⟫_ℝ =
      (periodicBandPairing O (periodicCoreSourceProfile O scale z) (fullProjectedConvection v v)).re := by
  intro v
  let w := modeValue O ((periodicCoreEnergyEquiv O).symm z)
  let B := fullProjectedConvection v v
  let d : ℝ := -(scale⁻¹ ^ 2)
  have hproject (k : WaveVector) : (∑ i : Fin 3, (starRingEnd ℂ) (lerayMode k (w k) i) * B k i) =
      ∑ i : Fin 3, (starRingEnd ℂ) (w k i) * B k i := by
    have hdiv : waveDot k (B k) = 0 := by
      dsimp only [B]
      rw [fullProjectedConvection_eq_leray, waveDot_lerayMode]
    have h := congrArg (starRingEnd ℂ) (sum_conj_mul_lerayMode_eq_of_solenoidal k (w k) (B k) hdiv)
    simpa only [map_sum, map_mul, Complex.conj_conj, mul_comm (B k _)] using h
  have hquad : periodicBandPairing O w (modeValue O (periodicCoreQuadraticModes scale P c)) =
      (d : ℂ) * periodicBandPairing O w B := by
    unfold periodicBandPairing
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [modeValue_of_mem _ hk]
    apply Finset.sum_congr rfl
    intro i _
    change (starRingEnd ℂ) (w k i) * (-(scale⁻¹ ^ 2 • B k) i) = _
    simp only [Pi.smul_apply, Complex.real_smul, d, Complex.ofReal_neg]
    ring
  have hprofile : periodicBandPairing O (periodicCoreSourceProfile O scale z) B =
      ((Real.sqrt scale * d : ℝ) : ℂ) * periodicBandPairing O w B := by
    have hd : -(Real.sqrt scale * scale⁻¹ ^ 2) = Real.sqrt scale * d := by dsimp [d]; ring
    simp only [periodicBandPairing, periodicCoreSourceProfile, hd, Pi.smul_apply, smul_eq_mul,
      map_mul, Complex.conj_ofReal, mul_assoc, ← Finset.mul_sum, hproject, w]
  rw [real_inner_comm, real_inner_periodicCoreEnergyTransport_eq_pairing, hquad, hprofile]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_assoc]

/-- Transpose the internal term in the core evolution back to the velocity
    source of the original periodic solution. -/
theorem SolvesOn.real_inner_periodicCoreQuadraticModes_eq_source {T ν scale origin τ : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hscale : 0 < scale) (ht : physicalTime scale origin τ ∈ Ico 0 T)
    (O : Finset WaveVector) (hO : 0 ∉ O) (p₀ p₂ : WaveVector → ℝ)
    (Q C : PeriodicSignalL2 →L[ℂ] PeriodicSignalL2) (z : PeriodicCoreEnergySpace O) :
    let P := periodicCoreModeFilter O
      (periodicCoreSignalFilter O p₀ p₂ (Q.restrictScalars ℝ) (C.restrictScalars ℝ))
    let c := velocityFourierCoeff (fun x => u (x, physicalTime scale origin τ))
    let G := periodicCoreConvectionSourceTest scale O (periodicCoreComplexFilter O p₀ p₂ Q C)
      (periodicCoreSourceProfile O scale z)
    ⟪periodicCoreEnergyTransport O scale (periodicCoreQuadraticModes scale P c), z⟫_ℝ =
      (⟪G, normalizedFourierSourceAt hu hscale origin τ⟫_ℂ).re := by
  intro P c G
  rw [real_inner_periodicCoreQuadraticModes_eq_pairing, normalizedFourierSourceAt, dif_pos ht]
  exact congrArg Complex.re (inner_periodicCoreConvectionSourceTest_of_coreFilter _ _ hscale O hO p₀ p₂ Q C
    (periodicCoreSourceProfile O scale z) (fun k _ => waveDot_periodicCoreSourceProfile O scale z k)).symm

/-- The transposed detector inherits the adjoint's norm, with a constant
    determined by the annular edges. -/
theorem norm_periodicCoreConvectionSourceTest_adjoint_le {scale ρ R : ℝ}
    (hscale : 0 < scale) (hρ : 0 < ρ) (hR : 0 < R) (O : Finset WaveVector) (hO : 0 ∉ O)
    (hlo : ∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k) (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale)
    (P : PeriodicCoreEnergySpace O →L[ℂ] PeriodicCoreEnergySpace O) (hP : ‖P‖ ≤ 1)
    (z : PeriodicCoreEnergySpace O) :
    ‖periodicCoreConvectionSourceTest scale O P (periodicCoreSourceProfile O scale z)‖ ≤
      Real.sqrt ((R / ρ) ^ 4 * (360 * R)) * ‖z‖ := by
  have h := norm_sq_periodicCoreConvectionSourceTest_le hscale hρ hR O hO hlo hhi P hP
    (periodicCoreSourceProfile O scale z) (periodicCoreSourceProfile_energy_le hscale O z)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact h.trans_eq (by ring)

/-- A retained internal convection pairing pays physical dissipation on
    the same interval. Both input frequencies are those of the original
    solution, and the detector bound is uniform in the Fourier section. -/
theorem SolvesOn.root_payment_of_periodicCoreQuadraticModes_charge {T ν scale origin r s ρ R d : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hscale : 0 < scale) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T)
    (hρ : 0 < ρ) (hR : 0 < R) (O : Finset WaveVector) (hO : 0 ∉ O)
    (hlo : ∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k) (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale)
    (p₀ p₂ : ℝ → WaveVector → ℝ) (Q C : ℝ → PeriodicSignalL2 →L[ℂ] PeriodicSignalL2)
    (z : ℝ → PeriodicCoreEnergySpace O) (a : Space) :
    let A := normalizedTime scale origin r
    let B := normalizedTime scale origin s
    let P (τ : ℝ) := periodicCoreModeFilter O (periodicCoreSignalFilter O (p₀ τ) (p₂ τ)
      ((Q τ).restrictScalars ℝ) ((C τ).restrictScalars ℝ))
    let c (τ : ℝ) := velocityFourierCoeff (fun x => u (x, physicalTime scale origin τ))
    let W (τ : ℝ) := ⟪periodicCoreEnergyTransport O scale (periodicCoreQuadraticModes scale (P τ) (c τ)), z τ⟫_ℝ
    (∀ τ ∈ Icc A B, ‖periodicCoreComplexFilter O (p₀ τ) (p₂ τ) (Q τ) (C τ)‖ ≤ 1) →
    (∀ τ ∈ Icc A B, ‖z τ‖ ≤ 1) → IntervalIntegrable W volume A B → d ≤ |∫ τ in A..B, W τ| →
    (ν * d / Real.sqrt ((R / ρ) ^ 4 * (360 * R))) * scale⁻¹ ≤ (dissipationMeasure T ν a u (Ioc r s)).toReal := by
  intro A B P c W hP hz hW hcharge
  let I := Ioc A B
  let K := Real.sqrt ((R / ρ) ^ 4 * (360 * R))
  let D := normalizedGradientIntegral scale origin a (fun _ => 0) (fun _ => ContinuousLinearEquiv.refl ℝ Space) u
  have hK : 0 < K := Real.sqrt_pos.mpr (by positivity)
  have hAB : A ≤ B := normalizedTime_monotone scale origin hrs
  have hD : IntegrableOn D I := normalizedGradientIntegral_integrableOn_refl hu.velocitySmooth hscale hr hrs hs a _
  have hbound : ∀ᵐ τ ∂volume.restrict I, ‖W τ‖ ≤ K * D τ := by
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Ioc)] with τ hτ
    have hτ' : τ ∈ Icc A B := Ioc_subset_Icc_self hτ
    have ht := physicalTime_mem_Ico hscale.ne' hr hs hτ'
    let F := normalizedFourierSourceAt hu hscale origin τ
    let G := periodicCoreConvectionSourceTest scale O (periodicCoreComplexFilter O (p₀ τ) (p₂ τ) (Q τ) (C τ))
      (periodicCoreSourceProfile O scale (z τ))
    have he : W τ = (⟪G, F⟫_ℂ).re :=
      hu.real_inner_periodicCoreQuadraticModes_eq_source hscale ht O hO (p₀ τ) (p₂ τ) (Q τ) (C τ) (z τ)
    have hG : ‖G‖ ≤ K := (norm_periodicCoreConvectionSourceTest_adjoint_le hscale hρ hR O hO hlo hhi _
      (hP τ hτ') (z τ)).trans (mul_le_of_le_one_right hK.le (hz τ hτ'))
    rw [he, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul hG (norm_normalizedFourierSourceAt hu hscale ht a (fun _ => 0)).le (norm_nonneg _) hK.le))
  have hmass : d ≤ ‖∫ τ in I, W τ‖ := by
    simpa only [Real.norm_eq_abs, intervalIntegral.integral_of_le hAB] using hcharge
  have hscaling : (∫ τ in I, D τ) = scale * ((dissipationMeasure T ν a u (Ioc r s)).toReal / ν) :=
    normalizedDissipation_integral_eq_refl hu.velocitySmooth hν hscale hr hrs hs a _
  simpa only [one_mul, K] using root_payment_of_work_charge hν hK zero_lt_one hscale
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hAB).mp hW) hD hbound hmass (by rw [one_mul, hscaling])

set_option maxHeartbeats 1800000 in
/-- At the actual half-frontier crossing the internal convection outcome
    charges the physical interval selected by the adjoint. The reset and
    residual outcomes retain the same witnesses as the crossing theorem. -/
theorem SolvesOn.exists_periodic_core_backward_crossing_with_payment {T ν scale origin r s ρ R frontier cap : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hscale : 0 < scale) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T)
    (hρ : 0 < ρ) (hR : 0 < R) (hfrontier : 0 < frontier) (hcap : 0 < cap)
    (O : Finset WaveVector) (hO : 0 ∉ O)
    (hlo : ∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k) (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale)
    (p₀ p₂ p'₀ p'₂ : ℝ → WaveVector → ℝ)
    (Q C : ℝ → PeriodicSignalL2 →L[ℂ] PeriodicSignalL2) (Q' C' : ℝ → PeriodicSignalL2 →L[ℝ] PeriodicSignalL2)
    (φ : PeriodicCoreEnergySpace O) (hφ : ‖φ‖ = 1) (base : Space) :
    let a := normalizedTime scale origin r
    let b := normalizedTime scale origin s
    let J := Icc a b
    let Qℝ (t : ℝ) := (Q t).restrictScalars ℝ
    let Cℝ (t : ℝ) := (C t).restrictScalars ℝ
    let G (t : ℝ) := periodicCoreSignalFilter O (p₀ t) (p₂ t) (Qℝ t) (Cℝ t)
    let G' (t : ℝ) := periodicCoreSignalFilter O (p₀ t) (p'₂ t) (Qℝ t) (Cℝ t) +
      periodicCoreSignalFilter O (p₀ t) (p₂ t) (Q' t) (Cℝ t) + periodicCoreSignalFilter O (p₀ t) (p₂ t) (Qℝ t) (C' t) +
      periodicCoreSignalFilter O (p'₀ t) (p₂ t) (Qℝ t) (Cℝ t)
    let P (t : ℝ) := periodicCoreModeFilter O (G t)
    let P' (t : ℝ) := periodicCoreModeFilter O (G' t)
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, physicalTime scale origin t))
    let E := periodicCoreEnergyTransport O scale
    let y (t : ℝ) := E (P t (fun k => c t k))
    let f (t : ℝ) := E (periodicCoreQuadraticModes scale (P t) (c t))
    let res (j : Fin 8) (t : ℝ) := E (periodicCoreResidualModes ν scale (P t) (P' t) (c t) j)
    let A := periodicCoreEnergyViscosity O ν scale
    let κ := ν * ρ ^ 2
    let K := Real.sqrt ((R / ρ) ^ 4 * (360 * R))
    (∀ t ∈ J, ∀ k ∈ O, HasDerivWithinAt (fun q => p₀ q k) (p'₀ t k) J t ∧
      HasDerivWithinAt (fun q => p₂ q k) (p'₂ t k) J t) →
    (∀ t ∈ J, HasDerivWithinAt Qℝ (Q' t) J t ∧ HasDerivWithinAt Cℝ (C' t) J t) →
    ContinuousOn P' J → (∀ t ∈ J, ‖periodicCoreComplexFilter O (p₀ t) (p₂ t) (Q t) (C t)‖ ≤ 1) →
    (∀ t ∈ J, ‖y t‖ ≤ cap) → frontier ≤ |⟪y b, φ⟫_ℝ| →
    ∃ z : ℝ → PeriodicCoreEnergySpace O, z b = φ ∧
      (∀ t ∈ J, HasDerivWithinAt z (A.adjoint (z t)) J t) ∧
      (∀ t ∈ J, ‖z t‖ ≤ Real.exp (-κ * (b - t))) ∧ (∫ t in a..b, ‖z t‖ ^ 2) ≤ 1 / (2 * κ) ∧
      (frontier / 2 ≤ |⟪y a, z a⟫_ℝ| ∨ ∃ q ∈ Ioo a b, |⟪y q, z q⟫_ℝ| = frontier / 2 ∧
        (∀ t ∈ Ioc q b, frontier / 2 < |⟪y t, z t⟫_ℝ|) ∧ b - q ≤ Real.log (2 * cap / frontier) / κ ∧
        ((frontier / 4 ≤ |∫ t in q..b, ⟪f t, z t⟫_ℝ| ∧ (ν * (frontier / 4) / K) * scale⁻¹ ≤
          (dissipationMeasure T ν base u (Ioc (physicalTime scale origin q) s)).toReal) ∨
          ∃ j, frontier / 32 ≤ |∫ t in q..b, ⟪res j t, z t⟫_ℝ|)) := by
  intro a b J Qℝ Cℝ G G' P P' c E y f res A κ K hp hQC hP' hfilter hsize hhit
  obtain ⟨z, hterm, hder, hdec, hsq, hcross⟩ := hu.exists_periodic_core_backward_crossing hν hscale hr hrs hs
    hρ hfrontier hcap O hlo p₀ p₂ p'₀ p'₂ Qℝ Cℝ Q' C' φ hφ hp hQC hP' hsize hhit
  refine ⟨z, hterm, hder, hdec, hsq, hcross.imp_right ?_⟩
  rintro ⟨q, hq, hhalf, hafter, hlength, hforce⟩
  refine ⟨q, hq, hhalf, hafter, hlength, hforce.imp_left ?_⟩
  intro hcharge
  refine ⟨hcharge, ?_⟩
  have hP : ContinuousOn P J := by
    intro t ht
    exact (hasDerivWithinAt_periodicCoreModeFilter O (hasDerivWithinAt_periodicCoreSignalFilter O
      (fun k hk => (hp t ht k hk).1) (fun k hk => (hp t ht k hk).2) (hQC t ht).1 (hQC t ht).2)).continuousWithinAt
  have hf : ContinuousOn f J := (hu.continuousOn_periodicCoreSources (origin := origin) hscale hr hs O P P' hP hP').1
  have hz : ContinuousOn z J := fun t ht => (hder t ht).continuousWithinAt
  have hsub : Icc q b ⊆ J := Icc_subset_Icc_left hq.1.le
  have hpair : ContinuousOn (fun t => ⟪f t, z t⟫_ℝ) (Icc q b) := (hf.inner hz).mono hsub
  have hintegrable : IntervalIntegrable (fun t => ⟪f t, z t⟫_ℝ) volume q b :=
    hpair.intervalIntegrable_of_Icc hq.2.le
  let r' := physicalTime scale origin q
  have hr' : 0 ≤ r' := hr.trans ((physicalTime_normalizedTime hscale.ne' origin r).symm.trans_le
    (physicalTime_monotone scale origin hq.1.le))
  have hrs' : r' ≤ s := (physicalTime_monotone scale origin hq.2.le).trans_eq (physicalTime_normalizedTime hscale.ne' origin s)
  have htime : normalizedTime scale origin r' = q := by
    dsimp only [r', normalizedTime, physicalTime]
    field_simp [hscale.ne']
    ring
  have hpay := hu.root_payment_of_periodicCoreQuadraticModes_charge (origin := origin) hν hscale hr' hrs' hs hρ hR O hO hlo hhi
    p₀ p₂ Q C z base (d := frontier / 4)
  simp only [htime] at hpay
  refine hpay (fun t ht => hfilter t (hsub ht)) (fun t ht => ?_) hintegrable hcharge
  exact (hdec t (hsub ht)).trans (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hν.le (sq_nonneg ρ))) (sub_nonneg.mpr ht.2)))

end NavierStokes
