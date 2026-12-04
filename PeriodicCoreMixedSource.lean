import PeriodicCoreMixedConvection
import PeriodicCoreSource

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

private abbrev MixedSectionIndex (O : Finset WaveVector) := {k // k ∈ O} × Fin 3

private def mixedSectionIndex (O : Finset WaveVector) :
    MixedSectionIndex O × MixedSectionIndex O ↪ PeriodicSourceIndex :=
  ⟨fun z => ((z.1.1.1, z.1.2), (z.2.1.1, z.2.2)), by
    rintro ⟨⟨k, i⟩, ⟨l, j⟩⟩ ⟨⟨k', i'⟩, ⟨l', j'⟩⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨⟨Subtype.ext h.1.1, h.1.2⟩, ⟨Subtype.ext h.2.1, h.2.2⟩⟩⟩

private def mixedSectionSupport (O : Finset WaveVector) : Finset PeriodicSourceIndex :=
  Finset.univ.map (mixedSectionIndex O)

private theorem mem_mixedSectionSupport {O : Finset WaveVector} {z : PeriodicSourceIndex} :
    z ∈ mixedSectionSupport O ↔ z.1.1 ∈ O ∧ z.2.1 ∈ O := by
  constructor
  · intro hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hz
    exact ⟨i.1.1.2, i.2.1.2⟩
  · rintro ⟨h₀, h₁⟩
    exact Finset.mem_map.mpr ⟨((⟨z.1.1, h₀⟩, z.1.2), (⟨z.2.1, h₁⟩, z.2.2)), Finset.mem_univ _, rfl⟩

private theorem sum_mixedSectionSupport {M : Type*} [AddCommMonoid M] (O : Finset WaveVector)
    (f : PeriodicSourceIndex → M) :
    (∑ z ∈ mixedSectionSupport O, f z) =
      ∑ i : MixedSectionIndex O, ∑ j : MixedSectionIndex O, f (mixedSectionIndex O (i, j)) := by
  rw [mixedSectionSupport, Finset.sum_map, Fintype.sum_prod_type]

private noncomputable def mixedBaseDensity (O : Finset WaveVector) (v : WaveVector → ComplexVelocity)
    (i j : MixedSectionIndex O) : ℂ :=
  (starRingEnd ℂ) (fullConvectionSourceKernel O v (mixedSectionIndex O (i, j)))

private noncomputable def mixedSectionKernel (O : Finset WaveVector)
    (P Q : PeriodicCoreEnergySpace O →L[ℂ] PeriodicCoreEnergySpace O) (v : WaveVector → ComplexVelocity)
    (z : PeriodicSourceIndex) : ℂ :=
  if hi : z.1.1 ∈ O then if hj : z.2.1 ∈ O then
    (starRingEnd ℂ) (fourierKernelPullback P Q (mixedBaseDensity O v)
      (⟨z.1.1, hi⟩, z.1.2) (⟨z.2.1, hj⟩, z.2.2))
  else 0 else 0

private theorem mixedSectionKernel_apply (O : Finset WaveVector)
    (P Q : PeriodicCoreEnergySpace O →L[ℂ] PeriodicCoreEnergySpace O) (v : WaveVector → ComplexVelocity)
    (i j : MixedSectionIndex O) :
    mixedSectionKernel O P Q v (mixedSectionIndex O (i, j)) =
      (starRingEnd ℂ) (fourierKernelPullback P Q (mixedBaseDensity O v) i j) := by
  simp only [mixedSectionKernel, mixedSectionIndex, Function.Embedding.coeFn_mk, dif_pos i.1.2, dif_pos j.1.2]

/-- The coefficient kernel of the independently filtered source test. -/
noncomputable def periodicCoreMixedSourceKernel (O : Finset WaveVector)
    (P Q : PeriodicCoreEnergySpace O →L[ℂ] PeriodicCoreEnergySpace O) (v : WaveVector → ComplexVelocity) :
    PeriodicSourceIndex → ℂ := mixedSectionKernel O P Q v

theorem periodicCoreMixedSourceKernel_apply_of_mem (O : Finset WaveVector)
    (P Q : PeriodicCoreEnergySpace O →L[ℂ] PeriodicCoreEnergySpace O) (v : WaveVector → ComplexVelocity)
    (i : PeriodicSourceIndex) (h₀ : i.1.1 ∈ O) (h₁ : i.2.1 ∈ O) :
    periodicCoreMixedSourceKernel O P Q v i =
      (starRingEnd ℂ) (fourierKernelPullback P Q
        (fun x y : {k // k ∈ O} × Fin 3 => (starRingEnd ℂ)
          (fullConvectionSourceKernel O v ((x.1.1, x.2), (y.1.1, y.2))))
        (⟨i.1.1, h₀⟩, i.1.2) (⟨i.2.1, h₁⟩, i.2.2)) := by
  simp only [periodicCoreMixedSourceKernel, mixedSectionKernel, dif_pos h₀, dif_pos h₁]
  rfl

/-- A source test with independently filtered first and second inputs. -/
noncomputable def periodicCoreMixedSourceTest (scale : ℝ) (O : Finset WaveVector)
    (P Q : PeriodicCoreEnergySpace O →L[ℂ] PeriodicCoreEnergySpace O) (v : WaveVector → ComplexVelocity) :=
  finitePeriodicSourceTest scale (mixedSectionSupport O) (mixedSectionKernel O P Q v)

/-- Mixing modes inside each input filter preserves the two input-section
    supports, independently of the output-frequency support. -/
theorem periodicCoreMixedSourceTest_exists_finite (scale : ℝ) (O : Finset WaveVector)
    (P Q : PeriodicCoreEnergySpace O →L[ℂ] PeriodicCoreEnergySpace O) (v : WaveVector → ComplexVelocity) :
    ∃ H : PeriodicSourceIndex → ℂ,
      periodicCoreMixedSourceTest scale O P Q v =
        finitePeriodicSourceTest scale
          ((O.product (Finset.univ : Finset (Fin 3))).product
            (O.product (Finset.univ : Finset (Fin 3)))) H := by
  refine ⟨mixedSectionKernel O P Q v, ?_⟩
  have hs : mixedSectionSupport O =
      (O.product (Finset.univ : Finset (Fin 3))).product
        (O.product (Finset.univ : Finset (Fin 3))) := by
    ext z
    rcases z with ⟨⟨k, i⟩, ⟨l, j⟩⟩
    simp [mem_mixedSectionSupport]
  simp only [periodicCoreMixedSourceTest, hs]

theorem periodicCoreMixedSourceTest_eq_finite (scale : ℝ) (O : Finset WaveVector)
    (P Q : PeriodicCoreEnergySpace O →L[ℂ] PeriodicCoreEnergySpace O) (v : WaveVector → ComplexVelocity) :
    periodicCoreMixedSourceTest scale O P Q v =
      finitePeriodicSourceTest scale
        ((O.product (Finset.univ : Finset (Fin 3))).product
          (O.product (Finset.univ : Finset (Fin 3)))) (periodicCoreMixedSourceKernel O P Q v) := by
  have hs : mixedSectionSupport O =
      (O.product (Finset.univ : Finset (Fin 3))).product
        (O.product (Finset.univ : Finset (Fin 3))) := by
    ext z
    rcases z with ⟨⟨k, i⟩, ⟨l, j⟩⟩
    simp [mem_mixedSectionSupport]
  simp only [periodicCoreMixedSourceTest, periodicCoreMixedSourceKernel, hs]

private theorem mixedBaseDensity_pairing (O : Finset WaveVector) (v : WaveVector → ComplexVelocity)
    (hv : ∀ k ∈ O, waveDot k (v k) = 0) (x y : PeriodicCoreEnergySpace O) :
    let a := modeValue O ((periodicCoreEnergyEquiv O).symm x)
    let b := modeValue O ((periodicCoreEnergyEquiv O).symm y)
    fourierKernelForm (mixedBaseDensity O v) x y = periodicBandPairing O v (fullProjectedConvection a b) := by
  intro a b
  rw [periodicBandPairing_eq_inner, ← sum_fullConvectionSourceKernel_eq_mixed_convection O O a b v
    (fun _ hk => modeValue_of_notMem (a := (periodicCoreEnergyEquiv O).symm x) hk)
    (fun _ hk => modeValue_of_notMem (a := (periodicCoreEnergyEquiv O).symm y) hk) hv]
  have hJ : mixedSectionSupport O = (O.product (Finset.univ : Finset (Fin 3))).product
      (O.product (Finset.univ : Finset (Fin 3))) := by
    ext z
    rcases z with ⟨⟨k, i⟩, ⟨l, j⟩⟩
    simp [mem_mixedSectionSupport]
  rw [← hJ, sum_mixedSectionSupport]
  unfold fourierKernelForm
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have ha (i : MixedSectionIndex O) : a i.1.1 i.2 = x.ofLp i :=
    congrArg (fun w : ComplexVelocity => w i.2) (modeValue_of_mem (a := (periodicCoreEnergyEquiv O).symm x) i.1.2)
  have hb (i : MixedSectionIndex O) : b i.1.1 i.2 = y.ofLp i :=
    congrArg (fun w : ComplexVelocity => w i.2) (modeValue_of_mem (a := (periodicCoreEnergyEquiv O).symm y) i.1.2)
  simp only [mixedBaseDensity, Complex.conj_conj, mixedSectionIndex, Function.Embedding.coeFn_mk, ha, hb]
  ring

/-- The physical source pairing recovers the ordered mixed convection of
    the two separately filtered velocities. -/
theorem inner_periodicCoreMixedSourceTest_normalizedFourierSource {u : Space → Space}
    (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) (hper : PeriodicField u) {scale : ℝ} (hscale : 0 < scale)
    (O : Finset WaveVector) (hO : 0 ∉ O)
    (P Q : PeriodicCoreEnergySpace O →L[ℂ] PeriodicCoreEnergySpace O)
    (v : WaveVector → ComplexVelocity) (hv : ∀ k ∈ O, waveDot k (v k) = 0) :
    let x := periodicCoreEnergyEquiv O (fun k => velocityFourierCoeff u k)
    let a := modeValue O ((periodicCoreEnergyEquiv O).symm (P x))
    let b := modeValue O ((periodicCoreEnergyEquiv O).symm (Q x))
    ⟪periodicCoreMixedSourceTest scale O P Q v, normalizedFourierSource hu hper hscale⟫_ℂ =
      periodicBandPairing O v (fullProjectedConvection a b) := by
  intro x a b
  have hJ (z : PeriodicSourceIndex) (hz : z ∈ mixedSectionSupport O) : z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 := by
    obtain ⟨h₁, h₂⟩ := mem_mixedSectionSupport.mp hz
    exact ⟨fun h => hO (h ▸ h₁), fun h => hO (h ▸ h₂)⟩
  rw [periodicCoreMixedSourceTest, inner_finitePeriodicSourceTest_normalizedFourierSource hu hper hscale _ hJ,
    sum_mixedSectionSupport, ← mixedBaseDensity_pairing O v hv (P x) (Q x), ← fourierKernelForm_pullback]
  unfold fourierKernelForm
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change x.ofLp i * x.ofLp j * mixedSectionKernel O P Q v (mixedSectionIndex O (i, j)) = _
  rw [mixedSectionKernel_apply]
  ring

/-- The coefficient form is complex-linear in either input. -/
theorem fourierKernelForm_smul_left {ι : Type*} [Fintype ι]
    (H : ι → ι → ℂ) (α : ℂ) (x y : EuclideanSpace ℂ ι) :
    fourierKernelForm H (α • x) y = α * fourierKernelForm H x y := by
  unfold fourierKernelForm
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem fourierKernelForm_smul_right {ι : Type*} [Fintype ι]
    (H : ι → ι → ℂ) (α : ℂ) (x y : EuclideanSpace ℂ ι) :
    fourierKernelForm H x (α • y) = α * fourierKernelForm H x y := by
  unfold fourierKernelForm
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Scaling the first input filter scales its source pairing by the same
    complex scalar. -/
theorem inner_periodicCoreMixedSourceTest_smul_left {u : Space → Space}
    (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) (hper : PeriodicField u) {scale : ℝ} (hscale : 0 < scale)
    (O : Finset WaveVector) (hO : 0 ∉ O) (α : ℂ)
    (P Q : PeriodicCoreEnergySpace O →L[ℂ] PeriodicCoreEnergySpace O)
    (v : WaveVector → ComplexVelocity) (hv : ∀ k ∈ O, waveDot k (v k) = 0) :
    ⟪periodicCoreMixedSourceTest scale O (α • P) Q v, normalizedFourierSource hu hper hscale⟫_ℂ =
      α * ⟪periodicCoreMixedSourceTest scale O P Q v, normalizedFourierSource hu hper hscale⟫_ℂ := by
  let x := periodicCoreEnergyEquiv O (fun k => velocityFourierCoeff u k)
  have hform (F G : PeriodicCoreEnergySpace O →L[ℂ] PeriodicCoreEnergySpace O) :
      ⟪periodicCoreMixedSourceTest scale O F G v, normalizedFourierSource hu hper hscale⟫_ℂ =
        fourierKernelForm (mixedBaseDensity O v) (F x) (G x) := by
    rw [inner_periodicCoreMixedSourceTest_normalizedFourierSource hu hper hscale O hO F G v hv]
    exact (mixedBaseDensity_pairing O v hv (F x) (G x)).symm
  rw [hform (α • P) Q, hform P Q]
  change fourierKernelForm (mixedBaseDensity O v) (α • P x) (Q x) = _
  exact fourierKernelForm_smul_left _ α _ _

/-- Scaling the second input filter scales the same source pairing. -/
theorem inner_periodicCoreMixedSourceTest_smul_right {u : Space → Space}
    (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) (hper : PeriodicField u) {scale : ℝ} (hscale : 0 < scale)
    (O : Finset WaveVector) (hO : 0 ∉ O) (α : ℂ)
    (P Q : PeriodicCoreEnergySpace O →L[ℂ] PeriodicCoreEnergySpace O)
    (v : WaveVector → ComplexVelocity) (hv : ∀ k ∈ O, waveDot k (v k) = 0) :
    ⟪periodicCoreMixedSourceTest scale O P (α • Q) v, normalizedFourierSource hu hper hscale⟫_ℂ =
      α * ⟪periodicCoreMixedSourceTest scale O P Q v, normalizedFourierSource hu hper hscale⟫_ℂ := by
  let x := periodicCoreEnergyEquiv O (fun k => velocityFourierCoeff u k)
  have hform (F G : PeriodicCoreEnergySpace O →L[ℂ] PeriodicCoreEnergySpace O) :
      ⟪periodicCoreMixedSourceTest scale O F G v, normalizedFourierSource hu hper hscale⟫_ℂ =
        fourierKernelForm (mixedBaseDensity O v) (F x) (G x) := by
    rw [inner_periodicCoreMixedSourceTest_normalizedFourierSource hu hper hscale O hO F G v hv]
    exact (mixedBaseDensity_pairing O v hv (F x) (G x)).symm
  rw [hform P (α • Q), hform P Q]
  change fourierKernelForm (mixedBaseDensity O v) (P x) (α • Q x) = _
  exact fourierKernelForm_smul_right _ α _ _

/-- On an annular section, the two gradient weights are comparable before
    and after the core filter. The bound is independent of the number of
    Fourier modes, and depends on the normalized annular edges. -/
theorem norm_sq_periodicCoreMixedSourceTest_le {scale ρ R B : ℝ}
    (hscale : 0 < scale) (hρ : 0 < ρ) (hR : 0 < R)
    (O : Finset WaveVector) (hO : 0 ∉ O)
    (hlo : ∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k) (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale)
    (P Q : PeriodicCoreEnergySpace O →L[ℂ] PeriodicCoreEnergySpace O) (hP : ‖P‖ ≤ 1) (hQ : ‖Q‖ ≤ 1)
    (v : WaveVector → ComplexVelocity) (hv : scale ^ 3 * (∑ k ∈ O, ‖v k‖ ^ 2) ≤ B ^ 2) :
    ‖periodicCoreMixedSourceTest scale O P Q v‖ ^ 2 ≤ (R / ρ) ^ 4 * (360 * R * B ^ 2) := by
  let J := mixedSectionSupport O
  let K := mixedSectionKernel O P Q v
  let H := fullConvectionSourceKernel O v
  let ω (z : PeriodicSourceIndex) := frequencyMagnitude z.1.1 ^ 2 * frequencyMagnitude z.2.1 ^ 2
  let lo := (ρ * scale) ^ 4
  let hi := (R * scale) ^ 4
  have hlo₀ : 0 < lo := by dsimp only [lo]; positivity
  have hJ (z : PeriodicSourceIndex) (hz : z ∈ J) : z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 := by
    obtain ⟨h₁, h₂⟩ := mem_mixedSectionSupport.mp hz
    exact ⟨fun h => hO (h ▸ h₁), fun h => hO (h ▸ h₂)⟩
  have hω (z : PeriodicSourceIndex) (hz : z ∈ J) : lo ≤ ω z ∧ ω z ≤ hi := by
    obtain ⟨h₁, h₂⟩ := mem_mixedSectionSupport.mp hz
    have he (d : ℝ) : d ^ 4 = d ^ 2 * d ^ 2 := by ring
    dsimp only [lo, hi, ω]
    rw [he (ρ * scale), he (R * scale)]
    exact ⟨mul_le_mul (pow_le_pow_left₀ (by positivity) (hlo _ h₁) 2)
        (pow_le_pow_left₀ (by positivity) (hlo _ h₂) 2) (sq_nonneg _) (sq_nonneg _),
      mul_le_mul (pow_le_pow_left₀ (frequencyMagnitude_nonneg _) (hhi _ h₁) 2)
        (pow_le_pow_left₀ (frequencyMagnitude_nonneg _) (hhi _ h₂) 2) (sq_nonneg _) (sq_nonneg _)⟩
  have hPullback : (∑ z ∈ J, ‖K z‖ ^ 2) ≤ ∑ z ∈ J, ‖H z‖ ^ 2 := by
    dsimp only [J]
    rw [sum_mixedSectionSupport, sum_mixedSectionSupport]
    simpa only [mixedBaseDensity, K, H, mixedSectionKernel_apply, Complex.norm_conj] using
      fourierKernelPullback_sqNorm_le P Q hP hQ (mixedBaseDensity O v)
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

end NavierStokes
