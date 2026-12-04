import PeriodicConvectionSchur

/-!
# Convection of synthesized periodic packets

Testing the shell adjoint against a Fourier basis vector gives the
modewise synthesis formula. This makes the signed packet convection
kernel the coefficient representation of the synthesized pairing.
-/

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace Pointwise

namespace NavierStokes

local notation "PacketPoint" => PacketTorus × WaveVector

/-- Change the synthesis input from the analysis convention to the
    centered convention of the packet atom. -/
noncomputable def centeredPeriodicSynthesisCoefficient (F : PeriodicPhaseL2) (z : PacketPoint) : ℂ :=
  UnitAddTorus.mFourier z.2 z.1 * F z

/-- Synthesis on a single dyadic shell acts by the packet adjoint and
    the corresponding Fourier band. -/
noncomputable def periodicDyadicShellSynthesis (k : ℤ) : PeriodicPhaseL2 →L[ℂ] PeriodicSignalL2 :=
  (periodicFourierBandCLM (periodicDyadicBandModes k) (periodicDyadicBand k)).comp
    (periodicPacketIsometry (periodicGaussianWindow (periodicDyadicScale k))
      (lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k))).toContinuousLinearMap.adjoint

/-- A Fourier coefficient of one-shell synthesis is the integral of that
    mode of the banded atom against the centered coefficients. -/
theorem mFourierCoeff_periodicDyadicShellSynthesis_eq_integral (k : ℤ)
    (F : PeriodicPhaseL2) (n : WaveVector) :
    let a (z : PacketPoint) := UnitAddTorus.mFourierCoeff
      (periodicBandedPacketAtom (periodicGaussianWindow (periodicDyadicScale k))
        (periodicDyadicBandModes k) (periodicDyadicBand k) z) n *
        centeredPeriodicSynthesisCoefficient F z
    Integrable a periodicPacketMeasure ∧
      UnitAddTorus.mFourierCoeff (periodicDyadicShellSynthesis k F) n =
        ∫ z, a z ∂periodicPacketMeasure := by
  intro a
  let g := periodicGaussianWindow (periodicDyadicScale k)
  let S := periodicDyadicBandModes k
  let p := periodicDyadicBand k
  let b := periodicFourierBand S p (UnitAddTorus.mFourierBasis n)
  let V := periodicPacketIsometry g (lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k))
  have hcoef (z : PacketPoint) :
      (starRingEnd ℂ) (periodicPacketTransform g b z) =
        UnitAddTorus.mFourier z.2 z.1 * UnitAddTorus.mFourierCoeff (periodicBandedPacketAtom g S p z) n := by
    let χ := UnitAddTorus.mFourier z.2 z.1
    have hunit : χ * (starRingEnd ℂ) χ = 1 := by
      dsimp only [χ]
      rw [← UnitAddTorus.mFourier_neg, ← UnitAddTorus.mFourier_add, add_neg_cancel]
      simp [UnitAddTorus.mFourier_zero]
    have he : χ * periodicPacketTransform g b z = ⟪periodicBandedPacketAtom g S p z, UnitAddTorus.mFourierBasis n⟫_ℂ :=
      centeredPeriodicPacketTransform_band_eq_inner_atom g S p (UnitAddTorus.mFourierBasis n) z
    have hc := congrArg (starRingEnd ℂ) he
    rw [map_mul, inner_conj_symm, ← mFourierCoeff_eq_inner_basis] at hc
    rw [← one_mul ((starRingEnd ℂ) (periodicPacketTransform g b z)), ← hunit, mul_assoc, hc]
  have hpair : (fun z => ⟪V b z, F z⟫_ℂ) =ᶠ[ae periodicPacketMeasure] a := by
    filter_upwards [coeFn_periodicPacketIsometry g _ b] with z hz
    rw [RCLike.inner_apply', show V b z = _ from hz, hcoef]
    dsimp only [a, centeredPeriodicSynthesisCoefficient, g, S, p]
    ring
  refine ⟨(L2.integrable_inner (V b) F).congr hpair, ?_⟩
  rw [mFourierCoeff_eq_inner_basis, periodicDyadicShellSynthesis, ContinuousLinearMap.comp_apply,
    periodicFourierBandCLM_apply]
  change ⟪UnitAddTorus.mFourierBasis n, periodicFourierBand S p (V.toContinuousLinearMap.adjoint F)⟫_ℂ = _
  rw [← periodicFourierBand_inner_swap]
  change ⟪b, V.toContinuousLinearMap.adjoint F⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
  exact integral_congr_ae hpair

/-- Solenoidal Fourier modes synthesized on one shell from a coefficient
    function and a constant polarization. -/
noncomputable def periodicDyadicShellSolenoidalModes (k : ℤ) (F : PeriodicPhaseL2)
    (e : ComplexVelocity) (n : WaveVector) : ComplexVelocity :=
  UnitAddTorus.mFourierCoeff (periodicDyadicShellSynthesis k F) n • lerayMode n e

theorem periodicDyadicShellSolenoidalModes_eq_zero_of_notMem (k : ℤ) (F : PeriodicPhaseL2)
    (e : ComplexVelocity) {n : WaveVector} (hn : n ∉ periodicDyadicBandModes k) :
    periodicDyadicShellSolenoidalModes k F e n = 0 := by
  unfold periodicDyadicShellSolenoidalModes periodicDyadicShellSynthesis
  rw [ContinuousLinearMap.comp_apply, periodicFourierBandCLM_apply, mFourierCoeff_periodicFourierBand,
    if_neg hn, zero_smul]

theorem waveDot_periodicDyadicShellSolenoidalModes (k : ℤ) (F : PeriodicPhaseL2)
    (e : ComplexVelocity) (n : WaveVector) : waveDot n (periodicDyadicShellSolenoidalModes k F e n) = 0 := by
  simp [periodicDyadicShellSolenoidalModes]

/-- The coordinatewise Leray projection commutes with one-shell packet
    synthesis. Both sides use the same polarization in every atom. -/
theorem periodicDyadicShellSolenoidalModes_eq_integral (k : ℤ) (F : PeriodicPhaseL2)
    (e : ComplexVelocity) (n : WaveVector) (i : Fin 3) :
    let a (z : PacketPoint) :=
      periodicSolenoidalPacketModes (periodicGaussianWindow (periodicDyadicScale k))
        (periodicDyadicBandModes k) (periodicDyadicBand k) z e n i * centeredPeriodicSynthesisCoefficient F z
    Integrable a periodicPacketMeasure ∧
      periodicDyadicShellSolenoidalModes k F e n i = ∫ z, a z ∂periodicPacketMeasure := by
  intro a
  obtain ⟨hI, heq⟩ := mFourierCoeff_periodicDyadicShellSynthesis_eq_integral k F n
  let b (z : PacketPoint) := UnitAddTorus.mFourierCoeff
    (periodicBandedPacketAtom (periodicGaussianWindow (periodicDyadicScale k))
      (periodicDyadicBandModes k) (periodicDyadicBand k) z) n * centeredPeriodicSynthesisCoefficient F z
  have hab (z : PacketPoint) : a z = b z * lerayMode n e i := by
    simp only [a, b, periodicSolenoidalPacketModes, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨hI.mul_const _ |>.congr (Eventually.of_forall fun z => (hab z).symm), ?_⟩
  change UnitAddTorus.mFourierCoeff (periodicDyadicShellSynthesis k F) n * lerayMode n e i = _
  rw [heq]
  calc
    _ = ∫ z, b z * lerayMode n e i ∂periodicPacketMeasure := (integral_mul_const _ b).symm
    _ = _ := integral_congr_ae (Eventually.of_forall fun z => (hab z).symm)

private theorem integral_triple_finset_separated
    {X Y Z ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) (ν : Measure Y) (κ : Measure Z) [SFinite μ] [SFinite ν] [SFinite κ] (T : Finset ι)
    (A : ι → X → ℂ) (B : ι → Y → ℂ) (C : ι → Z → ℂ)
    (hA : ∀ i ∈ T, Integrable (A i) μ) (hB : ∀ i ∈ T, Integrable (B i) ν)
    (hC : ∀ i ∈ T, Integrable (C i) κ) :
    let f (z : X × Y × Z) := ∑ i ∈ T, A i z.1 * (B i z.2.1 * C i z.2.2)
    Integrable f (μ.prod (ν.prod κ)) ∧
      (∫ z, f z ∂μ.prod (ν.prod κ)) =
        ∑ i ∈ T, (∫ x, A i x ∂μ) * ((∫ y, B i y ∂ν) * (∫ z, C i z ∂κ)) := by
  intro f
  have hI (i : ι) (hi : i ∈ T) :
      Integrable (fun z : X × Y × Z => A i z.1 * (B i z.2.1 * C i z.2.2)) (μ.prod (ν.prod κ)) :=
    (hA i hi).mul_prod ((hB i hi).mul_prod (hC i hi))
  refine ⟨integrable_finset_sum _ hI, ?_⟩
  dsimp only [f]
  rw [integral_finset_sum _ hI]
  exact Finset.sum_congr rfl fun i _ =>
    (integral_prod_mul (A i) (fun z : Y × Z => B i z.1 * C i z.2)).trans
      (congrArg ((∫ x, A i x ∂μ) * ·) (integral_prod_mul (B i) (C i)))

private theorem sum_convection_of_fourier_modes (E₁ E₃ : Finset WaveVector)
    (a b c : WaveVector → ComplexVelocity) :
    (∑ n ∈ E₃, ∑ m ∈ E₁, (frequencyUnit * waveDot n (a m)) *
      (∑ i : Fin 3, (starRingEnd ℂ) (c n i) * b (n - m) i)) =
      ∑ r ∈ E₃ ×ˢ (E₁ ×ˢ ((Finset.univ : Finset (Fin 3)) ×ˢ (Finset.univ : Finset (Fin 3)))),
        ((frequencyUnit * (r.1 r.2.2.2 : ℂ)) * a r.2.1 r.2.2.2) *
          (b (r.1 - r.2.1) r.2.2.1 * (starRingEnd ℂ) (c r.1 r.2.2.1)) := by
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.sum_product]
  rw [mul_comm (frequencyUnit * waveDot n (a m)), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [waveDot, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The signed coefficient-space interaction of three polarized shell
    coefficient functions. -/
noncomputable def periodicDyadicConvectionCoefficientForm (k₁ k₂ k₃ : ℤ)
    (F₁ F₂ F₃ : PeriodicPhaseL2) (e₁ e₂ e₃ : ComplexVelocity) : ℂ :=
  let μ := periodicPacketMeasure
  ∫ z : PacketPoint × PacketPoint × PacketPoint,
    periodicDyadicConvectionKernel k₁ k₂ k₃ z.1 z.2.1 z.2.2 e₁ e₂ e₃ *
      (centeredPeriodicSynthesisCoefficient F₁ z.1 * centeredPeriodicSynthesisCoefficient F₂ z.2.1 *
        (starRingEnd ℂ) (centeredPeriodicSynthesisCoefficient F₃ z.2.2)) ∂μ.prod (μ.prod μ)

/-- The signed coefficient kernel represents the full convection pairing
    of three solenoidal shell syntheses. The output coefficient is
    conjugated, as in the original physical inner product. -/
theorem inner_periodicDyadicShellSolenoidal_convection_eq_integral (k₁ k₂ k₃ : ℤ)
    (F₁ F₂ F₃ : PeriodicPhaseL2) (e₁ e₂ e₃ : ComplexVelocity) :
    let a := periodicDyadicShellSolenoidalModes k₁ F₁ e₁
    let b := periodicDyadicShellSolenoidalModes k₂ F₂ e₂
    let c := periodicDyadicShellSolenoidalModes k₃ F₃ e₃
    let μ := periodicPacketMeasure
    let G (z : PacketPoint × PacketPoint × PacketPoint) :=
      periodicDyadicConvectionKernel k₁ k₂ k₃ z.1 z.2.1 z.2.2 e₁ e₂ e₃ *
        (centeredPeriodicSynthesisCoefficient F₁ z.1 * centeredPeriodicSynthesisCoefficient F₂ z.2.1 *
          (starRingEnd ℂ) (centeredPeriodicSynthesisCoefficient F₃ z.2.2))
    Integrable G (μ.prod (μ.prod μ)) ∧
    (∑ i : Fin 3, ⟪periodicModeSynthesis (periodicDyadicBandModes k₃) (fun n => c n i),
      periodicModeSynthesis (periodicDyadicBandModes k₃) (fun n => fullProjectedConvection a b n i)⟫_ℂ) =
      periodicDyadicConvectionCoefficientForm k₁ k₂ k₃ F₁ F₂ F₃ e₁ e₂ e₃ := by
  intro a b c μ G
  let E₁ := periodicDyadicBandModes k₁
  let E₃ := periodicDyadicBandModes k₃
  let T := E₃ ×ˢ (E₁ ×ˢ ((Finset.univ : Finset (Fin 3)) ×ˢ (Finset.univ : Finset (Fin 3))))
  let atom (k : ℤ) := periodicSolenoidalPacketModes (periodicGaussianWindow (periodicDyadicScale k))
    (periodicDyadicBandModes k) (periodicDyadicBand k)
  let φ₁ := centeredPeriodicSynthesisCoefficient F₁
  let φ₂ := centeredPeriodicSynthesisCoefficient F₂
  let φ₃ := centeredPeriodicSynthesisCoefficient F₃
  let A (r : WaveVector × WaveVector × Fin 3 × Fin 3) (z : PacketPoint) :=
    (frequencyUnit * (r.1 r.2.2.2 : ℂ)) * (atom k₁ z e₁ r.2.1 r.2.2.2 * φ₁ z)
  let B (r : WaveVector × WaveVector × Fin 3 × Fin 3) (z : PacketPoint) :=
    atom k₂ z e₂ (r.1 - r.2.1) r.2.2.1 * φ₂ z
  let C (r : WaveVector × WaveVector × Fin 3 × Fin 3) (z : PacketPoint) :=
    (starRingEnd ℂ) (atom k₃ z e₃ r.1 r.2.2.1 * φ₃ z)
  have ha (m : WaveVector) (hm : m ∉ E₁) : a m = 0 :=
    periodicDyadicShellSolenoidalModes_eq_zero_of_notMem _ _ _ hm
  have hA (r : WaveVector × WaveVector × Fin 3 × Fin 3) :
      Integrable (A r) μ ∧ (frequencyUnit * (r.1 r.2.2.2 : ℂ)) * a r.2.1 r.2.2.2 =
        ∫ z, A r z ∂μ := by
    obtain ⟨hI, h⟩ := periodicDyadicShellSolenoidalModes_eq_integral k₁ F₁ e₁ r.2.1 r.2.2.2
    refine ⟨hI.const_mul _, ?_⟩
    change (frequencyUnit * (r.1 r.2.2.2 : ℂ)) *
      periodicDyadicShellSolenoidalModes k₁ F₁ e₁ r.2.1 r.2.2.2 = _
    rw [h]
    exact (integral_const_mul _ _).symm
  have hB (r : WaveVector × WaveVector × Fin 3 × Fin 3) :
      Integrable (B r) μ ∧ b (r.1 - r.2.1) r.2.2.1 = ∫ z, B r z ∂μ :=
    periodicDyadicShellSolenoidalModes_eq_integral k₂ F₂ e₂ (r.1 - r.2.1) r.2.2.1
  have hC (r : WaveVector × WaveVector × Fin 3 × Fin 3) :
      Integrable (C r) μ ∧ (starRingEnd ℂ) (c r.1 r.2.2.1) = ∫ z, C r z ∂μ := by
    obtain ⟨hI, h⟩ := periodicDyadicShellSolenoidalModes_eq_integral k₃ F₃ e₃ r.1 r.2.2.1
    refine ⟨Complex.conjCLE.toContinuousLinearMap.integrable_comp hI, ?_⟩
    change (starRingEnd ℂ) (periodicDyadicShellSolenoidalModes k₃ F₃ e₃ r.1 r.2.2.1) = _
    rw [h]
    exact (Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hI).symm
  have hpoint (z₁ z₂ z₃ : PacketPoint) :
      (∑ r ∈ T, A r z₁ * (B r z₂ * C r z₃)) =
        periodicDyadicConvectionKernel k₁ k₂ k₃ z₁ z₂ z₃ e₁ e₂ e₃ *
          (φ₁ z₁ * φ₂ z₂ * (starRingEnd ℂ) (φ₃ z₃)) := by
    have hK : periodicDyadicConvectionKernel k₁ k₂ k₃ z₁ z₂ z₃ e₁ e₂ e₃ =
        ∑ r ∈ T, ((frequencyUnit * (r.1 r.2.2.2 : ℂ)) * atom k₁ z₁ e₁ r.2.1 r.2.2.2) *
          (atom k₂ z₂ e₂ (r.1 - r.2.1) r.2.2.1 * (starRingEnd ℂ) (atom k₃ z₃ e₃ r.1 r.2.2.1)) := by
      unfold periodicDyadicConvectionKernel
      rw [inner_periodicModeSynthesis_projectedConvection_eq_sum E₁ E₃]
      · exact sum_convection_of_fourier_modes E₁ E₃ _ _ _
      · intro n hn
        simp [E₁, periodicSolenoidalPacketModes_eq, hn]
      · intro n _
        simp [periodicSolenoidalPacketModes]
    rw [hK, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ => by
      simp only [A, B, C, map_mul]
      ring
  have hG' := integral_triple_finset_separated μ μ μ T A B C
    (fun r _ => (hA r).1) (fun r _ => (hB r).1) (fun r _ => (hC r).1)
  have hsame : (fun z : PacketPoint × PacketPoint × PacketPoint =>
      ∑ r ∈ T, A r z.1 * (B r z.2.1 * C r z.2.2)) =ᶠ[ae (μ.prod (μ.prod μ))] G :=
    Eventually.of_forall fun z => hpoint z.1 z.2.1 z.2.2
  refine ⟨hG'.1.congr hsame, ?_⟩
  calc
    _ = ∑ n ∈ E₃, ∑ m ∈ E₁, (frequencyUnit * waveDot n (a m)) *
        (∑ i : Fin 3, (starRingEnd ℂ) (c n i) * b (n - m) i) :=
      inner_periodicModeSynthesis_projectedConvection_eq_sum E₁ E₃ a b c ha
        (fun n _ => waveDot_periodicDyadicShellSolenoidalModes _ _ _ n)
    _ = ∑ r ∈ T, ((∫ z, A r z ∂μ) * ((∫ z, B r z ∂μ) * (∫ z, C r z ∂μ))) := by
      rw [sum_convection_of_fourier_modes E₁ E₃ a b c]
      exact Finset.sum_congr rfl fun r _ =>
        congrArg₂ (· * ·) (hA r).2 (congrArg₂ (· * ·) (hB r).2 (hC r).2)
    _ = ∫ z, ∑ r ∈ T, A r z.1 * (B r z.2.1 * C r z.2.2) ∂μ.prod (μ.prod μ) := hG'.2.symm
    _ = _ := integral_congr_ae hsame

/-- The coefficient function in one shell of the dyadic anti-Wick
    localization, before turning to the centered convention. -/
noncomputable def periodicDyadicMaskedShellCoefficients (a : PeriodicFramePhase → ℝ)
    (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1) (k : ℤ) (f : PeriodicSignalL2) : PeriodicPhaseL2 :=
  realL2Multiplier (fun z => a (k, z)) (ha.comp (measurable_const.prodMk measurable_id))
    (fun z => ha₁ (k, z))
    ((periodicPacketIsometry (periodicGaussianWindow (periodicDyadicScale k))
      (lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k)))
        (periodicFourierBand (periodicDyadicBandModes k) (periodicDyadicBand k) f))

theorem coeFn_periodicDyadicMaskedShellCoefficients (a : PeriodicFramePhase → ℝ)
    (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1) (k : ℤ) (f : PeriodicSignalL2) :
    (periodicDyadicMaskedShellCoefficients a ha ha₁ k f : PacketPoint → ℂ)
      =ᶠ[ae periodicPacketMeasure] fun z => (a (k, z) : ℂ) *
        periodicMultiscaleTransform (fun k => periodicGaussianWindow (periodicDyadicScale k))
          periodicDyadicBandModes periodicDyadicBand f (k, z) := by
  let g := periodicGaussianWindow (periodicDyadicScale k)
  let b := periodicFourierBand (periodicDyadicBandModes k) (periodicDyadicBand k) f
  let hg := lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k)
  let V := periodicPacketIsometry g hg
  have hm : Measurable (fun z : PacketPoint => a (k, z)) :=
    ha.comp (measurable_const.prodMk measurable_id)
  filter_upwards [coeFn_realL2Multiplier hm
    (fun z => ha₁ (k, z)) (V b), coeFn_periodicPacketIsometry g hg b] with z hz hV
  change (realL2Multiplier (fun z => a (k, z)) _ _ (V b)) z = (a (k, z) : ℂ) * periodicPacketTransform g b z
  rw [hz, hV]

/-- A finitely supported dyadic anti-Wick mask is the sum of the
    actual shell synthesis operators applied to its masked coefficients. -/
theorem periodicDyadicAmbientAntiWick_eq_sum_shellSynthesis (K : Finset ℤ)
    (a : PeriodicFramePhase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (haK : ∀ k ∉ K, ∀ z, a (k, z) = 0) (f : PeriodicMeanZeroL2) :
    periodicDyadicAmbientAntiWick a ha ha₁ f =
      ∑ k ∈ K, periodicDyadicShellSynthesis k (periodicDyadicMaskedShellCoefficients a ha ha₁ k f) := by
  let g (k : ℤ) := periodicGaussianWindow (periodicDyadicScale k)
  let S := periodicDyadicBandModes
  let p := periodicDyadicBand
  let hg (k : ℤ) := lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k)
  have hp : ∀ n ≠ 0, (∑' k : ℤ, periodicBandWeight (S k) (p k) n) = 1 :=
    fun _ hn => tsum_periodicDyadicBandWeight_eq_one hn
  let V := periodicMultiscaleIsometry g S p hg hp
  let A := realL2Multiplier a ha ha₁ (V f)
  let U (k : ℤ) := periodicDyadicShellSynthesis k (periodicDyadicMaskedShellCoefficients a ha ha₁ k f)
  apply UnitAddTorus.mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simp only [UnitAddTorus.mFourierBasis_repr]
  change UnitAddTorus.mFourierCoeff (periodicDyadicAmbientAntiWick a ha ha₁ f) n =
    UnitAddTorus.mFourierCoeff (∑ k ∈ K, U k : PeriodicSignalL2) n
  rw [show UnitAddTorus.mFourierCoeff (∑ k ∈ K, U k : PeriodicSignalL2) n =
    ∑ k ∈ K, UnitAddTorus.mFourierCoeff (U k) n by simp only [mFourierCoeff_eq_inner_basis, inner_sum]]
  by_cases hn : n = 0
  · subst n
    rw [periodicDyadicAmbientAntiWick, periodicAmbientAntiWick_apply_meanZero,
      (mem_periodicMeanZero _).mp (periodicMultiscaleAntiWick g S p hg hp a ha ha₁ f).prop]
    symm
    apply Finset.sum_eq_zero
    intro k _
    simp only [U, periodicDyadicShellSynthesis, ContinuousLinearMap.comp_apply, periodicFourierBandCLM_apply,
      mFourierCoeff_periodicFourierBand, periodicDyadicBandModes_zero_notMem, if_false]
  · let T (z : PeriodicFramePhase) :=
      UnitAddTorus.mFourierCoeff (periodicBandedPacketAtom (g z.1) (S z.1) (p z.1) z.2) n *
        (UnitAddTorus.mFourier z.2.2 z.2.1 * A z)
    let J (z : PeriodicFramePhase) :=
      UnitAddTorus.mFourierCoeff (periodicBandedPacketAtom (g z.1) (S z.1) (p z.1) z.2) n *
        (UnitAddTorus.mFourier z.2.2 z.2.1 * ((a z : ℂ) * periodicMultiscaleTransform g S p f z))
    obtain ⟨hT, hA⟩ := mFourierCoeff_periodicMultiscaleAdjoint_eq_integral g S p hg hp A n hn
    have hTJ : T =ᶠ[ae periodicMultiscaleMeasure] J := by
      filter_upwards [coeFn_realL2Multiplier ha ha₁ (V f), coeFn_periodicMultiscaleIsometry g S p hg hp f]
        with z hz hV
      change UnitAddTorus.mFourierCoeff (periodicBandedPacketAtom (g z.1) (S z.1) (p z.1) z.2) n *
        (UnitAddTorus.mFourier z.2.2 z.2.1 * (realL2Multiplier a ha ha₁ (V f)) z) = J z
      rw [hz, show V f z = periodicMultiscaleTransform g S p f z from hV]
    have hJ : Integrable J ((Measure.count : Measure ℤ).prod periodicPacketMeasure) := hT.congr hTJ
    have hQ : UnitAddTorus.mFourierCoeff (periodicDyadicAmbientAntiWick a ha ha₁ f) n =
        ∫ z, T z ∂periodicMultiscaleMeasure := by
      rw [periodicDyadicAmbientAntiWick, periodicAmbientAntiWick_apply_meanZero]
      exact hA
    have hrow (k : ℤ) : (∫ z, J (k, z) ∂periodicPacketMeasure) = UnitAddTorus.mFourierCoeff (U k) n := by
      refine (integral_congr_ae ?_).trans (mFourierCoeff_periodicDyadicShellSynthesis_eq_integral
        k (periodicDyadicMaskedShellCoefficients a ha ha₁ k f) n).2.symm
      filter_upwards [coeFn_periodicDyadicMaskedShellCoefficients a ha ha₁ k f] with z hz
      simp only [J, centeredPeriodicSynthesisCoefficient, g, S, p, hz]
    have hcount (k : ℤ) : (Measure.count : Measure ℤ).real ({k} : Set ℤ) = 1 := by
      simp [Measure.real]
    calc
      _ = ∫ z, T z ∂periodicMultiscaleMeasure := hQ
      _ = ∫ z, J z ∂periodicMultiscaleMeasure := integral_congr_ae hTJ
      _ = ∫ k, ∫ z, J (k, z) ∂periodicPacketMeasure ∂(Measure.count : Measure ℤ) := integral_prod J hJ
      _ = ∑' k, ∫ z, J (k, z) ∂periodicPacketMeasure := by
        rw [integral_countable hJ.integral_prod_left]
        simp only [hcount, one_smul]
      _ = ∑ k ∈ K, ∫ z, J (k, z) ∂periodicPacketMeasure := by
        apply tsum_eq_sum
        intro k hk
        have hz (z : PacketPoint) : J (k, z) = 0 := by
          simp [J, haK k hk z]
        simp_rw [hz, integral_zero]
      _ = _ := Finset.sum_congr rfl fun k _ => hrow k

/-- The mean-zero signal used for one component of the projected finite
    Fourier section. -/
noncomputable def periodicSolenoidalSectionSignal (E : Finset WaveVector)
    (hE₀ : (0 : WaveVector) ∉ E) (c : WaveVector → ComplexVelocity) (i : Fin 3) : PeriodicMeanZeroL2 :=
  ⟨periodicModeSynthesis E (fun n => lerayMode n (c n) i), (mem_periodicMeanZero _).mpr
    (by rw [mFourierCoeff_periodicModeSynthesis, if_neg hE₀])⟩

/-- The Leray projection on one mode is complex linear. -/
noncomputable def periodicLerayModeLinear (n : WaveVector) : ComplexVelocity →ₗ[ℂ] ComplexVelocity where
  toFun := lerayMode n
  map_add' u v := by simp only [lerayMode, waveDot_add_value, add_div, add_smul]; abel
  map_smul' r v := by
    simp only [lerayMode, waveDot_smul, RingHom.id_apply, mul_div_assoc, smul_sub, smul_smul]

/-- The actual finite-section Leray localization is the sum of the
    solenoidal shell syntheses of its masked component coefficients. -/
theorem periodicDyadicLerayLocalizedModes_eq_sum_shellSynthesis (K : Finset ℤ) (E : Finset WaveVector)
    (hE₀ : (0 : WaveVector) ∉ E) (hE : ∀ k ∈ K, periodicDyadicBandModes k ⊆ E)
    (a : PeriodicFramePhase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (haK : ∀ k ∉ K, ∀ z, a (k, z) = 0) (c : WaveVector → ComplexVelocity) (n : WaveVector) :
    let F (k : ℤ) (i : Fin 3) :=
      periodicDyadicMaskedShellCoefficients a ha ha₁ k (periodicSolenoidalSectionSignal E hE₀ c i)
    periodicDyadicLerayLocalizedModes E a ha ha₁ c n =
      ∑ k ∈ K, ∑ i : Fin 3, periodicDyadicShellSolenoidalModes k (F k i) (Pi.single i (1 : ℂ)) n := by
  intro F
  let f := periodicSolenoidalSectionSignal E hE₀ c
  let u (k : ℤ) (i : Fin 3) := UnitAddTorus.mFourierCoeff (periodicDyadicShellSynthesis k (F k i)) n
  let L := periodicLerayModeLinear n
  have hmode : (fun i => UnitAddTorus.mFourierCoeff (periodicDyadicAmbientAntiWick a ha ha₁ (f i)) n) =
      ∑ k ∈ K, u k := by
    funext i
    rw [periodicDyadicAmbientAntiWick_eq_sum_shellSynthesis K a ha ha₁ haK (f i)]
    simp only [u, F, f, mFourierCoeff_eq_inner_basis, inner_sum, Finset.sum_apply]
  have hbasis (v : ComplexVelocity) : ∑ i : Fin 3, v i • (Pi.single i (1 : ℂ) : ComplexVelocity) = v := by
    funext j
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rw [periodicDyadicLerayLocalizedModes_eq_full K E hE a ha ha₁ haK c]
  change L (fun i => UnitAddTorus.mFourierCoeff (periodicDyadicAmbientAntiWick a ha ha₁ (f i)) n) =
    ∑ k ∈ K, ∑ i : Fin 3, u k i • L (Pi.single i (1 : ℂ))
  rw [hmode, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  nth_rw 1 [← hbasis (u k)]
  simp only [map_sum, map_smul]

/-- Every finite Fourier section meets only finitely many dyadic bands. -/
theorem exists_periodicDyadicScaleCover (E : Finset WaveVector) :
    ∃ K : Finset ℤ, ∀ n ∈ E, ∀ k, n ∈ periodicDyadicBandModes k → k ∈ K := by
  classical
  have hcover (n : WaveVector) : ∃ A : Finset ℤ, ∀ k, n ∈ periodicDyadicBandModes k → k ∈ A := by
    by_cases hn : n = 0
    · subst n
      exact ⟨∅, fun k hk => (periodicDyadicBandModes_zero_notMem k hk).elim⟩
    have hfreq : 0 < frequencyMagnitude n := mul_pos (by positivity) (Real.sqrt_pos.mpr (waveLengthSq_pos hn))
    obtain ⟨j, hj⟩ := exists_mem_Ico_zpow hfreq (by norm_num : (1 : ℝ) < 2)
    refine ⟨{j - 1, j}, ?_⟩
    intro k hk
    have hk' := mem_periodicDyadicBandModes.mp hk
    have hupper : k ≤ j := by
      by_contra! h
      have hle : (2 : ℝ) ^ (j + 1) ≤ periodicDyadicScale k :=
        periodicDyadicScale_mono (show j + 1 ≤ k by omega)
      exact (not_lt_of_ge hle) (hk'.1.trans hj.2)
    have hlower : j - 1 ≤ k := by
      by_contra! h
      have hstep : periodicDyadicScale (k + 2) = 4 * periodicDyadicScale k := by
        rw [periodicDyadicScale, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        norm_num [periodicDyadicScale, mul_comm]
      have hle : 4 * periodicDyadicScale k ≤ periodicDyadicScale j :=
        hstep.symm.le.trans (periodicDyadicScale_mono (show k + 2 ≤ j by omega))
      exact (not_lt_of_ge (hle.trans hj.1)) hk'.2
    have he : k = j - 1 ∨ k = j := by omega
    simpa only [Finset.mem_insert, Finset.mem_singleton] using he
  choose A hA using hcover
  exact ⟨E.biUnion A, fun n hn k hk => Finset.mem_biUnion.mpr ⟨n, hn, hA n k hk⟩⟩

/-- The mask that keeps all coefficients in a finite set of dyadic shells. -/
noncomputable def periodicDyadicScaleIndicator (K : Finset ℤ) (z : PeriodicFramePhase) : ℝ :=
  if z.1 ∈ K then 1 else 0

theorem measurable_periodicDyadicScaleIndicator (K : Finset ℤ) :
    Measurable (periodicDyadicScaleIndicator K) :=
  (measurable_of_countable (fun k : ℤ => if k ∈ K then (1 : ℝ) else 0)).comp measurable_fst

theorem periodicDyadicScaleIndicator_abs_le_one (K : Finset ℤ) (z : PeriodicFramePhase) :
    |periodicDyadicScaleIndicator K z| ≤ 1 := by
  unfold periodicDyadicScaleIndicator
  split_ifs <;> norm_num

/-- A finite Fourier section has zero analysis coefficients outside any
    collection of shells that covers its modes. -/
theorem periodicDyadicGaussianIsometry_ae_eq_zero_off_cover (K : Finset ℤ) (E : Finset WaveVector)
    (hE₀ : (0 : WaveVector) ∉ E)
    (hcover : ∀ n ∈ E, ∀ k, n ∈ periodicDyadicBandModes k → k ∈ K) (d : WaveVector → ℂ) :
    let f : PeriodicMeanZeroL2 := ⟨periodicModeSynthesis E d, (mem_periodicMeanZero _).mpr
      (by rw [mFourierCoeff_periodicModeSynthesis, if_neg hE₀])⟩
    ∀ᵐ z ∂periodicMultiscaleMeasure, z.1 ∉ K → periodicDyadicGaussianIsometry f z = 0 := by
  intro f
  let g (k : ℤ) := periodicGaussianWindow (periodicDyadicScale k)
  let S := periodicDyadicBandModes
  let p := periodicDyadicBand
  let hg (k : ℤ) := lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k)
  have hp : ∀ n ≠ 0, (∑' k : ℤ, periodicBandWeight (S k) (p k) n) = 1 :=
    fun _ hn => tsum_periodicDyadicBandWeight_eq_one hn
  filter_upwards [coeFn_periodicMultiscaleIsometry g S p hg hp f] with z hV hz
  rcases z with ⟨k, w⟩
  have hb : periodicFourierBand (S k) (p k) f = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    have hnE : n ∉ E := fun h => hz (hcover n h k hn)
    change ((p k n : ℂ) * UnitAddTorus.mFourierCoeff (periodicModeSynthesis E d) n) •
      UnitAddTorus.mFourierBasis n = 0
    simp [mFourierCoeff_periodicModeSynthesis, hnE]
  have hzero : periodicPacketTransform (g k) 0 w = 0 := by
    have h := centeredPeriodicPacketTransform_eq_inner_atom (g k) (0 : PeriodicSignalL2) w
    rw [inner_zero_right] at h
    change UnitAddTorus.mFourier w.2 w.1 * periodicPacketTransform (g k) 0 w = 0 at h
    exact (mul_eq_zero.mp h).resolve_left fun hchar => by
      have hnorm := norm_periodicCharacter w.2 w.1
      rw [hchar, norm_zero] at hnorm
      exact zero_ne_one hnorm
  change periodicMultiscaleIsometry g S p hg hp f (k, w) = 0
  rw [show periodicMultiscaleIsometry g S p hg hp f (k, w) = _ from hV,
    periodicMultiscaleTransform, hb, hzero]

/-- Keeping every shell that meets a finite mean-zero Fourier section
    gives exact synthesis of that section. -/
theorem periodicDyadicAmbientAntiWick_scaleIndicator_eq_finiteModes (K : Finset ℤ) (E : Finset WaveVector)
    (hE₀ : (0 : WaveVector) ∉ E)
    (hcover : ∀ n ∈ E, ∀ k, n ∈ periodicDyadicBandModes k → k ∈ K) (d : WaveVector → ℂ) :
    periodicDyadicAmbientAntiWick (periodicDyadicScaleIndicator K) (measurable_periodicDyadicScaleIndicator K)
      (periodicDyadicScaleIndicator_abs_le_one K) (periodicModeSynthesis E d) =
        periodicModeSynthesis E d := by
  let g (k : ℤ) := periodicGaussianWindow (periodicDyadicScale k)
  let S := periodicDyadicBandModes
  let p := periodicDyadicBand
  let hg (k : ℤ) := lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k)
  have hp : ∀ n ≠ 0, (∑' k : ℤ, periodicBandWeight (S k) (p k) n) = 1 :=
    fun _ hn => tsum_periodicDyadicBandWeight_eq_one hn
  let V := periodicMultiscaleIsometry g S p hg hp
  let f : PeriodicMeanZeroL2 := ⟨periodicModeSynthesis E d, (mem_periodicMeanZero _).mpr
    (by rw [mFourierCoeff_periodicModeSynthesis, if_neg hE₀])⟩
  let M := realL2Multiplier (μ := periodicMultiscaleMeasure)
    (periodicDyadicScaleIndicator K) (measurable_periodicDyadicScaleIndicator K)
    (periodicDyadicScaleIndicator_abs_le_one K)
  have hM : M (V f) = V f := by
    apply Lp.ext
    filter_upwards [coeFn_realL2Multiplier (measurable_periodicDyadicScaleIndicator K)
      (periodicDyadicScaleIndicator_abs_le_one K) (V f),
      periodicDyadicGaussianIsometry_ae_eq_zero_off_cover K E hE₀ hcover d] with z hz hV
    rw [show M (V f) z = _ from hz]
    by_cases hk : z.1 ∈ K
    · simp [periodicDyadicScaleIndicator, hk]
    · rw [show V f z = 0 from hV hk, mul_zero]
  change periodicAmbientAntiWick g S p hg hp (periodicDyadicScaleIndicator K) _ _ f = (f : PeriodicSignalL2)
  rw [periodicAmbientAntiWick_apply_meanZero]
  change (↑((@ContinuousLinearMap.adjoint ℂ PeriodicMeanZeroL2 PeriodicMultiscaleL2 _ _ _ _ _
    periodicMeanZeroComplete _ V.toContinuousLinearMap) (M (V f))) : PeriodicSignalL2) = _
  rw [hM]
  have hV := @LinearIsometry.adjoint_comp_self ℂ _ PeriodicMeanZeroL2 PeriodicMultiscaleL2
    _ _ periodicMeanZeroComplete _ _ _ V
  exact congrArg Subtype.val (DFunLike.congr_fun hV f)

/-- Keeping the shells meeting the data section recovers the unlocalized
    solenoidal modes, even in a larger synthesis section. -/
theorem periodicDyadicLerayLocalizedModes_scaleIndicator_eq_self
    (K : Finset ℤ) (E D : Finset WaveVector) (hD₀ : (0 : WaveVector) ∉ D) (hDE : D ⊆ E)
    (hcover : ∀ n ∈ D, ∀ k, n ∈ periodicDyadicBandModes k → k ∈ K)
    (c : WaveVector → ComplexVelocity) (hc : ∀ n ∉ D, c n = 0)
    (hsol : ∀ n, waveDot n (c n) = 0) (n : WaveVector) :
    periodicDyadicLerayLocalizedModes E (periodicDyadicScaleIndicator K) (measurable_periodicDyadicScaleIndicator K)
      (periodicDyadicScaleIndicator_abs_le_one K) c n = c n := by
  have hproj (m : WaveVector) : lerayMode m (c m) = c m := lerayMode_of_solenoidal (hsol m)
  have hsection (i : Fin 3) :
      periodicModeSynthesis E (fun m => lerayMode m (c m) i) = periodicModeSynthesis D (fun m => c m i) := by
    simp only [hproj, periodicModeSynthesis]
    exact (Finset.sum_subset hDE (fun m _ hm => by simp [hc m hm])).symm
  have hmode (i : Fin 3) :
      UnitAddTorus.mFourierCoeff
        (periodicDyadicAmbientAntiWick (periodicDyadicScaleIndicator K) (measurable_periodicDyadicScaleIndicator K)
          (periodicDyadicScaleIndicator_abs_le_one K) (periodicModeSynthesis E (fun m => lerayMode m (c m) i))) n =
        c n i := by
    rw [hsection, periodicDyadicAmbientAntiWick_scaleIndicator_eq_finiteModes K D hD₀ hcover,
      mFourierCoeff_periodicModeSynthesis]
    by_cases hn : n ∈ D
    · exact if_pos hn
    · simp [hn, hc n hn]
  unfold periodicDyadicLerayLocalizedModes
  by_cases hn : n ∈ E
  · simp only [if_pos hn]
    simp_rw [hmode]
    exact hproj n
  · rw [if_neg hn, hc n (fun h => hn (hDE h))]

private theorem periodicDyadicAmbientAntiWick_sub_mask
    (a b : PeriodicFramePhase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (hb : Measurable b) (hb₁ : ∀ z, |b z| ≤ 1) (hsub : ∀ z, |a z - b z| ≤ 1)
    (f : PeriodicMeanZeroL2) :
    periodicDyadicAmbientAntiWick (fun z => a z - b z) (ha.sub hb) hsub f =
      periodicDyadicAmbientAntiWick a ha ha₁ f - periodicDyadicAmbientAntiWick b hb hb₁ f := by
  let V := periodicDyadicGaussianIsometry
  let L := @ContinuousLinearMap.adjoint ℂ PeriodicMeanZeroL2 PeriodicMultiscaleL2 _ _ _ _ _
    periodicMeanZeroComplete _ V.toContinuousLinearMap
  have hM : realL2Multiplier (fun z => a z - b z) (ha.sub hb) hsub (V f) =
      realL2Multiplier a ha ha₁ (V f) - realL2Multiplier b hb hb₁ (V f) := by
    apply Lp.ext
    filter_upwards [coeFn_realL2Multiplier (ha.sub hb) hsub (V f), coeFn_realL2Multiplier ha ha₁ (V f),
      coeFn_realL2Multiplier hb hb₁ (V f),
      Lp.coeFn_sub (realL2Multiplier a ha ha₁ (V f)) (realL2Multiplier b hb hb₁ (V f))] with z h₁ h₂ h₃ h₄
    rw [h₁, h₄, Pi.sub_apply, h₂, h₃, Complex.ofReal_sub, sub_mul]
  simp only [periodicDyadicAmbientAntiWick, periodicAmbientAntiWick_apply_meanZero]
  change (↑(L (realL2Multiplier (fun z => a z - b z) (ha.sub hb) hsub (V f))) : PeriodicSignalL2) =
    ↑(L (realL2Multiplier a ha ha₁ (V f))) - ↑(L (realL2Multiplier b hb hb₁ (V f)))
  rw [hM, map_sub]
  rfl

theorem periodicDyadicLerayLocalizedModes_sub_mask (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a b : PeriodicFramePhase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (hb : Measurable b) (hb₁ : ∀ z, |b z| ≤ 1) (hsub : ∀ z, |a z - b z| ≤ 1)
    (c : WaveVector → ComplexVelocity) (n : WaveVector) :
    periodicDyadicLerayLocalizedModes E (fun z => a z - b z) (ha.sub hb) hsub c n =
      periodicDyadicLerayLocalizedModes E a ha ha₁ c n - periodicDyadicLerayLocalizedModes E b hb hb₁ c n := by
  let f := periodicSolenoidalSectionSignal E hE₀ c
  let L := periodicLerayModeLinear n
  let A (i : Fin 3) := UnitAddTorus.mFourierCoeff (periodicDyadicAmbientAntiWick a ha ha₁ (f i)) n
  let B (i : Fin 3) := UnitAddTorus.mFourierCoeff (periodicDyadicAmbientAntiWick b hb hb₁ (f i)) n
  let C (i : Fin 3) := UnitAddTorus.mFourierCoeff
    (periodicDyadicAmbientAntiWick (fun z => a z - b z) (ha.sub hb) hsub (f i)) n
  have hC : C = A - B := by
    funext i
    simp only [A, B, C, Pi.sub_apply, periodicDyadicAmbientAntiWick_sub_mask a b ha ha₁ hb hb₁ hsub,
      mFourierCoeff_eq_inner_basis, inner_sub_right]
  unfold periodicDyadicLerayLocalizedModes
  by_cases hn : n ∈ E
  · simp only [if_pos hn]
    change L C = L A - L B
    rw [hC, map_sub]
  · simp [hn]

/-- The unretained part of a mask on a finite list of shells. -/
noncomputable def periodicDyadicResidualMask (K : Finset ℤ) (a : PeriodicFramePhase → ℝ)
    (z : PeriodicFramePhase) : ℝ :=
  periodicDyadicScaleIndicator K z - a z

theorem periodicDyadicResidualMask_bounds (K : Finset ℤ) (a : PeriodicFramePhase → ℝ)
    (ha₀ : ∀ z, 0 ≤ a z) (ha₁ : ∀ z, |a z| ≤ 1) (haK : ∀ k ∉ K, ∀ z, a (k, z) = 0)
    (z : PeriodicFramePhase) :
    0 ≤ periodicDyadicResidualMask K a z ∧ periodicDyadicResidualMask K a z ≤ 1 := by
  rcases z with ⟨k, z⟩
  by_cases hk : k ∈ K
  · have h : a (k, z) ≤ 1 := (le_abs_self _).trans (ha₁ _)
    simp only [periodicDyadicResidualMask, periodicDyadicScaleIndicator, if_pos hk]
    exact ⟨sub_nonneg.mpr h, sub_le_self _ (ha₀ _)⟩
  · simp [periodicDyadicResidualMask, periodicDyadicScaleIndicator, hk, haK k hk z]

/-- The residual in the mixed convection terms is itself a
    Leray-projected synthesis, with the complementary mask on the
    finite scale cover. -/
theorem periodicDyadicLerayLocalizedModes_residual_eq_sub (K : Finset ℤ) (E D : Finset WaveVector)
    (hE₀ : (0 : WaveVector) ∉ E) (hDE : D ⊆ E)
    (hcover : ∀ n ∈ D, ∀ k, n ∈ periodicDyadicBandModes k → k ∈ K)
    (a : PeriodicFramePhase → ℝ) (ha : Measurable a) (ha₀ : ∀ z, 0 ≤ a z)
    (ha₁ : ∀ z, |a z| ≤ 1) (haK : ∀ k ∉ K, ∀ z, a (k, z) = 0)
    (c : WaveVector → ComplexVelocity) (hc : ∀ n ∉ D, c n = 0) (hsol : ∀ n, waveDot n (c n) = 0)
    (n : WaveVector) :
    let b := periodicDyadicResidualMask K a
    let hb := (measurable_periodicDyadicScaleIndicator K).sub ha
    let hb₁ (z : PeriodicFramePhase) : |b z| ≤ 1 :=
      (abs_of_nonneg (periodicDyadicResidualMask_bounds K a ha₀ ha₁ haK z).1).trans_le
        (periodicDyadicResidualMask_bounds K a ha₀ ha₁ haK z).2
    periodicDyadicLerayLocalizedModes E b hb hb₁ c n = c n - periodicDyadicLerayLocalizedModes E a ha ha₁ c n := by
  intro b hb hb₁
  change periodicDyadicLerayLocalizedModes E (fun z => periodicDyadicScaleIndicator K z - a z) hb hb₁ c n = _
  rw [periodicDyadicLerayLocalizedModes_sub_mask E hE₀ (periodicDyadicScaleIndicator K) a
      (measurable_periodicDyadicScaleIndicator K) (periodicDyadicScaleIndicator_abs_le_one K) ha ha₁ hb₁,
    periodicDyadicLerayLocalizedModes_scaleIndicator_eq_self K E D (fun h => hE₀ (hDE h)) hDE hcover c hc hsol]

/-- The output-polarized convection pairing on a finite Fourier section. -/
noncomputable def periodicConvectionWork (E : Finset WaveVector)
    (a b c : WaveVector → ComplexVelocity) : ℂ :=
  ∑ i : Fin 3, ⟪periodicModeSynthesis E (fun n => c n i),
    periodicModeSynthesis E (fun n => fullProjectedConvection a b n i)⟫_ℂ

/-- Padding the Fourier section leaves the convection work unchanged when
    the first input and the solenoidal test field are supported on the data
    section. -/
theorem periodicConvectionWork_eq_on_support {E D : Finset WaveVector} (hDE : D ⊆ E)
    (a b c : WaveVector → ComplexVelocity) (ha : ∀ n ∉ D, a n = 0)
    (hc : ∀ n ∉ D, c n = 0) (hsol : ∀ n, waveDot n (c n) = 0) :
    periodicConvectionWork E a b c = periodicConvectionWork D a b c := by
  let f (n m : WaveVector) := (frequencyUnit * waveDot n (a m)) *
    (∑ i : Fin 3, (starRingEnd ℂ) (c n i) * b (n - m) i)
  calc
    _ = ∑ n ∈ E, ∑ m ∈ E, f n m := inner_periodicModeSynthesis_projectedConvection_eq_sum E E a b c
      (fun m hm => ha m (fun h => hm (hDE h))) (fun n _ => hsol n)
    _ = ∑ n ∈ D, ∑ m ∈ E, f n m := (Finset.sum_subset hDE fun n _ hn => by simp [f, hc n hn]).symm
    _ = ∑ n ∈ D, ∑ m ∈ D, f n m := by
      exact Finset.sum_congr rfl fun n _ => (Finset.sum_subset hDE fun m _ hm => by simp [f, ha m hm]).symm
    _ = _ := (inner_periodicModeSynthesis_projectedConvection_eq_sum D D a b c ha (fun n _ => hsol n)).symm

private noncomputable def periodicConvectionModeTerm (r : WaveVector × WaveVector × Fin 3 × Fin 3)
    (a b c : WaveVector → ComplexVelocity) : ℂ :=
  ((frequencyUnit * (r.1 r.2.2.2 : ℂ)) * a r.2.1 r.2.2.2) *
    (b (r.1 - r.2.1) r.2.2.1 * (starRingEnd ℂ) (c r.1 r.2.2.1))

private theorem sum_mul_mul_eq_sum_product {ι : Type*} (J : Finset ι) (f g h : ι → ℂ) :
    (∑ s ∈ J, f s) * ((∑ t ∈ J, g t) * (∑ u ∈ J, h u)) =
      ∑ q ∈ J ×ˢ (J ×ˢ J), f q.1 * (g q.2.1 * h q.2.2) := by
  rw [Finset.sum_product, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_product, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.mul_sum, Finset.mul_sum]

private theorem periodicConvectionModeTerm_sum {ι : Type*} (J : Finset ι)
    (r : WaveVector × WaveVector × Fin 3 × Fin 3)
    (a b c : ι → WaveVector → ComplexVelocity) :
    periodicConvectionModeTerm r (∑ j ∈ J, a j) (∑ j ∈ J, b j) (∑ j ∈ J, c j) =
      ∑ q ∈ J ×ˢ (J ×ˢ J), periodicConvectionModeTerm r (a q.1) (b q.2.1) (c q.2.2) := by
  simp only [periodicConvectionModeTerm, Finset.sum_apply, map_sum]
  rw [Finset.mul_sum]
  exact sum_mul_mul_eq_sum_product _ _ _ _

/-- A larger Fourier section gives the same pairing for three shell
    syntheses, provided it contains the first input and output bands. -/
theorem periodicConvectionWork_shellSolenoidal_eq_form (E : Finset WaveVector) (k₁ k₂ k₃ : ℤ)
    (hE₁ : periodicDyadicBandModes k₁ ⊆ E) (hE₃ : periodicDyadicBandModes k₃ ⊆ E)
    (F₁ F₂ F₃ : PeriodicPhaseL2) (e₁ e₂ e₃ : ComplexVelocity) :
    periodicConvectionWork E (periodicDyadicShellSolenoidalModes k₁ F₁ e₁)
      (periodicDyadicShellSolenoidalModes k₂ F₂ e₂) (periodicDyadicShellSolenoidalModes k₃ F₃ e₃) =
      periodicDyadicConvectionCoefficientForm k₁ k₂ k₃ F₁ F₂ F₃ e₁ e₂ e₃ := by
  let a := periodicDyadicShellSolenoidalModes k₁ F₁ e₁
  let b := periodicDyadicShellSolenoidalModes k₂ F₂ e₂
  let c := periodicDyadicShellSolenoidalModes k₃ F₃ e₃
  let f (n m : WaveVector) := (frequencyUnit * waveDot n (a m)) *
    (∑ i : Fin 3, (starRingEnd ℂ) (c n i) * b (n - m) i)
  have hleft (m : WaveVector) (hm : m ∉ periodicDyadicBandModes k₁) : a m = 0 :=
    periodicDyadicShellSolenoidalModes_eq_zero_of_notMem k₁ F₁ e₁ hm
  have hright (n : WaveVector) (hn : n ∉ periodicDyadicBandModes k₃) : c n = 0 :=
    periodicDyadicShellSolenoidalModes_eq_zero_of_notMem k₃ F₃ e₃ hn
  have hsol (n : WaveVector) : waveDot n (c n) = 0 := waveDot_periodicDyadicShellSolenoidalModes k₃ F₃ e₃ n
  calc
    _ = ∑ n ∈ E, ∑ m ∈ E, f n m :=
      inner_periodicModeSynthesis_projectedConvection_eq_sum E E a b c
        (fun m hm => hleft m (fun h => hm (hE₁ h))) (fun n _ => hsol n)
    _ = ∑ n ∈ periodicDyadicBandModes k₃, ∑ m ∈ E, f n m := (Finset.sum_subset hE₃ fun n _ hn => by
      simp [f, hright n hn]).symm
    _ = ∑ n ∈ periodicDyadicBandModes k₃, ∑ m ∈ periodicDyadicBandModes k₁, f n m := by
      exact Finset.sum_congr rfl fun n _ => (Finset.sum_subset hE₁ fun m _ hm => by simp [f, hleft m hm]).symm
    _ = _ := (inner_periodicModeSynthesis_projectedConvection_eq_sum _ _ a b c hleft (fun n _ => hsol n)).symm.trans
      (inner_periodicDyadicShellSolenoidal_convection_eq_integral k₁ k₂ k₃ F₁ F₂ F₃ e₁ e₂ e₃).2

/-- The signed kernel pairs three independently localized finite sections,
    summed over their shells and vector components. -/
theorem periodicConvectionWork_localized_inputs_eq_sum_coefficientForm (K : Finset ℤ) (E : Finset WaveVector)
    (hE₀ : (0 : WaveVector) ∉ E) (hE : ∀ k ∈ K, periodicDyadicBandModes k ⊆ E)
    (a : Fin 3 → PeriodicFramePhase → ℝ) (ha : ∀ j, Measurable (a j)) (ha₁ : ∀ j z, |a j z| ≤ 1)
    (haK : ∀ j k, k ∉ K → ∀ z, a j (k, z) = 0) (c : Fin 3 → WaveVector → ComplexVelocity) :
    let J := K ×ˢ (Finset.univ : Finset (Fin 3))
    let v (i : Fin 3) := periodicDyadicLerayLocalizedModes E (a i) (ha i) (ha₁ i) (c i)
    let F (i : Fin 3) (s : ℤ × Fin 3) := periodicDyadicMaskedShellCoefficients (a i) (ha i) (ha₁ i) s.1
      (periodicSolenoidalSectionSignal E hE₀ (c i) s.2)
    periodicConvectionWork E (v 0) (v 1) (v 2) =
      ∑ s ∈ J, ∑ t ∈ J, ∑ u ∈ J, periodicDyadicConvectionCoefficientForm s.1 t.1 u.1
        (F 0 s) (F 1 t) (F 2 u) (Pi.single s.2 (1 : ℂ)) (Pi.single t.2 (1 : ℂ)) (Pi.single u.2 (1 : ℂ)) := by
  intro J v F
  let A (i : Fin 3) (s : ℤ × Fin 3) :=
    periodicDyadicShellSolenoidalModes s.1 (F i s) (Pi.single s.2 (1 : ℂ))
  let T := E ×ˢ (E ×ˢ ((Finset.univ : Finset (Fin 3)) ×ˢ (Finset.univ : Finset (Fin 3))))
  have hv (i : Fin 3) : v i = ∑ s ∈ J, A i s := by
    funext n
    change periodicDyadicLerayLocalizedModes E (a i) (ha i) (ha₁ i) (c i) n = _
    rw [periodicDyadicLerayLocalizedModes_eq_sum_shellSynthesis K E hE₀ hE _ _ _ (haK i) (c i)]
    simp only [J, Finset.sum_apply, Finset.sum_product, A, F]
  have hmode : periodicConvectionWork E (v 0) (v 1) (v 2) =
      ∑ r ∈ T, periodicConvectionModeTerm r (v 0) (v 1) (v 2) := by
    have hv₀ (n : WaveVector) (hn : n ∉ E) : v 0 n = 0 := by simp [v, periodicDyadicLerayLocalizedModes, hn]
    have hv₂ (n : WaveVector) (hn : n ∈ E) : waveDot n (v 2 n) = 0 := by simp [v, periodicDyadicLerayLocalizedModes, hn]
    exact (inner_periodicModeSynthesis_projectedConvection_eq_sum E E _ _ _ hv₀ hv₂).trans
      (sum_convection_of_fourier_modes E E _ _ _)
  calc
    _ = ∑ r ∈ T, periodicConvectionModeTerm r (v 0) (v 1) (v 2) := hmode
    _ = ∑ r ∈ T, ∑ q ∈ J ×ˢ (J ×ˢ J), periodicConvectionModeTerm r (A 0 q.1) (A 1 q.2.1) (A 2 q.2.2) := by
      apply Finset.sum_congr rfl
      intro r _
      rw [hv 0, hv 1, hv 2, periodicConvectionModeTerm_sum]
    _ = ∑ q ∈ J ×ˢ (J ×ˢ J), ∑ r ∈ T, periodicConvectionModeTerm r (A 0 q.1) (A 1 q.2.1) (A 2 q.2.2) :=
      Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl
      intro s hs
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro u hu
      have hbandS := hE s.1 (Finset.mem_product.mp hs).1
      have hbandU := hE u.1 (Finset.mem_product.mp hu).1
      calc
        _ = ∑ n ∈ E, ∑ m ∈ E, (frequencyUnit * waveDot n (A 0 s m)) *
            (∑ i : Fin 3, (starRingEnd ℂ) (A 2 u n i) * A 1 t (n - m) i) :=
          (sum_convection_of_fourier_modes E E _ _ _).symm
        _ = periodicConvectionWork E (A 0 s) (A 1 t) (A 2 u) :=
          (inner_periodicModeSynthesis_projectedConvection_eq_sum E E _ _ _
            (fun m hm => periodicDyadicShellSolenoidalModes_eq_zero_of_notMem _ _ _ (fun h => hm (hbandS h)))
            (fun n _ => waveDot_periodicDyadicShellSolenoidalModes _ _ _ n)).symm
        _ = _ := periodicConvectionWork_shellSolenoidal_eq_form E s.1 t.1 u.1 hbandS hbandU _ _ _ _ _ _

/-- Sum the coefficient-space convection form over the retained shells
    and the three coordinate polarizations in each slot. -/
noncomputable def periodicDyadicConvectionCoefficientSum (K : Finset ℤ)
    (F₁ F₂ F₃ : ℤ × Fin 3 → PeriodicPhaseL2) : ℂ :=
  let J := K ×ˢ (Finset.univ : Finset (Fin 3))
  ∑ s ∈ J, ∑ t ∈ J, ∑ u ∈ J, periodicDyadicConvectionCoefficientForm s.1 t.1 u.1
    (F₁ s) (F₂ t) (F₃ u) (Pi.single s.2 (1 : ℂ)) (Pi.single t.2 (1 : ℂ)) (Pi.single u.2 (1 : ℂ))

/-- The signed kernel representation for three masks applied to the same
    finite velocity section. -/
theorem periodicConvectionWork_localized_eq_sum_coefficientForm (K : Finset ℤ) (E : Finset WaveVector)
    (hE₀ : (0 : WaveVector) ∉ E) (hE : ∀ k ∈ K, periodicDyadicBandModes k ⊆ E)
    (a : Fin 3 → PeriodicFramePhase → ℝ) (ha : ∀ j, Measurable (a j)) (ha₁ : ∀ j z, |a j z| ≤ 1)
    (haK : ∀ j k, k ∉ K → ∀ z, a j (k, z) = 0) (c : WaveVector → ComplexVelocity) :
    let v (i : Fin 3) := periodicDyadicLerayLocalizedModes E (a i) (ha i) (ha₁ i) c
    let F (i : Fin 3) (s : ℤ × Fin 3) := periodicDyadicMaskedShellCoefficients (a i) (ha i) (ha₁ i) s.1
      (periodicSolenoidalSectionSignal E hE₀ c s.2)
    periodicConvectionWork E (v 0) (v 1) (v 2) = periodicDyadicConvectionCoefficientSum K (F 0) (F 1) (F 2) :=
  periodicConvectionWork_localized_inputs_eq_sum_coefficientForm K E hE₀ hE a ha ha₁ haK (fun _ => c)

private structure FinitePeriodicShellMask (K : Finset ℤ) where
  value : PeriodicFramePhase → ℝ
  measurable_value : Measurable value
  bounded_value : ∀ z, |value z| ≤ 1
  zero_off : ∀ k ∉ K, ∀ z, value (k, z) = 0

/-- The actual nonlinear work against the Leray-localized field is the
    sum of the two signed mixed coefficient forms. Their input
    coefficients are the full, retained, and residual shell coefficients. -/
theorem re_periodicConvectionWork_localized_eq_mixed_coefficientSums
    (K : Finset ℤ) (E D : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (hDE : D ⊆ E)
    (hE : ∀ k ∈ K, periodicDyadicBandModes k ⊆ E)
    (hcover : ∀ n ∈ D, ∀ k, n ∈ periodicDyadicBandModes k → k ∈ K)
    (hER : ∀ n, -n ∈ E ↔ n ∈ E)
    (a : PeriodicFramePhase → ℝ) (ha : Measurable a) (ha₀ : ∀ z, 0 ≤ a z)
    (ha₁ : ∀ z, |a z| ≤ 1) (haK : ∀ k ∉ K, ∀ z, a (k, z) = 0)
    (haR : ∀ k x q, a (k, (x, -q)) = a (k, (x, q)))
    (c : WaveVector → ComplexVelocity) (hc : ∀ n ∉ D, c n = 0)
    (hcR : ∀ n, c (-n) = conjugateVelocity (c n)) (hsol : ∀ n, waveDot n (c n) = 0) :
    let v := periodicDyadicLerayLocalizedModes E a ha ha₁ c
    let b := periodicDyadicResidualMask K a
    let hb := (measurable_periodicDyadicScaleIndicator K).sub ha
    let hb₁ (z : PeriodicFramePhase) : |b z| ≤ 1 :=
      (abs_of_nonneg (periodicDyadicResidualMask_bounds K a ha₀ ha₁ haK z).1).trans_le
        (periodicDyadicResidualMask_bounds K a ha₀ ha₁ haK z).2
    let f := periodicSolenoidalSectionSignal E hE₀ c
    let Full (s : ℤ × Fin 3) := periodicDyadicMaskedShellCoefficients (periodicDyadicScaleIndicator K)
      (measurable_periodicDyadicScaleIndicator K) (periodicDyadicScaleIndicator_abs_le_one K) s.1 (f s.2)
    let Retained (s : ℤ × Fin 3) := periodicDyadicMaskedShellCoefficients a ha ha₁ s.1 (f s.2)
    let Residual (s : ℤ × Fin 3) := periodicDyadicMaskedShellCoefficients b hb hb₁ s.1 (f s.2)
    (periodicConvectionWork E c c v).re =
      (periodicDyadicConvectionCoefficientSum K Residual Full Retained +
        periodicDyadicConvectionCoefficientSum K Retained Residual Retained).re := by
  intro v b hb hb₁ f Full Retained Residual
  let full : FinitePeriodicShellMask K :=
    ⟨periodicDyadicScaleIndicator K, measurable_periodicDyadicScaleIndicator K,
      periodicDyadicScaleIndicator_abs_le_one K, fun k hk z => if_neg hk⟩
  let kept : FinitePeriodicShellMask K := ⟨a, ha, ha₁, haK⟩
  let residual : FinitePeriodicShellMask K := ⟨b, hb, hb₁, fun k hk z => by
    simp [b, periodicDyadicResidualMask, periodicDyadicScaleIndicator, hk, haK k hk z]⟩
  let modes (M : FinitePeriodicShellMask K) := periodicDyadicLerayLocalizedModes E M.value M.measurable_value M.bounded_value c
  let coeff (M : FinitePeriodicShellMask K) (s : ℤ × Fin 3) :=
    periodicDyadicMaskedShellCoefficients M.value M.measurable_value M.bounded_value s.1 (f s.2)
  have hpair (M N P : FinitePeriodicShellMask K) :
      periodicConvectionWork E (modes M) (modes N) (modes P) =
        periodicDyadicConvectionCoefficientSum K (coeff M) (coeff N) (coeff P) := by
    let masks : Fin 3 → FinitePeriodicShellMask K := ![M, N, P]
    exact periodicConvectionWork_localized_eq_sum_coefficientForm K E hE₀ hE (fun i => (masks i).value)
      (fun i => (masks i).measurable_value) (fun i => (masks i).bounded_value)
      (fun i => (masks i).zero_off) c
  have hfull : modes full = c := funext fun n =>
    periodicDyadicLerayLocalizedModes_scaleIndicator_eq_self K E D (fun h => hE₀ (hDE h)) hDE hcover c hc hsol n
  have hres : modes residual = c - v := funext fun n =>
    periodicDyadicLerayLocalizedModes_residual_eq_sub K E D hE₀ hDE hcover a ha ha₀ ha₁ haK c hc hsol n
  have hcSum : Summable (fun n => ‖c n‖) :=
    summable_of_ne_finset_zero (s := D) fun n hn => by rw [hc n hn, norm_zero]
  have hmix : (periodicConvectionWork E c c v).re =
      (periodicConvectionWork E (c - v) c v).re + (periodicConvectionWork E v (c - v) v).re := by
    simpa only [periodicConvectionWork, Complex.re_sum] using
      re_inner_periodicDyadicLeray_convection_eq_mixed E hER hE₀ a ha ha₁ haR c hcR hcSum
  have hfirst : periodicConvectionWork E (c - v) c v =
      periodicDyadicConvectionCoefficientSum K Residual Full Retained := by
    exact (congrArg₂ (fun u w => periodicConvectionWork E u w v) hres.symm hfull.symm).trans
      (hpair residual full kept)
  have hsecond : periodicConvectionWork E v (c - v) v =
      periodicDyadicConvectionCoefficientSum K Retained Residual Retained := by
    exact (congrArg (fun u => periodicConvectionWork E v u v) hres.symm).trans (hpair kept residual kept)
  rw [hmix, hfirst, hsecond, Complex.add_re]

end NavierStokes
