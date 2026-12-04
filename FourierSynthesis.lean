import FourierMoments
import GalerkinSynthesis
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Smooth spatial synthesis from Fourier moments

The differentiated series is absolutely summable at every order. Its first
derivative has the usual Fourier multiplier, and iterating this identity gives
smoothness on the spatial covering space.
-/

open Set
open scoped ContDiff ComplexConjugate

namespace NavierStokes

noncomputable def scalarFourierSeries (c : WaveVector → ℂ) (x : Space) : ℂ :=
  ∑' k, c k * modeCharacter k x

noncomputable def velocityFourierSeries (c : WaveVector → ComplexVelocity) (x : Space) : ComplexVelocity :=
  fun i => scalarFourierSeries (fun k => c k i) x

noncomputable def partialFourierCoeff (i : Fin 3) (c : WaveVector → ℂ) (k : WaveVector) : ℂ :=
  (frequencyUnit * (k i : ℂ)) * c k

theorem norm_modePhase_le (k : WaveVector) : ‖modePhase k‖ ≤ (2 * Real.pi) * waveSize k := by
  have hsize := waveSize_nonneg k
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [modePhase_apply]
  calc
    _ ≤ ∑ i : Fin 3, ‖(x i : ℂ) * (frequencyUnit * (k i : ℂ))‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin 3, (2 * Real.pi * ‖x‖) * |(k i : ℝ)| := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, norm_mul, norm_frequencyUnit, Complex.norm_intCast, Complex.norm_real]
      exact (mul_le_mul_of_nonneg_right (norm_le_pi_norm x i) (by positivity)).trans_eq (by ring)
    _ = _ := by rw [← Finset.mul_sum]; unfold waveSize; ring

private noncomputable def scalarModeFDeriv (c : WaveVector → ℂ) (k : WaveVector) (x : Space) :
    Space →L[ℝ] ℂ := (c k * modeCharacter k x) • modePhase k

private theorem hasFDerivAt_scalarMode (c : WaveVector → ℂ) (k : WaveVector) (x : Space) :
    HasFDerivAt (fun y => c k * modeCharacter k y) (scalarModeFDeriv c k x) x := by
  have h := (((Complex.hasStrictFDerivAt_exp_real (modePhase k x)).hasFDerivAt).comp x
    (modePhase k).hasFDerivAt).const_mul (c k)
  change HasFDerivAt (fun y => c k * modeCharacter k y) _ x at h
  convert h using 1
  apply ContinuousLinearMap.ext
  intro y
  change (c k * modeCharacter k x) * modePhase k y = c k * (modeCharacter k x * modePhase k y)
  exact mul_assoc _ _ _

theorem hasFDerivAt_modeCharacter (k : WaveVector) (x : Space) :
    HasFDerivAt (modeCharacter k) (modeCharacter k x • modePhase k) x := by
  simpa only [scalarModeFDeriv, one_mul] using hasFDerivAt_scalarMode (fun _ => 1) k x

private theorem norm_scalarModeFDeriv_le (c : WaveVector → ℂ) (k : WaveVector) (x : Space) :
    ‖scalarModeFDeriv c k x‖ ≤ (2 * Real.pi) * (waveWeight 1 k * ‖c k‖) := by
  rw [scalarModeFDeriv, norm_smul, norm_mul, norm_modeCharacter, mul_one, waveWeight, pow_one]
  calc
    _ ≤ ‖c k‖ * ((2 * Real.pi) * waveSize k) := mul_le_mul_of_nonneg_left (norm_modePhase_le k) (norm_nonneg _)
    _ ≤ _ := by nlinarith [norm_nonneg (c k), Real.pi_pos, mul_nonneg (norm_nonneg (c k)) Real.pi_pos.le]

private theorem summable_norm_scalarModeFDeriv {c : WaveVector → ℂ}
    (h₁ : Summable (fun k => waveWeight 1 k * ‖c k‖)) (x : Space) :
    Summable (fun k => ‖scalarModeFDeriv c k x‖) :=
  (h₁.mul_left (2 * Real.pi)).of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => norm_scalarModeFDeriv_le c k x)

private theorem hasFDerivAt_scalarFourierSeries {c : WaveVector → ℂ}
    (h₀ : Summable (fun k => ‖c k‖)) (h₁ : Summable (fun k => waveWeight 1 k * ‖c k‖)) (x : Space) :
    HasFDerivAt (scalarFourierSeries c) (∑' k, scalarModeFDeriv c k x) x := by
  refine hasFDerivAt_tsum (x₀ := (0 : Space)) (h₁.mul_left (2 * Real.pi))
    (hasFDerivAt_scalarMode c) (norm_scalarModeFDeriv_le c) ?_ x
  exact Summable.of_norm (by simpa only [norm_mul, norm_modeCharacter, mul_one] using h₀)

theorem hasSum_scalarFourierSeries_fderiv_apply {c : WaveVector → ℂ}
    (h₀ : Summable (fun k => ‖c k‖)) (h₁ : Summable (fun k => waveWeight 1 k * ‖c k‖)) (x w : Space) :
    HasSum (fun k => (c k * modeCharacter k x) * modePhase k w) (fderiv ℝ (scalarFourierSeries c) x w) := by
  rw [(hasFDerivAt_scalarFourierSeries h₀ h₁ x).fderiv]
  let ev := ContinuousLinearMap.apply ℝ ℂ w
  have he := (summable_norm_scalarModeFDeriv h₁ x).of_norm.hasSum.map ev ev.continuous
  exact he

theorem continuous_scalarFourierSeries {c : WaveVector → ℂ} (h : Summable (fun k => ‖c k‖)) :
    Continuous (scalarFourierSeries c) :=
  continuous_tsum (fun k => continuous_const.mul (smooth_modeCharacter k).continuous) h
    (fun k x => by rw [norm_mul, norm_modeCharacter, mul_one])

private theorem summable_scalarFourierSeries_terms {c : WaveVector → ℂ}
    (h : Summable (fun k => ‖c k‖)) (x : Space) : Summable (fun k => c k * modeCharacter k x) :=
  Summable.of_norm (by simpa only [norm_mul, norm_modeCharacter, mul_one] using h)

/-- The spatial derivative is synthesized by multiplying each amplitude by `2π i kᵢ`. -/
theorem scalarFourierSeries_partial {c : WaveVector → ℂ}
    (h₀ : Summable (fun k => ‖c k‖)) (h₁ : Summable (fun k => waveWeight 1 k * ‖c k‖))
    (x : Space) (i : Fin 3) : complexSpatialDerivative i (scalarFourierSeries c) x =
      scalarFourierSeries (partialFourierCoeff i c) x := by
  rw [complexSpatialDerivative, (hasFDerivAt_scalarFourierSeries h₀ h₁ x).fderiv]
  let ev := ContinuousLinearMap.apply ℝ ℂ (basis i)
  change ev (∑' k, scalarModeFDeriv c k x) = _
  rw [ev.map_tsum (summable_norm_scalarModeFDeriv h₁ x).of_norm]
  apply tsum_congr
  intro k
  change (c k * modeCharacter k x) * modePhase k (basis i) = partialFourierCoeff i c k * modeCharacter k x
  rw [modePhase_basis, partialFourierCoeff]
  ring

private theorem space_eq_sum_basis (x : Space) : x = ∑ i : Fin 3, x i • basis i := by
  classical
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply]
  rw [Finset.sum_eq_single j]
  · simp [basis]
  · intro i _ hi
    simp [basis, Pi.single_eq_of_ne hi.symm]
  · simp

theorem scalarFourierSeries_fderiv {c : WaveVector → ℂ}
    (h₀ : Summable (fun k => ‖c k‖)) (h₁ : Summable (fun k => waveWeight 1 k * ‖c k‖))
    (x : Space) : fderiv ℝ (scalarFourierSeries c) x =
      ∑ i : Fin 3, (ContinuousLinearMap.proj i).smulRight (scalarFourierSeries (partialFourierCoeff i c) x) := by
  ext y
  calc
    _ = ∑ i : Fin 3, y i • fderiv ℝ (scalarFourierSeries c) x (basis i) := by
      conv_lhs => rw [space_eq_sum_basis y]
      simp only [map_sum, map_smul]
    _ = _ := by
      simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
      exact Finset.sum_congr rfl fun i _ => congrArg (fun z : ℂ => y i • z) (scalarFourierSeries_partial h₀ h₁ x i)

theorem summable_weight_partialFourierCoeff {c : WaveVector → ℂ} (p : ℕ) (i : Fin 3)
    (h : Summable (fun k => waveWeight (p + 1) k * ‖c k‖)) :
    Summable (fun k => waveWeight p k * ‖partialFourierCoeff i c k‖) := by
  apply (h.mul_left (2 * Real.pi)).of_nonneg_of_le
  · exact fun k => mul_nonneg (waveWeight_nonneg p k) (norm_nonneg _)
  · intro k
    rw [partialFourierCoeff, norm_mul, norm_mul, norm_frequencyUnit, Complex.norm_intCast]
    have hc : |(k i : ℝ)| ≤ waveWeight 1 k := by simpa only [pow_one] using wave_coordinate_pow_le_waveWeight 1 k i
    calc
      _ = ((2 * Real.pi) * waveWeight p k * ‖c k‖) * |(k i : ℝ)| := by ring
      _ ≤ ((2 * Real.pi) * waveWeight p k * ‖c k‖) * waveWeight 1 k :=
        mul_le_mul_of_nonneg_left hc (mul_nonneg (mul_nonneg (by positivity) (waveWeight_nonneg p k)) (norm_nonneg _))
      _ = _ := by rw [waveWeight_add_exponent]; ring

theorem smooth_scalarFourierSeries (c : WaveVector → ℂ)
    (h : ∀ p : ℕ, Summable (fun k => waveWeight p k * ‖c k‖)) : ContDiff ℝ ∞ (scalarFourierSeries c) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing c with
  | zero =>
    simpa only [Nat.cast_zero, contDiff_zero] using
      continuous_scalarFourierSeries (by simpa only [waveWeight, pow_zero, one_mul] using h 0)
  | succ n ih =>
    have h₀ : Summable (fun k => ‖c k‖) := by simpa only [waveWeight, pow_zero, one_mul] using h 0
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hasFDerivAt_scalarFourierSeries h₀ (h 1) x).differentiableAt, by simp, ?_⟩
    have he := funext (scalarFourierSeries_fderiv h₀ (h 1))
    rw [he]
    apply ContDiff.sum
    intro i _
    let L := (ContinuousLinearMap.smulRightL ℝ Space ℂ) (ContinuousLinearMap.proj i)
    exact L.contDiff.comp (ih (partialFourierCoeff i c) (fun p => summable_weight_partialFourierCoeff p i (h (p + 1))))

/-- Every polynomial moment suffices for smoothness of the synthesized velocity in space. -/
theorem smooth_velocityFourierSeries (c : WaveVector → ComplexVelocity)
    (h : ∀ p : ℕ, Summable (fun k => waveWeight p k * ‖c k‖)) : ContDiff ℝ ∞ (velocityFourierSeries c) := by
  apply contDiff_pi.mpr
  intro i
  apply smooth_scalarFourierSeries
  intro p
  exact (h p).of_nonneg_of_le (fun k => mul_nonneg (waveWeight_nonneg p k) (norm_nonneg _))
    (fun k => mul_le_mul_of_nonneg_left (norm_le_pi_norm (c k) i) (waveWeight_nonneg p k))

theorem velocityFourierSeries_periodic (c : WaveVector → ComplexVelocity) (x : Space) (i : Fin 3) :
    velocityFourierSeries c (x + basis i) = velocityFourierSeries c x := by
  funext j
  simp only [velocityFourierSeries, scalarFourierSeries, modeCharacter_periodic]

theorem velocityFourierSeries_im_zero {c : WaveVector → ComplexVelocity}
    (hc : Summable (fun k => ‖c k‖)) (hreal : ∀ k, c (-k) = conjugateVelocity (c k)) (x : Space) (i : Fin 3) :
    (velocityFourierSeries c x i).im = 0 := by
  have hs : Summable (fun k => ‖c k i‖) :=
    hc.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => norm_le_pi_norm (c k) i)
  apply Complex.conj_eq_iff_im.mp
  change Complex.conjCLE.toContinuousLinearMap (∑' k, c k i * modeCharacter k x) = _
  rw [Complex.conjCLE.toContinuousLinearMap.map_tsum (summable_scalarFourierSeries_terms hs x)]
  change (∑' k, conj (c k i * modeCharacter k x)) = ∑' k, c k i * modeCharacter k x
  rw [← (Equiv.neg WaveVector).tsum_eq (fun k => c k i * modeCharacter k x)]
  apply tsum_congr
  intro k
  have hm : modeCharacter (-k) x = conj (modeCharacter k x) := by
    simp only [modeCharacter_eq_mFourier, UnitAddTorus.mFourier_neg]
  change conj (c k i * modeCharacter k x) = c (-k) i * modeCharacter (-k) x
  rw [hreal k, hm, map_mul]
  rfl

theorem sum_tsum_comm_of_summable {ι κ : Type*} {S : Finset ι} {F : ι → κ → ℂ}
    (h : ∀ i ∈ S, Summable (F i)) :
    Summable (fun k => ∑ i ∈ S, F i k) ∧ (∑ i ∈ S, ∑' k, F i k) = ∑' k, ∑ i ∈ S, F i k := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have h₁ := h i (Finset.mem_insert_self i S)
    obtain ⟨h₂, he⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    simp only [Finset.sum_insert hi]
    exact ⟨h₁.add h₂, by rw [he, h₁.tsum_add h₂]⟩

theorem scalarFourierSeries_laplacian {c : WaveVector → ℂ}
    (h : ∀ p : ℕ, Summable (fun k => waveWeight p k * ‖c k‖)) (x : Space) :
    complexSpatialLaplacian (scalarFourierSeries c) x =
      scalarFourierSeries (fun k => (-((2 * Real.pi) ^ 2 * waveLengthSq k) : ℝ) * c k) x := by
  have h₀ : Summable (fun k => ‖c k‖) := by simpa only [waveWeight, pow_zero, one_mul] using h 0
  have h₁ (i : Fin 3) : Summable (fun k => waveWeight 1 k * ‖partialFourierCoeff i c k‖) :=
    summable_weight_partialFourierCoeff 1 i (h 2)
  have hpartial (i : Fin 3) : complexSpatialDerivative i (scalarFourierSeries c) =
      scalarFourierSeries (partialFourierCoeff i c) :=
    funext fun y => scalarFourierSeries_partial h₀ (h 1) y i
  have hsecond (i : Fin 3) : complexSpatialDerivative i (complexSpatialDerivative i (scalarFourierSeries c)) x =
      scalarFourierSeries (partialFourierCoeff i (partialFourierCoeff i c)) x := by
    rw [hpartial i]
    exact scalarFourierSeries_partial
      (by simpa only [waveWeight, pow_zero, one_mul] using summable_weight_partialFourierCoeff 0 i (h 1))
      (h₁ i) x i
  have hterms (i : Fin 3) : Summable
      (fun k => partialFourierCoeff i (partialFourierCoeff i c) k * modeCharacter k x) := by
    apply summable_scalarFourierSeries_terms _ x
    simpa only [waveWeight, pow_zero, one_mul] using (summable_weight_partialFourierCoeff 0 i (h₁ i))
  simp_rw [complexSpatialLaplacian, hsecond, scalarFourierSeries]
  rw [(sum_tsum_comm_of_summable (fun i _ => hterms i)).2]
  apply tsum_congr
  intro k
  have hf : frequencyUnit * frequencyUnit = -((2 * Real.pi) ^ 2 : ℝ) := by
    push_cast
    unfold frequencyUnit
    calc
      _ = (2 * (Real.pi : ℂ)) ^ 2 * Complex.I ^ 2 := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  have hk : (∑ i : Fin 3, (k i : ℂ) ^ 2) = (waveLengthSq k : ℂ) := by simp [waveLengthSq]
  calc
    _ = (frequencyUnit * frequencyUnit) * (∑ i : Fin 3, (k i : ℂ) ^ 2) * (c k * modeCharacter k x) := by
      simp only [partialFourierCoeff, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [hf, hk]; push_cast; ring

theorem velocityFourierSeries_solenoidal {c : WaveVector → ComplexVelocity}
    (hc : ∀ p : ℕ, Summable (fun k => waveWeight p k * ‖c k‖))
    (hdiv : ∀ k, waveDot k (c k) = 0) (x : Space) :
    (∑ i, complexSpatialDerivative i (fun y => velocityFourierSeries c y i) x) = 0 := by
  have hi (i : Fin 3) (p : ℕ) : Summable (fun k => waveWeight p k * ‖c k i‖) :=
    (hc p).of_nonneg_of_le (fun k => mul_nonneg (waveWeight_nonneg p k) (norm_nonneg _))
      (fun k => mul_le_mul_of_nonneg_left (norm_le_pi_norm (c k) i) (waveWeight_nonneg p k))
  have h₀ (i : Fin 3) : Summable (fun k => ‖c k i‖) := by
    simpa only [waveWeight, pow_zero, one_mul] using hi i 0
  have hpartial (i : Fin 3) : complexSpatialDerivative i (fun y => velocityFourierSeries c y i) x =
      scalarFourierSeries (partialFourierCoeff i (fun k => c k i)) x :=
    scalarFourierSeries_partial (h₀ i) (hi i 1) x i
  have hterms (i : Fin 3) : Summable
      (fun k => partialFourierCoeff i (fun k => c k i) k * modeCharacter k x) := by
    apply summable_scalarFourierSeries_terms _ x
    simpa only [waveWeight, pow_zero, one_mul] using (summable_weight_partialFourierCoeff 0 i (hi i 1))
  simp_rw [hpartial, scalarFourierSeries]
  rw [(sum_tsum_comm_of_summable (fun i _ => hterms i)).2]
  have he (k : WaveVector) : (∑ i : Fin 3, partialFourierCoeff i (fun k => c k i) k * modeCharacter k x) = 0 := by
    calc
      _ = frequencyUnit * waveDot k (c k) * modeCharacter k x := by
        simp [partialFourierCoeff, waveDot, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      _ = 0 := by rw [hdiv]; simp
  simp only [he, tsum_zero]

/-- A uniform majorant gives joint continuity in space and the parameter. -/
theorem continuousOn_scalarFourierSeries_family {J : Type*} [TopologicalSpace J] {I : Set J}
    {c : J → WaveVector → ℂ} {g : WaveVector → ℝ} (hg : Summable g)
    (hc : ∀ k, ContinuousOn (fun t => c t k) I) (hbound : ∀ t ∈ I, ∀ k, ‖c t k‖ ≤ g k) :
    ContinuousOn (fun z : Space × J => scalarFourierSeries (c z.2) z.1) (univ ×ˢ I) := by
  refine continuousOn_tsum (u := g) ?_ hg ?_
  · intro k
    exact ((hc k).comp continuous_snd.continuousOn (fun _ hz => hz.2)).mul
      ((smooth_modeCharacter k).continuous.comp continuous_fst).continuousOn
  · intro k z hz
    simpa only [norm_mul, norm_modeCharacter, mul_one] using hbound z.2 hz.2 k

theorem continuousOn_velocityFourierSeries_family {J : Type*} [TopologicalSpace J] {I : Set J}
    {c : J → WaveVector → ComplexVelocity} {K : ℝ}
    (hc : ∀ k, ContinuousOn (fun t => c t k) I)
    (hbound : ∀ t ∈ I, Summable (fun k => waveWeight 6 k * ‖c t k‖) ∧
      (∑' k, waveWeight 6 k * ‖c t k‖) ≤ K) :
    ContinuousOn (fun z : Space × J => velocityFourierSeries (c z.2) z.1) (univ ×ˢ I) := by
  obtain ⟨g, hg, h⟩ := exists_summable_waveWeight_majorant (fun t : I => c t) 0 (fun t => hbound t t.property)
  apply continuousOn_pi.mpr
  intro i
  refine continuousOn_scalarFourierSeries_family hg (fun k => (continuous_apply i).comp_continuousOn (hc k)) ?_
  intro t ht k
  have hk : ‖c t k‖ ≤ g k := by simpa only [waveWeight, pow_zero, one_mul] using h ⟨t, ht⟩ k
  exact (norm_le_pi_norm (c t k) i).trans hk

end NavierStokes
