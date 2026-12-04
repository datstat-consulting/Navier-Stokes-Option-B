import InitialFourierData
import DissipationScaling
import SourceTensor

/-!
# Plancherel for the weighted periodic velocity amplitudes

The physical period-cell gradient energy equals the square sum of the
Fourier velocity amplitudes weighted by the physical frequency magnitude.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace NavierStokes

theorem periodicFourierCoeff_hasSum_sq {f : Space → ℂ} (hf : Continuous f)
    (hper : ∀ x j, f (x + basis j) = f x) (a : Space) :
    HasSum (fun k => ‖periodicFourierCoeff f k‖ ^ 2) (cellIntegral a (fun x => ‖f x‖ ^ 2)) := by
  letI : MeasureSpace (UnitAddTorus (Fin 3)) :=
    @MeasureSpace.pi (Fin 3) (Fin.fintype 3) (fun _ => UnitAddCircle) (fun _ => instMeasureSpaceUnitAddCircle)
  letI : IsFiniteMeasure (volume : Measure (UnitAddTorus (Fin 3))) := ⟨by
    let cell : Set Space := {x | ∀ i, x i ∈ Ioc ((0 : Space) i) ((0 : Space) i + 1)}
    have hmeas : MeasurableSet cell := MeasurableSet.univ_pi' fun _ => measurableSet_Ioc
    have hm := (UnitAddTorus.measurePreserving_equivPiIoc (0 : Space)).symm
      (UnitAddTorus.measurableEquivPiIoc (0 : Space))
    rw [← hm.map_eq, Measure.map_apply hm.measurable MeasurableSet.univ, preimage_univ]
    change (Measure.comap (Subtype.val : cell → Space) volume) univ < ⊤
    rw [(MeasurableEmbedding.subtype_coe hmeas).comap_apply, image_univ, Subtype.range_coe]
    exact (measure_mono (show cell ⊆ periodicCell 0 from
      fun _ hx => ⟨fun i => (hx i).1.le, fun i => (hx i).2⟩)).trans_lt isCompact_Icc.measure_lt_top⟩
  let g : C(UnitAddTorus (Fin 3), ℂ) := ⟨periodicTorusLift f, continuous_periodicTorusLift hper hf⟩
  let F := (ContinuousMap.toLp 2 volume ℂ) g
  have h := UnitAddTorus.hasSum_sq_mFourierCoeff (d := Fin 3) F
  have hc (k : WaveVector) : UnitAddTorus.mFourierCoeff F k = periodicFourierCoeff f k :=
    UnitAddTorus.mFourierCoeff_toLp g k
  have hnorm : (∫ z : UnitAddTorus (Fin 3), ‖F z‖ ^ 2) = ∫ z, ‖g z‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (𝕜 := ℂ) volume g] with z hz
    rw [hz]
  have hpre : (∫ z : UnitAddTorus (Fin 3), ‖g z‖ ^ 2) =
      ∫ x in {x : Space | ∀ i, x i ∈ Ioc (a i) (a i + 1)}, ‖f x‖ ^ 2 := by
    rw [UnitAddTorus.integral_preimage (fun z => ‖g z‖ ^ 2) a]
    congr 1
    funext x
    change ‖periodicTorusLift f (torusPoint x)‖ ^ 2 = _
    rw [periodicTorusLift_torusPoint hper]
  have hae : {x : Space | ∀ i, x i ∈ Ioc (a i) (a i + 1)} =ᵐ[(volume : Measure Space)] periodicCell a := by
    have hne : ∀ᵐ x : Space ∂volume, ∀ i : Fin 3, x i ≠ a i := by
      rw [volume_pi, ae_all_iff]
      intro i
      exact Measure.ae_eval_ne (fun _ : Fin 3 => (volume : Measure ℝ)) i (a i)
    filter_upwards [hne] with x hx
    change (∀ i : Fin 3, x i ∈ Ioc (a i) (a i + 1)) = (x ∈ periodicCell a)
    apply propext
    simp only [periodicCell, mem_Ioc, mem_Icc, Pi.le_def, Pi.add_apply, Pi.one_apply]
    exact ⟨fun h' => ⟨fun i => (h' i).1.le, fun i => (h' i).2⟩,
      fun h' i => ⟨lt_of_le_of_ne (h'.1 i) (Ne.symm (hx i)), h'.2 i⟩⟩
  rw [hnorm, hpre, setIntegral_congr_set hae] at h
  simpa only [hc, cellIntegral] using h

private theorem hasSum_gradient_component_fourier {w : Space → Space}
    (hw : ContDiff ℝ ∞ w) (hp : PeriodicField w) (a : Space) (i j : Fin 3) :
    HasSum (fun k => ‖(frequencyUnit * (k j : ℂ)) * velocityFourierCoeff w k i‖ ^ 2)
      (cellIntegral a (fun x => (coordinateDerivative j (fun y => w y i) x) ^ 2)) := by
  let f (x : Space) := complexifyVelocity (w x) i
  have hf : ContDiff ℝ ∞ f := (contDiff_apply ℝ ℂ i).comp (complexifyVelocity.contDiff.comp hw)
  have hfp (x : Space) (k : Fin 3) : f (x + basis k) = f x := by
    change complexifyVelocity (w (x + basis k)) i = complexifyVelocity (w x) i
    rw [hp x k]
  let g := complexSpatialDerivative j f
  have hg : ContDiff ℝ ∞ g := (hf.fderiv_right (by simp)).clm_apply contDiff_const
  have hgp : ∀ x k, g (x + basis k) = g x := periodic_fderiv_basis (hf.differentiable (by simp)) hfp j
  have hc (k : WaveVector) : periodicFourierCoeff g k =
      (frequencyUnit * (k j : ℂ)) * velocityFourierCoeff w k i := by
    rw [show periodicFourierCoeff g k = _ from periodicFourierCoeff_fderiv_basis (hf.of_le (by simp)) hfp j k,
      show periodicFourierCoeff f k = velocityFourierCoeff w k i from periodicFourierCoeff_component
        (complexifyVelocity.continuous.comp hw.continuous) (fun x l => congrArg complexifyVelocity (hp x l)) k i]
  have hreal (x : Space) : g x = (coordinateDerivative j (fun y => w y i) x : ℂ) := by
    have hd := Complex.ofRealCLM.hasFDerivAt.comp x
      (((smooth_velocity_component hw i).differentiable (by simp) x).hasFDerivAt)
    exact congrArg (fun L : Space →L[ℝ] ℂ => L (basis j)) hd.fderiv
  have hsq (x : Space) : ‖g x‖ ^ 2 = (coordinateDerivative j (fun y => w y i) x) ^ 2 := by
    rw [hreal, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simpa only [hc, hsq] using periodicFourierCoeff_hasSum_sq hg.continuous hgp a

noncomputable def frequencyMagnitude (k : WaveVector) : ℝ := 2 * Real.pi * Real.sqrt (waveLengthSq k)

noncomputable def gradientAmplitude (w : Space → Space) (z : WaveVector × Fin 3) : ℂ :=
  (frequencyMagnitude z.1 : ℂ) * velocityFourierCoeff w z.1 z.2

theorem gradientAmplitude_sq_eq_sum (w : Space → Space) (k : WaveVector) (i : Fin 3) :
    ‖gradientAmplitude w (k, i)‖ ^ 2 =
      ∑ j : Fin 3, ‖(frequencyUnit * (k j : ℂ)) * velocityFourierCoeff w k i‖ ^ 2 := by
  have hmag : 0 ≤ frequencyMagnitude k := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  calc
    _ = (2 * Real.pi) ^ 2 * waveLengthSq k * ‖velocityFourierCoeff w k i‖ ^ 2 := by
      rw [gradientAmplitude, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hmag,
        frequencyMagnitude, mul_pow, mul_pow, Real.sq_sqrt (waveLengthSq_nonneg k)]
    _ = _ := by
      simp only [waveLengthSq, norm_mul, norm_frequencyUnit, Complex.norm_intCast, mul_pow, sq_abs,
        Finset.mul_sum, Finset.sum_mul]

theorem gradientAmplitude_hasSum_sq {w : Space → Space} (hw : ContDiff ℝ ∞ w)
    (hp : PeriodicField w) (a : Space) :
    HasSum (fun z : WaveVector × Fin 3 => ‖gradientAmplitude w z‖ ^ 2)
      (cellIntegral a (gradientSquared w)) := by
  let E (i j : Fin 3) := cellIntegral a (fun x => (coordinateDerivative j (fun y => w y i) x) ^ 2)
  have hsum (i : Fin 3) : HasSum (fun k => ‖gradientAmplitude w (k, i)‖ ^ 2) (∑ j, E i j) := by
    simp_rw [gradientAmplitude_sq_eq_sum]
    exact hasSum_sum fun j _ => hasSum_gradient_component_fourier hw hp a i j
  let f (z : Fin 3 × WaveVector) := ‖gradientAmplitude w (z.2, z.1)‖ ^ 2
  have hf : Summable f := (summable_prod_of_nonneg (fun z => sq_nonneg _)).mpr
    ⟨fun i => (hsum i).summable, (hasSum_fintype _).summable⟩
  have hE : (∑ i : Fin 3, ∑ j, E i j) = cellIntegral a (gradientSquared w) := by
    have hc (i j : Fin 3) : Continuous (fun x => (coordinateDerivative j (fun y => w y i) x) ^ 2) :=
      (smooth_coordinateDerivative (smooth_velocity_component hw i) j).continuous.pow 2
    change (∑ i : Fin 3, ∑ j, E i j) =
      cellIntegral a (fun x => ∑ i : Fin 3, ∑ j : Fin 3, (coordinateDerivative j (fun y => w y i) x) ^ 2)
    rw [cellIntegral_sum a _ (fun i => continuous_finset_sum _ fun j _ => hc i j)]
    exact Finset.sum_congr rfl fun i _ => (cellIntegral_sum a _ (hc i)).symm
  let e := Equiv.prodComm WaveVector (Fin 3)
  have hfe : Summable (f ∘ e) := e.summable_iff.mpr hf
  convert hfe.hasSum using 1
  calc
    _ = ∑ i : Fin 3, ∑ j, E i j := hE.symm
    _ = ∑' i : Fin 3, ∑' k : WaveVector, f (i, k) := by
      rw [tsum_fintype]
      exact Finset.sum_congr rfl fun i _ => (hsum i).tsum_eq.symm
    _ = ∑' z : Fin 3 × WaveVector, f z := hf.tsum_prod.symm
    _ = _ := (e.tsum_eq f).symm

theorem lintegral_gradientAmplitude_sq {w : Space → Space} (hw : ContDiff ℝ ∞ w)
    (hp : PeriodicField w) (a : Space) :
    (∫⁻ z : WaveVector × Fin 3, ‖gradientAmplitude w z‖ₑ ^ (2 : ℕ) ∂Measure.count) =
      ENNReal.ofReal (cellIntegral a (gradientSquared w)) := by
  have h := gradientAmplitude_hasSum_sq hw hp a
  rw [lintegral_count, ← h.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) h.summable]
  apply tsum_congr
  intro z
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]

/-- Counting measure with the Plancherel normalization for a period of length `scale`. -/
noncomputable def normalizedFrequencyMeasure (scale : ℝ) : Measure (WaveVector × Fin 3) :=
  ENNReal.ofReal (scale⁻¹ ^ 3) • Measure.count

noncomputable def normalizedGradientAmplitude (scale : ℝ) (w : Space → Space)
    (z : WaveVector × Fin 3) : ℂ := (scale : ℂ) * gradientAmplitude w z

theorem lintegral_normalizedGradientAmplitude_sq {w : Space → Space} (hw : ContDiff ℝ ∞ w)
    (hp : PeriodicField w) {scale : ℝ} (hscale : 0 < scale) (a : Space) :
    (∫⁻ z, ‖normalizedGradientAmplitude scale w z‖ₑ ^ (2 : ℕ) ∂normalizedFrequencyMeasure scale) =
      ENNReal.ofReal (scale⁻¹ * cellIntegral a (gradientSquared w)) := by
  have hc : ‖(scale : ℂ)‖ₑ ^ (2 : ℕ) = ENNReal.ofReal (scale ^ 2) := by
    rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _), Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hscale]
  unfold normalizedFrequencyMeasure normalizedGradientAmplitude
  rw [lintegral_smul_measure, smul_eq_mul]
  simp_rw [enorm_mul, mul_pow, hc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_gradientAmplitude_sq hw hp a,
    ← ENNReal.ofReal_mul (sq_nonneg scale), ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hscale.le) _)]
  congr 1
  field_simp [hscale.ne']

theorem normalizedGradientAmplitude_memLp {w : Space → Space} (hw : ContDiff ℝ ∞ w)
    (hp : PeriodicField w) {scale : ℝ} (hscale : 0 < scale) :
    MemLp (normalizedGradientAmplitude scale w) 2 (normalizedFrequencyMeasure scale) := by
  refine ⟨(measurable_of_countable _).aestronglyMeasurable,
    (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)).mpr ?_⟩
  rw [ENNReal.toReal_ofNat]
  simp_rw [ENNReal.rpow_two]
  rw [lintegral_normalizedGradientAmplitude_sq hw hp hscale 0]
  exact ENNReal.ofReal_lt_top

/-- The L² norm of the normalized weighted velocity amplitude represents the spatial
    gradient energy in the isotropic chart. -/
theorem norm_normalizedGradientAmplitude_sq {w : Space → Space} (hw : ContDiff ℝ ∞ w)
    (hp : PeriodicField w) {scale : ℝ} (hscale : 0 < scale) (a : Space) :
    ‖(normalizedGradientAmplitude_memLp hw hp hscale).toLp (normalizedGradientAmplitude scale w)‖ ^ 2 =
      scale⁻¹ * cellIntegral a (gradientSquared w) := by
  have hE : 0 ≤ scale⁻¹ * cellIntegral a (gradientSquared w) :=
    mul_nonneg (inv_nonneg.mpr hscale.le) (integral_nonneg (gradientSquared_nonneg w))
  rw [Lp.norm_toLp, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), ENNReal.toReal_ofNat]
  simp_rw [ENNReal.rpow_two]
  rw [lintegral_normalizedGradientAmplitude_sq hw hp hscale a, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hE,
    ← Real.sqrt_eq_rpow, Real.sq_sqrt hE]

noncomputable def normalizedFourierSource {w : Space → Space} (hw : ContDiff ℝ ∞ w)
    (hp : PeriodicField w) {scale : ℝ} (hscale : 0 < scale) :
    Lp ℂ 2 ((normalizedFrequencyMeasure scale).prod (normalizedFrequencyMeasure scale)) :=
  sourceTensorL2 (measurable_of_countable (normalizedGradientAmplitude scale w))
    (normalizedGradientAmplitude_memLp hw hp hscale)

theorem norm_normalizedFourierSource {w : Space → Space} (hw : ContDiff ℝ ∞ w)
    (hp : PeriodicField w) {scale : ℝ} (hscale : 0 < scale) (a : Space) :
    ‖normalizedFourierSource hw hp hscale‖ = scale⁻¹ * cellIntegral a (gradientSquared w) := by
  rw [normalizedFourierSource, norm_sourceTensorL2, norm_normalizedGradientAmplitude_sq hw hp hscale a]

/-- The normalized periodic source at a time whose physical slice is regular. -/
noncomputable def normalizedFourierSourceAt {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) {scale : ℝ} (hscale : 0 < scale) (origin τ : ℝ) :
    Lp ℂ 2 ((normalizedFrequencyMeasure scale).prod (normalizedFrequencyMeasure scale)) := by
  classical
  exact if ht : physicalTime scale origin τ ∈ Ico 0 T then
    normalizedFourierSource (smooth_space_slice hu.velocitySmooth ht)
      (fun x j => hu.velocityPeriodic (x, physicalTime scale origin τ)
        ((mem_before (x, physicalTime scale origin τ) T).mpr ht) j) hscale
  else 0

theorem norm_normalizedFourierSourceAt {T ν scale origin τ : ℝ} {u₀ : Space → Space}
    {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p) (hscale : 0 < scale)
    (ht : physicalTime scale origin τ ∈ Ico 0 T) (a : Space) (center : ℝ → Space) :
    ‖normalizedFourierSourceAt hu hscale origin τ‖ =
      normalizedGradientIntegral scale origin a center (fun _ => ContinuousLinearEquiv.refl ℝ Space) u τ := by
  simp only [normalizedFourierSourceAt, dif_pos ht]
  rw [norm_normalizedFourierSource _ _ hscale a]
  exact (affineGradientIntegral_refl (smooth_space_slice hu.velocitySmooth ht) hscale (center τ) a).symm

end NavierStokes
