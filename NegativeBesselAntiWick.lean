import WeightedAntiWick

/-!
# Anti-Wick exhaustion in negative Sobolev order

Opposite weights cancel in the phase-space pairing. Weighted analysis
on both factors gives a uniform bound on the negative-order
anti-Wick operator. Strong exhaustion follows on the dense image of
physical `L²` and extends to the whole negative Sobolev coordinate.
-/

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace NNReal SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Signal" => SignalL2 V
local notation "Phase" => PhaseL2 V
private noncomputable abbrev phaseVolume := (volume : Measure V).prod (volume : Measure V)

private noncomputable def asRealOperator {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [IsScalarTower ℝ ℂ F] (A : F →L[ℂ] F) : F →L[ℝ] F :=
  A.restrictScalars ℝ

private theorem signalScalarTower : IsScalarTower ℝ ℂ Signal :=
  IsScalarTower.restrictScalars ℝ ℂ Signal

private theorem complexScalarTower : IsScalarTower ℝ ℂ ℂ :=
  IsScalarTower.restrictScalars ℝ ℂ ℂ

private noncomputable def negativeSignalCoordinate (s : ℝ) (hs : 0 ≤ s) : Signal →L[ℝ] Signal :=
  (lowerFourierSobolev 0 s hs).comp
    (@asRealOperator Signal _ _ signalScalarTower
      (Lp.fourierTransformₗᵢ V ℂ).toContinuousLinearEquiv.toContinuousLinearMap)

private theorem represents_negativeSignalCoordinate (s : ℝ) (hs : 0 ≤ s) (u : Signal) :
    RepresentsFourierSobolev (-s) u (negativeSignalCoordinate s hs u) :=
  represents_negativeBesselSnapshot s hs u

private theorem denseRange_negativeSignalCoordinate (s : ℝ) (hs : 0 ≤ s) :
    DenseRange (negativeSignalCoordinate s hs) := by
  refine (dense_fourierSobolevCoordinates_schwartz (F := ℂ) (-s)).mono ?_
  rintro z ⟨f, hf⟩
  exact ⟨f.toLp 2 volume, (represents_negativeSignalCoordinate s hs _).unique hf⟩

private theorem inner_antiWick_opposite_weight_analysis (ψ : 𝓢(V, ℂ))
    (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1)
    {a : V × V → ℝ} (ha : Measurable a) (haB : ∀ p, |a p| ≤ 1)
    {s : ℝ} (hs : 0 ≤ s) (f φ : 𝓢(V, ℂ)) {z : Signal}
    (hz : RepresentsFourierSobolev s (φ.toLp 2 volume) z)
    {G H : Phase} (hG : (G : V × V → ℂ) =ᵐ[phaseVolume]
      (fun p => (annularSobolevWeight (-s) p.2 : ℂ) * shortTimeFourier ψ f p))
    (hH : (H : V × V → ℂ) =ᵐ[phaseVolume]
      (fun p => (annularSobolevWeight s p.2 : ℂ) * shortTimeFourier ψ φ p)) :
    ⟪negativeSignalCoordinate s hs (shortTimeAntiWick ψ hψ a ha haB (f.toLp 2 volume)), z⟫_ℂ =
      ⟪realL2Multiplier a ha haB G, H⟫_ℂ := by
  rw [@inner_eq_of_opposite_fourierSobolevCoordinates ℂ _ _ _ complexScalarTower _ _ _ _ _ hz
    (represents_negativeSignalCoordinate s hs _)]
  let A := shortTimeFourierIsometry ψ hψ
  let M := realL2Multiplier (μ := phaseVolume) a ha haB
  change ⟪A.toContinuousLinearMap.adjoint (M (A (f.toLp 2 volume))), φ.toLp 2 volume⟫_ℂ =
    ⟪M G, H⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_left, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_realL2Multiplier ha haB (A (f.toLp 2 volume)),
    coeFn_realL2Multiplier ha haB G, shortTimeFourierIsometry_toLp ψ hψ f,
    shortTimeFourierIsometry_toLp ψ hψ φ, hG, hH] with p hAf hAG hf hφ hpG hpH
  change ⟪M (A (f.toLp 2 volume)) p, A (φ.toLp 2 volume) p⟫_ℂ = ⟪M G p, H p⟫_ℂ
  rw [hAf, hAG, hf, hφ, hpG, hpH]
  have hw : (annularSobolevWeight (-s) p.2 : ℂ) * (annularSobolevWeight s p.2 : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← annularSobolevWeight_add, neg_add_cancel,
      annularSobolevWeight_zero, Complex.ofReal_one]
  symm
  calc
    _ = ((annularSobolevWeight (-s) p.2 : ℂ) * (annularSobolevWeight s p.2 : ℂ)) *
        ⟪(a p : ℂ) * shortTimeFourier ψ f p, shortTimeFourier ψ φ p⟫_ℂ := by
      simp only [RCLike.inner_apply', map_mul, Complex.conj_ofReal]
      ring
    _ = _ := by rw [hw, one_mul]

set_option maxHeartbeats 600000 in
/-- Anti-Wick localization is uniformly bounded in the negative
    Bessel norm over all measurable masks of absolute value at most one. -/
theorem exists_shortTimeAntiWick_negativeBessel_bound (ψ : 𝓢(V, ℂ))
    (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1) {s : ℝ} (hs : 0 ≤ s) :
    ∃ C ≥ (0 : ℝ), ∀ (a : V × V → ℝ) (ha : Measurable a) (haB : ∀ p, |a p| ≤ 1)
      (u : Signal), ‖negativeBesselSnapshot s hs (shortTimeAntiWick ψ hψ a ha haB u)‖ ≤
        C * ‖negativeBesselSnapshot s hs u‖ := by
  obtain ⟨Cneg, hCneg, hneg⟩ := exists_weighted_shortTimeFourier_bound ψ (-s)
  obtain ⟨Cpos, hCpos, hpos⟩ := exists_weighted_shortTimeFourier_bound ψ s
  let C := Cneg * Cpos
  refine ⟨C, mul_nonneg hCneg hCpos, fun a ha haB u => ?_⟩
  let J := negativeSignalCoordinate s hs
  let Q := shortTimeAntiWick ψ hψ a ha haB
  have hclosed : IsClosed {v : Signal | ‖J (Q v)‖ ≤ C * ‖J v‖} :=
    isClosed_le (J.continuous.comp Q.continuous).norm (continuous_const.mul J.continuous.norm)
  have hd : DenseRange (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure V)) :=
    SchwartzMap.denseRange_toLpCLM (by simp : (2 : ℝ≥0∞) ≠ ⊤)
  change ‖J (Q u)‖ ≤ C * ‖J u‖
  refine hd.induction_on u hclosed fun f => ?_
  let v := f.toLp 2 (volume : Measure V)
  change ‖J (Q v)‖ ≤ C * ‖J v‖
  obtain ⟨G, hG, hGn⟩ := hneg f (J v) (represents_negativeSignalCoordinate s hs v)
  have htest : {z : Signal | ∃ φ : 𝓢(V, ℂ), RepresentsFourierSobolev s (φ.toLp 2 volume) z} ⊆
      {z : Signal | ‖⟪J (Q v), z⟫_ℂ‖ ≤ C * ‖J v‖ * ‖z‖} := by
    rintro z ⟨φ, hz⟩
    obtain ⟨H, hH, hHn⟩ := hpos φ z hz
    have he := inner_antiWick_opposite_weight_analysis ψ hψ ha haB hs f φ hz hG hH
    change ‖⟪J (Q v), z⟫_ℂ‖ ≤ _
    rw [he]
    calc
      _ ≤ ‖realL2Multiplier a ha haB G‖ * ‖H‖ := norm_inner_le_norm _ _
      _ ≤ (Cneg * ‖J v‖) * (Cpos * ‖z‖) :=
        mul_le_mul ((norm_realL2Multiplier_apply_le ha haB G).trans hGn) hHn
          (norm_nonneg _) (mul_nonneg hCneg (norm_nonneg _))
      _ = _ := by dsimp only [C]; ring
  have hall : ∀ z : Signal, ‖⟪J (Q v), z⟫_ℂ‖ ≤ C * ‖J v‖ * ‖z‖ :=
    fun z => closure_minimal htest
      (isClosed_le ((innerSL ℂ (J (Q v))).continuous.norm) (continuous_const.mul continuous_norm))
      (dense_fourierSobolevCoordinates_schwartz s z)
  by_cases h : J (Q v) = 0
  · rw [h, norm_zero]
    exact mul_nonneg (mul_nonneg hCneg hCpos) (norm_nonneg _)
  have hself := hall (J (Q v))
  rw [inner_self_eq_norm_sq_to_K] at hself
  change ‖(↑‖J (Q v)‖ : ℂ) ^ 2‖ ≤ _ at hself
  rw [norm_pow, Complex.norm_of_nonneg (norm_nonneg _), pow_two] at hself
  exact le_of_mul_le_mul_right hself (norm_pos_iff.mpr h)

/-- Anti-Wick localization on the complete negative Bessel coordinate,
    defined by extension from square-integrable physical signals. -/
noncomputable def negativeBesselAntiWick (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1)
    (s : ℝ) (hs : 0 ≤ s) (a : V × V → ℝ) (ha : Measurable a) (haB : ∀ p, |a p| ≤ 1) :
    Signal →L[ℝ] Signal :=
  ((negativeSignalCoordinate s hs).comp
    (@asRealOperator Signal _ _ signalScalarTower (shortTimeAntiWick ψ hψ a ha haB))).toLinearMap.extendOfNorm
      (negativeSignalCoordinate s hs).toLinearMap

theorem negativeBesselAntiWick_apply_snapshot (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1)
    (s : ℝ) (hs : 0 ≤ s) (a : V × V → ℝ) (ha : Measurable a) (haB : ∀ p, |a p| ≤ 1) (u : Signal) :
    negativeBesselAntiWick ψ hψ s hs a ha haB (negativeBesselSnapshot s hs u) =
      negativeBesselSnapshot s hs (shortTimeAntiWick ψ hψ a ha haB u) := by
  obtain ⟨C, _, hC⟩ := exists_shortTimeAntiWick_negativeBessel_bound ψ hψ hs
  exact LinearMap.extendOfNorm_eq (denseRange_negativeSignalCoordinate s hs) ⟨C, hC a ha haB⟩ u

theorem exists_norm_negativeBesselAntiWick_le (ψ : 𝓢(V, ℂ))
    (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1) (s : ℝ) (hs : 0 ≤ s) :
    ∃ C ≥ (0 : ℝ), ∀ (a : V × V → ℝ) (ha : Measurable a) (haB : ∀ p, |a p| ≤ 1),
      ‖negativeBesselAntiWick ψ hψ s hs a ha haB‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_shortTimeAntiWick_negativeBessel_bound ψ hψ hs
  exact ⟨C, hC, fun a ha haB =>
    LinearMap.opNorm_extendOfNorm_le (denseRange_negativeSignalCoordinate s hs) hC (h a ha haB)⟩

/-- Exhaustion of phase space gives strong convergence in the negative
    order, with an operator bound independent of the mask radius. -/
theorem tendsto_negativeBesselAntiWick_of_mask_tendsto_one (ψ : 𝓢(V, ℂ))
    (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1) (s : ℝ) (hs : 0 ≤ s) (a : ℕ → V × V → ℝ)
    (ha : ∀ n, Measurable (a n)) (ha₀ : ∀ n p, 0 ≤ a n p) (ha₁ : ∀ n p, a n p ≤ 1)
    (hlim : ∀ᵐ p ∂phaseVolume, Tendsto (fun n => a n p) atTop (𝓝 1)) (z : Signal) :
    Tendsto (fun n => negativeBesselAntiWick ψ hψ s hs (a n) (ha n)
      (fun p => abs_le.mpr ⟨by linarith [ha₀ n p], ha₁ n p⟩) z) atTop (𝓝 z) := by
  let b (n : ℕ) (p : V × V) : |a n p| ≤ 1 := abs_le.mpr ⟨by linarith [ha₀ n p], ha₁ n p⟩
  let Q (n : ℕ) := negativeBesselAntiWick ψ hψ s hs (a n) (ha n) (b n)
  obtain ⟨C, hC, hnorm⟩ := exists_norm_negativeBesselAntiWick_le ψ hψ s hs
  let M : ℝ≥0 := ⟨C, hC⟩
  have hLip (n : ℕ) : LipschitzWith M (Q n) :=
    (Q n).lipschitz.weaken (show ‖Q n‖₊ ≤ M from hnorm (a n) (ha n) (b n))
  have hEq := (LipschitzWith.uniformEquicontinuous (fun n u => Q n u) M hLip).equicontinuous
  have hclosed : IsClosed {u : Signal | Tendsto (fun n => Q n u) atTop (𝓝 u)} :=
    hEq.isClosed_setOf_tendsto (f := id) continuous_id
  change Tendsto (fun n => Q n z) atTop (𝓝 z)
  refine (denseRange_negativeSignalCoordinate s hs).induction_on z hclosed fun u => ?_
  have h := tendsto_antiWick_apply_of_mask_tendsto_one (shortTimeFourierIsometry ψ hψ) a ha ha₀ ha₁ hlim u
  change Tendsto (fun n => Q n (negativeBesselSnapshot s hs u)) atTop (𝓝 (negativeBesselSnapshot s hs u))
  simp only [Q, negativeBesselAntiWick_apply_snapshot]
  exact ((continuous_negativeBesselSnapshot s hs).tendsto u).comp h

/-- The expanding position and frequency masks used for closure exhaust
    the whole negative Bessel coordinate. -/
theorem tendsto_negativeBesselAntiWick_expanding (ψ : 𝓢(V, ℂ))
    (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1) (s : ℝ) (hs : 0 ≤ s) (z : Signal) :
    Tendsto (fun n => negativeBesselAntiWick ψ hψ s hs (expandingAntiWickMask n)
      (measurable_expandingAntiWickMask n)
      (fun p => abs_le.mpr ⟨by linarith [(expandingAntiWickMask_mem_Icc n p).1],
        (expandingAntiWickMask_mem_Icc n p).2⟩) z) atTop (𝓝 z) := by
  refine tendsto_negativeBesselAntiWick_of_mask_tendsto_one ψ hψ s hs expandingAntiWickMask
    measurable_expandingAntiWickMask (fun n p => (expandingAntiWickMask_mem_Icc n p).1)
    (fun n p => (expandingAntiWickMask_mem_Icc n p).2) ?_ z
  have hzero : ∀ᵐ p : V × V ∂phaseVolume, p.2 ≠ 0 := by
    rw [ae_iff, show {p : V × V | ¬ p.2 ≠ 0} = Set.univ ×ˢ ({0} : Set V) by ext p; simp,
      Measure.prod_prod, measure_singleton, mul_zero]
  filter_upwards [hzero] with p hp
  exact tendsto_const_nhds.congr' ((eventually_expandingAntiWickMask_eq_one p hp).mono fun _ h => h.symm)

end NavierStokes
