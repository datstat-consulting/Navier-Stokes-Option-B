import AntiWick

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "phaseVol" => (Measure.prod (volume : Measure V) volume)
local notation "Signal" => SignalL2 V
local notation "Phase" => PhaseL2 V

/-- Translation uses the convention (f(x+c)). -/
noncomputable def rootSchwartzTranslation {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (c : V) : 𝓢(V, F) →L[ℂ] 𝓢(V, F) :=
  SchwartzMap.compSubConstCLM ℂ (-c)

theorem rootSchwartzTranslation_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (c : V) (f : 𝓢(V, F)) (x : V) :
    rootSchwartzTranslation c f x = f (x + c) := by
  simp only [rootSchwartzTranslation, SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add]

noncomputable def rootSignalTranslation (c : V) : Signal →ₗᵢ[ℂ] Signal :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x : V => x + c) (measurePreserving_add_right vol c)

theorem coeFn_rootSignalTranslation (c : V) (f : Signal) :
    (rootSignalTranslation c f : V → ℂ) =ᵐ[vol] fun x => f (x + c) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right vol c)

theorem rootSignalTranslation_toLp (c : V) (f : 𝓢(V, ℂ)) :
    rootSignalTranslation c (f.toLp 2 vol) = (rootSchwartzTranslation c f).toLp 2 vol := by
  apply Lp.ext
  have h := (f.coeFn_toLp 2 vol).comp_tendsto
    (measurePreserving_add_right vol c).quasiMeasurePreserving.tendsto_ae
  filter_upwards [coeFn_rootSignalTranslation c (f.toLp 2 vol),
    (rootSchwartzTranslation c f).coeFn_toLp 2 vol, h] with x h₁ h₂ h₃
  change (f.toLp 2 vol) (x + c) = f (x + c) at h₃
  rw [h₁, h₂, h₃, rootSchwartzTranslation_apply]

theorem rootSignalTranslation_neg_right (c : V) (f : Signal) :
    rootSignalTranslation c (rootSignalTranslation (-c) f) = f := by
  apply Lp.ext
  have h := (coeFn_rootSignalTranslation (-c) f).comp_tendsto
    (measurePreserving_add_right vol c).quasiMeasurePreserving.tendsto_ae
  filter_upwards [coeFn_rootSignalTranslation c (rootSignalTranslation (-c) f), h] with x h₁ h₂
  change rootSignalTranslation (-c) f (x + c) = f ((x + c) + -c) at h₂
  rw [h₁, h₂, add_assoc, add_neg_cancel, add_zero]

noncomputable def rootPhaseTranslation (c : V) (z : V × V) : V × V := (z.1 + c, z.2)

theorem measurePreserving_rootPhaseTranslation (c : V) :
    MeasurePreserving (rootPhaseTranslation c) phaseVol phaseVol :=
  (measurePreserving_add_right vol c).prod (MeasurePreserving.id vol)

noncomputable def rootTranslationFourierPhase (c : V) (z : V × V) : ℂ := (𝐞 ⟪c, z.2⟫_ℝ : Circle)

theorem norm_rootTranslationFourierPhase (c : V) (z : V × V) :
    ‖rootTranslationFourierPhase c z‖ = 1 := Circle.norm_coe _

theorem rootTranslationFourierPhase_mul_shift (c x : V) (z : V × V) :
    rootTranslationFourierPhase c z * (𝐞 (-⟪x + c, z.2⟫_ℝ) : ℂ) = (𝐞 (-⟪x, z.2⟫_ℝ) : ℂ) := by
  rw [rootTranslationFourierPhase, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, inner_add_left,
    show ⟪c, z.2⟫_ℝ + -(⟪x, z.2⟫_ℝ + ⟪c, z.2⟫_ℝ) = -⟪x, z.2⟫_ℝ by ring]

private theorem continuous_rootTranslationFourierPhase (c : V) :
    Continuous (rootTranslationFourierPhase c) :=
  continuous_subtype_val.comp (Real.continuous_fourierChar.comp (continuous_const.inner continuous_snd))

private theorem abs_re_rootTranslationFourierPhase (c : V) (z : V × V) :
    |(rootTranslationFourierPhase c z).re| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans_eq (norm_rootTranslationFourierPhase c z)

private theorem abs_im_rootTranslationFourierPhase (c : V) (z : V × V) :
    |(rootTranslationFourierPhase c z).im| ≤ 1 :=
  (Complex.abs_im_le_norm _).trans_eq (norm_rootTranslationFourierPhase c z)

private noncomputable def rootTranslationPhaseCLM (c : V) : Phase →L[ℂ] Phase :=
  realL2Multiplier (fun z => (rootTranslationFourierPhase c z).re)
      (Complex.continuous_re.comp (continuous_rootTranslationFourierPhase c)).measurable
      (abs_re_rootTranslationFourierPhase c) +
    Complex.I • realL2Multiplier (fun z => (rootTranslationFourierPhase c z).im)
      (Complex.continuous_im.comp (continuous_rootTranslationFourierPhase c)).measurable
      (abs_im_rootTranslationFourierPhase c)

private theorem coeFn_rootTranslationPhaseCLM (c : V) (w : Phase) :
    (rootTranslationPhaseCLM c w : V × V → ℂ) =ᵐ[phaseVol]
      fun z => rootTranslationFourierPhase c z * w z := by
  let R : Phase →L[ℂ] Phase := realL2Multiplier (fun z => (rootTranslationFourierPhase c z).re)
    (Complex.continuous_re.comp (continuous_rootTranslationFourierPhase c)).measurable
    (abs_re_rootTranslationFourierPhase c)
  let I : Phase →L[ℂ] Phase := realL2Multiplier (fun z => (rootTranslationFourierPhase c z).im)
    (Complex.continuous_im.comp (continuous_rootTranslationFourierPhase c)).measurable
    (abs_im_rootTranslationFourierPhase c)
  have hR := coeFn_realL2Multiplier
    (Complex.continuous_re.comp (continuous_rootTranslationFourierPhase c)).measurable
    (abs_re_rootTranslationFourierPhase c) w
  have hI := coeFn_realL2Multiplier
    (Complex.continuous_im.comp (continuous_rootTranslationFourierPhase c)).measurable
    (abs_im_rootTranslationFourierPhase c) w
  change ((R w + Complex.I • I w : Phase) : V × V → ℂ) =ᵐ[phaseVol] _
  filter_upwards [Lp.coeFn_add (R w) (Complex.I • I w), Lp.coeFn_smul Complex.I (I w),
    hR, hI] with z hsum hsmul hre him
  change R w z = _ at hre
  change I w z = _ at him
  simp only [hsum, Pi.add_apply, hsmul, Pi.smul_apply, hre, him, smul_eq_mul, Function.comp_apply]
  calc
    _ = (((rootTranslationFourierPhase c z).re : ℂ) +
        ((rootTranslationFourierPhase c z).im : ℂ) * Complex.I) * w z := by ring
    _ = _ := by rw [Complex.re_add_im]

/-- Multiplication by the translation character preserves the phase
    Hilbert-space norm. -/
noncomputable def rootTranslationPhaseL2 (c : V) : Phase →ₗᵢ[ℂ] Phase where
  toLinearMap := (rootTranslationPhaseCLM c).toLinearMap
  norm_map' w := by
    have heq : ∀ᵐ z ∂phaseVol, ‖rootTranslationPhaseCLM c w z‖ = ‖w z‖ := by
      filter_upwards [coeFn_rootTranslationPhaseCLM c w] with z hz
      rw [hz, norm_mul, norm_rootTranslationFourierPhase, one_mul]
    exact le_antisymm (Lp.norm_le_norm_of_ae_le (heq.mono fun _ h => h.le))
      (Lp.norm_le_norm_of_ae_le (heq.mono fun _ h => h.ge))

theorem coeFn_rootTranslationPhaseL2 (c : V) (w : Phase) :
    (rootTranslationPhaseL2 c w : V × V → ℂ) =ᵐ[phaseVol]
      fun z => rootTranslationFourierPhase c z * w z :=
  coeFn_rootTranslationPhaseCLM c w

/-- Translating the signal shifts the window center and multiplies the
    short-time Fourier transform by the translation character. -/
theorem shortTimeFourier_rootSchwartzTranslation (c : V) (ψ f : 𝓢(V, ℂ)) (z : V × V) :
    shortTimeFourier ψ (rootSchwartzTranslation c f) z =
      rootTranslationFourierPhase c z * shortTimeFourier ψ f (rootPhaseTranslation c z) := by
  let J (x : V) := (𝐞 (-⟪x, z.2⟫_ℝ) : ℂ) *
    ((starRingEnd ℂ) (ψ (x - (z.1 + c))) * f x)
  rw [shortTimeFourier_char_integral, shortTimeFourier_char_integral]
  change _ = rootTranslationFourierPhase c z * ∫ x : V, J x
  calc
    _ = ∫ x : V, rootTranslationFourierPhase c z * J (x + c) := by
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      simp only [J, rootSchwartzTranslation_apply, add_sub_add_right_eq_sub]
      rw [← rootTranslationFourierPhase_mul_shift c x z, mul_assoc]
    _ = rootTranslationFourierPhase c z * (∫ x : V, J (x + c)) := integral_const_mul (μ := vol) _ _
    _ = _ := congrArg (rootTranslationFourierPhase c z * ·) (integral_add_right_eq_self J c)

/-- The same translation formula holds on the complete signal Hilbert space. -/
theorem shortTimeFourierIsometry_rootSignalTranslation
    (c : V) (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ x : V, ‖ψ x‖ₑ ^ (2 : ℕ)) = 1) (f : Signal) :
    shortTimeFourierIsometry ψ hψ (rootSignalTranslation c f) =
      rootTranslationPhaseL2 c (Lp.compMeasurePreserving (rootPhaseTranslation c)
        (measurePreserving_rootPhaseTranslation c) (shortTimeFourierIsometry ψ hψ f)) := by
  let U := rootSignalTranslation c
  let M := rootTranslationPhaseL2 c
  let hκ := measurePreserving_rootPhaseTranslation c
  let P : Phase →ₗᵢ[ℂ] Phase := Lp.compMeasurePreservingₗᵢ ℂ (rootPhaseTranslation c) hκ
  let Vψ := shortTimeFourierIsometry ψ hψ
  change Vψ (U f) = M (P (Vψ f))
  have hd : DenseRange (SchwartzMap.toLpCLM ℂ ℂ 2 vol) := SchwartzMap.denseRange_toLpCLM (by simp)
  refine hd.induction_on f (isClosed_eq (Vψ.continuous.comp U.continuous)
    (M.continuous.comp (P.continuous.comp Vψ.continuous))) ?_
  intro g
  change Vψ (U (g.toLp 2 vol)) = M (P (Vψ (g.toLp 2 vol)))
  rw [show U (g.toLp 2 vol) = (rootSchwartzTranslation c g).toLp 2 vol from rootSignalTranslation_toLp c g]
  apply Lp.ext
  have h1 := shortTimeFourierIsometry_toLp ψ hψ (rootSchwartzTranslation c g)
  have h2 := coeFn_rootTranslationPhaseL2 c (P (Vψ (g.toLp 2 vol)))
  have h3 := Lp.coeFn_compMeasurePreserving (Vψ (g.toLp 2 vol)) hκ
  have h4 := (shortTimeFourierIsometry_toLp ψ hψ g).comp_tendsto hκ.quasiMeasurePreserving.tendsto_ae
  filter_upwards [h1, h2, h3, h4] with z hz hm hp hf
  change Vψ ((rootSchwartzTranslation c g).toLp 2 vol) z = _ at hz
  change M (P (Vψ (g.toLp 2 vol))) z = _ at hm
  change P (Vψ (g.toLp 2 vol)) z = _ at hp
  change Vψ (g.toLp 2 vol) (rootPhaseTranslation c z) = shortTimeFourier ψ g (rootPhaseTranslation c z) at hf
  rw [hz, hm, hp, Function.comp_apply, hf]
  exact shortTimeFourier_rootSchwartzTranslation c ψ g z

set_option maxHeartbeats 2100000 in
/-- The unit translation character cancels in the anti-Wick pairing,
    leaving the mask transported by the spatial phase shift. -/
theorem shortTimeAntiWick_rootSignalTranslation_inner
    (c : V) (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ x : V, ‖ψ x‖ₑ ^ (2 : ℕ)) = 1)
    {a : V × V → ℝ} (ha : Measurable a) (hb : ∀ z, |a z| ≤ 1) (f g : Signal) :
    let hκ := measurePreserving_rootPhaseTranslation c
    ⟪shortTimeAntiWick ψ hψ (a ∘ rootPhaseTranslation c) (ha.comp hκ.measurable)
      (fun z => hb (rootPhaseTranslation c z)) (rootSignalTranslation c f), rootSignalTranslation c g⟫_ℂ =
      ⟪shortTimeAntiWick ψ hψ a ha hb f, g⟫_ℂ := by
  intro hκ
  let U := rootSignalTranslation c
  let M := rootTranslationPhaseL2 c
  let P : Phase →ₗᵢ[ℂ] Phase := Lp.compMeasurePreservingₗᵢ ℂ (rootPhaseTranslation c) hκ
  let Vψ := shortTimeFourierIsometry ψ hψ
  let T : Phase →L[ℂ] Phase := realL2Multiplier a ha hb
  let T' : Phase →L[ℂ] Phase := realL2Multiplier (a ∘ rootPhaseTranslation c)
    (ha.comp hκ.measurable) (fun z => hb (rootPhaseTranslation c z))
  have hcov (w : Signal) : Vψ (U w) = M (P (Vψ w)) :=
    shortTimeFourierIsometry_rootSignalTranslation c ψ hψ w
  have hmul (w : Phase) : T' (M (P w)) = M (P (T w)) := by
    apply Lp.ext
    have h1 := coeFn_realL2Multiplier (ha.comp hκ.measurable)
      (fun z => hb (rootPhaseTranslation c z)) (M (P w))
    have h2 := coeFn_rootTranslationPhaseL2 c (P w)
    have h3 := Lp.coeFn_compMeasurePreserving w hκ
    have h4 := coeFn_rootTranslationPhaseL2 c (P (T w))
    have h5 := Lp.coeFn_compMeasurePreserving (T w) hκ
    have h6 := (coeFn_realL2Multiplier ha hb w).comp_tendsto hκ.quasiMeasurePreserving.tendsto_ae
    filter_upwards [h1, h2, h3, h4, h5, h6] with z hT' hM hP hMT hPT hT
    change T' (M (P w)) z = _ at hT'
    change M (P w) z = _ at hM
    change P w z = _ at hP
    change M (P (T w)) z = _ at hMT
    change P (T w) z = _ at hPT
    change T w (rootPhaseTranslation c z) = _ at hT
    rw [hT', hM, hP, hMT, hPT]
    simp only [Function.comp_apply, hT]
    ring
  simp only [shortTimeAntiWick, antiWick, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
  change ⟪T' (Vψ (U f)), Vψ (U g)⟫_ℂ = ⟪T (Vψ f), Vψ g⟫_ℂ
  rw [hcov f, hcov g, hmul, M.inner_map_map, P.inner_map_map]

/-- Operator covariance of the anti-Wick localization under translation. -/
theorem shortTimeAntiWick_rootSignalTranslation_apply
    (c : V) (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ x : V, ‖ψ x‖ₑ ^ (2 : ℕ)) = 1)
    {a : V × V → ℝ} (ha : Measurable a) (hb : ∀ z, |a z| ≤ 1) (f : Signal) :
    let hκ := measurePreserving_rootPhaseTranslation c
    shortTimeAntiWick ψ hψ (a ∘ rootPhaseTranslation c) (ha.comp hκ.measurable)
      (fun z => hb (rootPhaseTranslation c z)) (rootSignalTranslation c f) =
      rootSignalTranslation c (shortTimeAntiWick ψ hψ a ha hb f) := by
  intro hκ
  let A := shortTimeAntiWick ψ hψ (a ∘ rootPhaseTranslation c) (ha.comp hκ.measurable)
    (fun z => hb (rootPhaseTranslation c z)) (rootSignalTranslation c f)
  let B := rootSignalTranslation c (shortTimeAntiWick ψ hψ a ha hb f)
  have hp (g : Signal) : ⟪A, g⟫_ℂ = ⟪B, g⟫_ℂ := by
    rw [← rootSignalTranslation_neg_right c g]
    exact (shortTimeAntiWick_rootSignalTranslation_inner c ψ hψ ha hb f (rootSignalTranslation (-c) g)).trans
      ((rootSignalTranslation c).inner_map_map _ _).symm
  have hz : ⟪A - B, A - B⟫_ℂ = 0 := by rw [inner_sub_left, hp, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

end NavierStokes
