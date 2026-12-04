import RootScalarDilationFourier
import RootBesselTranslation
import RootChannelEnergy

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Signal" => SignalL2 V

/-- The Fourier symbol transported by spatial dilation. -/
noncomputable def rootDilationFrequencySymbol (q : ℝ) (p : V → ℝ) : V → ℝ :=
  fun ξ => p (q⁻¹ • ξ)

private theorem measurable_rootDilationFrequencySymbol (q : ℝ) {p : V → ℝ} (hp : Measurable p) :
    Measurable (rootDilationFrequencySymbol q p) :=
  hp.comp (continuous_const.smul continuous_id).measurable

theorem rootFourierBand_rootScalarDilation (q : ℝ) (hq : 0 < q)
    (p : V → ℝ) (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1) (u : Signal) :
    rootFourierBand (rootDilationFrequencySymbol q p) (measurable_rootDilationFrequencySymbol q hp)
        (fun ξ => hb (q⁻¹ • ξ)) (rootScalarDilationL2 q hq u) =
      rootScalarDilationL2 q hq (rootFourierBand p hp hb u) := by
  let D := rootScalarDilationL2 q hq
  let P := rootFourierBand p hp hb
  let p' := rootDilationFrequencySymbol q p
  let P' := rootFourierBand p' (measurable_rootDilationFrequencySymbol q hp) (fun ξ => hb (q⁻¹ • ξ))
  have hD (w : Signal) : ((𝓕 (D w) : Signal) : V → ℂ) =ᵐ[vol]
      fun ξ => (Real.sqrt ((q⁻¹) ^ 3) : ℂ) • (𝓕 w : Signal) (q⁻¹ • ξ) := by
    rw [show (𝓕 (D w) : Signal) = rootScalarDilationL2 q⁻¹ (inv_pos.mpr hq) (𝓕 w) from
      fourier_rootScalarDilationL2 q hq w]
    exact coeFn_rootScalarDilationL2 q⁻¹ (inv_pos.mpr hq) (𝓕 w)
  have hpAE := (ae_fourier_rootFourierBand hp hb u).comp_tendsto
    (quasiMeasurePreserving_rootScalarDilation q⁻¹ (inv_pos.mpr hq)).tendsto_ae
  apply (Lp.fourierTransformₗᵢ V ℂ).injective
  apply Lp.ext
  filter_upwards [ae_fourier_rootFourierBand (measurable_rootDilationFrequencySymbol q hp)
    (fun ξ => hb (q⁻¹ • ξ)) (D u), hD u, hD (P u), hpAE] with ξ hP hU hDP hpu
  change (𝓕 (P' (D u)) : Signal) ξ = (𝓕 (D (P u)) : Signal) ξ
  change (𝓕 (P' (D u)) : Signal) ξ = _ at hP
  change (𝓕 (P u) : Signal) (q⁻¹ • ξ) = _ at hpu
  rw [hP, hU, hDP, hpu]
  simp only [rootDilationFrequencySymbol, Function.comp_apply, smul_eq_mul]
  ring

private noncomputable def translationFrequencyMultiplier (c : V) : Signal →L[ℂ] Signal :=
  let m (ξ : V) := rootTranslationFourierPhase c (0, ξ)
  let hm : Continuous m := continuous_subtype_val.comp (Real.continuous_fourierChar.comp
    (continuous_const.inner continuous_id))
  realL2Multiplier (fun ξ => (m ξ).re) (Complex.continuous_re.comp hm).measurable
      (fun ξ => (Complex.abs_re_le_norm _).trans_eq (norm_rootTranslationFourierPhase c (0, ξ))) +
    Complex.I • realL2Multiplier (fun ξ => (m ξ).im) (Complex.continuous_im.comp hm).measurable
      (fun ξ => (Complex.abs_im_le_norm _).trans_eq (norm_rootTranslationFourierPhase c (0, ξ)))

private theorem coeFn_translationFrequencyMultiplier (c : V) (u : Signal) :
    (translationFrequencyMultiplier c u : V → ℂ) =ᵐ[vol]
      fun ξ => rootTranslationFourierPhase c (0, ξ) * u ξ := by
  let m (ξ : V) := rootTranslationFourierPhase c (0, ξ)
  let hm : Continuous m := continuous_subtype_val.comp (Real.continuous_fourierChar.comp
    (continuous_const.inner continuous_id))
  let R : Signal →L[ℂ] Signal := realL2Multiplier (fun ξ => (m ξ).re)
    (Complex.continuous_re.comp hm).measurable
    (fun ξ => (Complex.abs_re_le_norm _).trans_eq (norm_rootTranslationFourierPhase c (0, ξ)))
  let J : Signal →L[ℂ] Signal := realL2Multiplier (fun ξ => (m ξ).im)
    (Complex.continuous_im.comp hm).measurable
    (fun ξ => (Complex.abs_im_le_norm _).trans_eq (norm_rootTranslationFourierPhase c (0, ξ)))
  have hR : (R u : V → ℂ) =ᵐ[vol] fun ξ => ((m ξ).re : ℂ) * u ξ := coeFn_realL2Multiplier _ _ _
  have hJ : (J u : V → ℂ) =ᵐ[vol] fun ξ => ((m ξ).im : ℂ) * u ξ := coeFn_realL2Multiplier _ _ _
  change ((R u + Complex.I • J u : Signal) : V → ℂ) =ᵐ[vol] _
  filter_upwards [hR, hJ, Lp.coeFn_add (R u) (Complex.I • J u), Lp.coeFn_smul Complex.I (J u) ]
    with ξ hre him hsum hsmul
  simp only [hsum, Pi.add_apply, hsmul, Pi.smul_apply, hre, him, smul_eq_mul]
  calc
    _ = (((m ξ).re : ℂ) + ((m ξ).im : ℂ) * Complex.I) * u ξ := by ring
    _ = _ := by rw [Complex.re_add_im]

theorem ae_fourier_rootSignalTranslation (c : V) (u : Signal) :
    ((𝓕 (rootSignalTranslation c u) : Signal) : V → ℂ) =ᵐ[vol]
      fun ξ => rootTranslationFourierPhase c (0, ξ) * (𝓕 u : Signal) ξ := by
  let F := Lp.fourierTransformₗᵢ V ℂ
  let T := rootSignalTranslation c
  let M := translationFrequencyMultiplier c
  have hd : DenseRange (SchwartzMap.toLpCLM ℂ ℂ 2 vol) := SchwartzMap.denseRange_toLpCLM (by simp)
  have he : F (T u) = M (F u) := by
    refine hd.induction_on u (isClosed_eq (F.continuous.comp T.continuous)
      (M.continuous.comp F.continuous)) ?_
    intro f
    change (𝓕 (rootSignalTranslation c (f.toLp 2 vol)) : Signal) = M (𝓕 (f.toLp 2 vol))
    rw [rootSignalTranslation_toLp]
    apply Lp.ext
    filter_upwards [ae_fourier_toLp_rootSchwartzTranslation c f,
      coeFn_translationFrequencyMultiplier c (𝓕 (f.toLp 2 vol))] with ξ h₁ h₂
    exact h₁.trans h₂.symm
  change ((F (T u)) : V → ℂ) =ᵐ[vol] _
  rw [he]
  exact coeFn_translationFrequencyMultiplier c (𝓕 u)

theorem rootFourierBand_rootSignalTranslation
    (c : V) (p : V → ℝ) (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1) (u : Signal) :
    rootFourierBand p hp hb (rootSignalTranslation c u) =
      rootSignalTranslation c (rootFourierBand p hp hb u) := by
  apply (Lp.fourierTransformₗᵢ V ℂ).injective
  apply Lp.ext
  filter_upwards [ae_fourier_rootFourierBand hp hb (rootSignalTranslation c u),
    ae_fourier_rootSignalTranslation c u, ae_fourier_rootSignalTranslation c (rootFourierBand p hp hb u),
    ae_fourier_rootFourierBand hp hb u] with ξ hP hT hTP hu
  change (𝓕 (rootFourierBand p hp hb (rootSignalTranslation c u)) : Signal) ξ =
    (𝓕 (rootSignalTranslation c (rootFourierBand p hp hb u)) : Signal) ξ
  rw [hP, hT, hTP, hu]
  ring

set_option maxHeartbeats 2400000 in
/-- A single contribution to the finite root channel is transported by
    dilation and translation. Its actual root Fourier symbol must agree
    with the transported child symbol. -/
theorem rootBandedChannel_rootScalarTranslation
    (q : ℝ) (hq : 0 < q) (c : V)
    (p pRoot : V → ℝ) (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1)
    (hpRoot : Measurable pRoot) (hbRoot : ∀ ξ, |pRoot ξ| ≤ 1)
    (hSelected : ∀ ξ, pRoot ξ = p (q⁻¹ • ξ))
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ x : V, ‖ψ x‖ₑ ^ (2 : ℕ)) = 1)
    (a : V × V → ℝ) (ha : Measurable a) (hab : ∀ z, |a z| ≤ 1) (u : Signal) :
    let ψq := rootSchwartzDilation q hq ψ
    let hψq := (lintegral_sq_rootSchwartzDilation q hq ψ).trans hψ
    let κ := rootPhaseTranslation c ∘ rootPhaseDilation q
    let hκ := (measurePreserving_rootPhaseTranslation c).comp (measurePreserving_rootPhaseDilation q hq)
    let U := fun f => rootScalarDilationL2 q hq (rootSignalTranslation c f)
    let B := rootFourierBand p hp hb
    let BRoot := rootFourierBand pRoot hpRoot hbRoot
    BRoot (shortTimeAntiWick ψq hψq (a ∘ κ) (ha.comp hκ.measurable) (fun z => hab (κ z)) (BRoot (U u))) =
      U (B (shortTimeAntiWick ψ hψ a ha hab (B u))) := by
  intro ψq hψq κ hκ U B BRoot
  have hsymbol : pRoot = rootDilationFrequencySymbol q p := funext hSelected
  have hB (w : Signal) : BRoot (U w) = U (B w) := by
    subst pRoot
    change rootFourierBand (rootDilationFrequencySymbol q p) hpRoot hbRoot
        (rootScalarDilationL2 q hq (rootSignalTranslation c w)) =
      rootScalarDilationL2 q hq (rootSignalTranslation c (rootFourierBand p hp hb w))
    exact (rootFourierBand_rootScalarDilation q hq p hp hb (rootSignalTranslation c w)).trans
      (congrArg (rootScalarDilationL2 q hq) (rootFourierBand_rootSignalTranslation c p hp hb w))
  let Q := shortTimeAntiWick ψ hψ a ha hab
  let QRoot := shortTimeAntiWick ψq hψq (a ∘ κ) (ha.comp hκ.measurable) (fun z => hab (κ z))
  have hQ (w : Signal) : QRoot (U w) = U (Q w) := by
    let b := a ∘ rootPhaseTranslation c
    have hm : Measurable b := ha.comp (measurePreserving_rootPhaseTranslation c).measurable
    have hb' (z : V × V) : |b z| ≤ 1 := hab (rootPhaseTranslation c z)
    exact (shortTimeAntiWick_rootScalarDilation_apply q hq ψ hψ hm hb' (rootSignalTranslation c w)).trans
      (congrArg (rootScalarDilationL2 q hq) (shortTimeAntiWick_rootSignalTranslation_apply c ψ hψ ha hab w))
  change BRoot (QRoot (BRoot (U u))) = U (B (Q (B u)))
  rw [hB u, hQ (B u), hB (Q (B u))]

end NavierStokes
