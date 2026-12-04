import AntiWickFrequencyTail
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# Spatial differentiation of anti-Wick operators

Fourier covariance puts each fixed-frequency STFT slice in Schwartz space
after removal of its common phase. The phase cancels in the matrix element
of an anti-Wick operator, where integration by parts transfers a spatial
derivative to the mask.
-/

open Filter MeasureTheory
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "D" => LineDeriv.lineDerivOp
local notation "μ" => (volume : Measure V)
local notation "μphase" => (Measure.prod μ μ)

private noncomputable def dephasedSTFT (ψ f : 𝓢(V, ℂ)) (ξ : V) : 𝓢(V, ℂ) :=
  𝓕⁻ (shortTimeFourierWindowedSignal (𝓕 ψ) ξ (𝓕 f))

private theorem dephasedSTFT_apply (ψ f : 𝓢(V, ℂ)) (y ξ : V) :
    dephasedSTFT ψ f ξ y = shortTimeFourier (𝓕 ψ) (𝓕 f) (ξ, -y) := by
  rw [dephasedSTFT, SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg]
  rfl

private theorem lineDerivOp_dephasedSTFT (ψ f : 𝓢(V, ℂ)) (ξ d : V) :
    D d (dephasedSTFT ψ f ξ) = dephasedSTFT ψ (D d f) ξ := by
  have ht : Function.HasTemperateGrowth (fun x : V => ⟪x, d⟫_ℝ) := by
    let A : V →L[ℝ] ℝ := innerSL ℝ d
    rw [show (fun x : V => ⟪x, d⟫_ℝ) = (A : V → ℝ) from
      funext fun x => (real_inner_comm x d).symm]
    exact A.hasTemperateGrowth
  simp only [dephasedSTFT, SchwartzMap.lineDerivOp_fourierInv_eq,
    SchwartzMap.fourier_lineDerivOp_eq, map_smul]
  congr 2
  ext x
  rw [SchwartzMap.smulLeftCLM_apply_apply ht, shortTimeFourierWindowedSignal_apply,
    shortTimeFourierWindowedSignal_apply, SchwartzMap.smulLeftCLM_apply_apply ht]
  simp only [mul_smul_comm]

private noncomputable def stftProduct (ψ f g : 𝓢(V, ℂ)) (ξ : V) : 𝓢(V, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun y => (starRingEnd ℂ) (dephasedSTFT ψ f ξ y))
    (dephasedSTFT ψ g ξ)

private theorem stftProduct_apply (ψ f g : 𝓢(V, ℂ)) (y ξ : V) :
    stftProduct ψ f g ξ y =
      (starRingEnd ℂ) (dephasedSTFT ψ f ξ y) * dephasedSTFT ψ g ξ y :=
  SchwartzMap.smulLeftCLM_apply_apply
    (Complex.conjCLE.toContinuousLinearMap.hasTemperateGrowth.comp
      (dephasedSTFT ψ f ξ).hasTemperateGrowth) _ _

private theorem stftProduct_eq (ψ f g : 𝓢(V, ℂ)) (y ξ : V) :
    (starRingEnd ℂ) (shortTimeFourier ψ f (y, ξ)) * shortTimeFourier ψ g (y, ξ) =
      stftProduct ψ f g ξ y := by
  rw [shortTimeFourier_fourier_covariance ψ f y ξ,
    shortTimeFourier_fourier_covariance ψ g y ξ, stftProduct_apply,
    dephasedSTFT_apply, dephasedSTFT_apply, map_mul]
  let c : Circle := 𝐞 (-⟪y, ξ⟫_ℝ)
  have hc : (starRingEnd ℂ) (c : ℂ) * (c : ℂ) = 1 := by
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
  calc
    _ = ((starRingEnd ℂ) (c : ℂ) * (c : ℂ)) *
          ((starRingEnd ℂ) (shortTimeFourier (𝓕 ψ) (𝓕 f) (ξ, -y)) *
            shortTimeFourier (𝓕 ψ) (𝓕 g) (ξ, -y)) := by dsimp [c]; ring
    _ = _ := by rw [hc, one_mul]

private theorem lineDerivOp_stftProduct (ψ f g : 𝓢(V, ℂ)) (ξ d : V) :
    D d (stftProduct ψ f g ξ) =
      stftProduct ψ (D d f) g ξ + stftProduct ψ f (D d g) ξ := by
  ext y
  let F := dephasedSTFT ψ f ξ
  let G := dephasedSTFT ψ g ξ
  have hF : HasFDerivAt (⇑F) (fderiv ℝ (⇑F) y) y :=
    (F.differentiable y).hasFDerivAt
  have hG : HasFDerivAt (⇑G) (fderiv ℝ (⇑G) y) y :=
    (G.differentiable y).hasFDerivAt
  have hcF := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp y hF
  have hp := hcF.mul hG
  letI : ContinuousSMul ℝ ℂ := ⟨by
    simpa only [Complex.real_smul] using
      (Complex.continuous_ofReal.comp continuous_fst).mul
        (continuous_snd : Continuous (Prod.snd : ℝ × ℂ → ℂ))⟩
  have hpoint := congrArg (fun L : V →L[ℝ] ℂ => L d) hp.fderiv
  change (fderiv ℝ (fun t => (starRingEnd ℂ) (F t) * G t) y) d =
    (starRingEnd ℂ) (F y) * fderiv ℝ (⇑G) y d +
      G y * (starRingEnd ℂ) (fderiv ℝ (⇑F) y d) at hpoint
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.add_apply,
    stftProduct_apply, stftProduct_apply, ← lineDerivOp_dephasedSTFT,
    ← lineDerivOp_dephasedSTFT, SchwartzMap.lineDerivOp_apply_eq_fderiv,
    SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have he : (⇑(stftProduct ψ f g ξ)) = fun t => (starRingEnd ℂ) (F t) * G t :=
    funext fun t => stftProduct_apply ψ f g t ξ
  rw [he]
  change fderiv ℝ _ y d = (starRingEnd ℂ) (fderiv ℝ (⇑F) y d) * G y +
    (starRingEnd ℂ) (F y) * fderiv ℝ (⇑G) y d
  rw [hpoint]
  ring

/-- Anti-Wick quantization for a real mask bounded by a positive constant. -/
noncomputable def boundedShortTimeAntiWick (ψ : 𝓢(V, ℂ))
    (hψ : ∫⁻ x : V, ‖ψ x‖ₑ ^ (2 : ℕ) = 1) (a : V × V → ℝ) (ha : Measurable a)
    {A : ℝ} (hA : 0 < A) (haA : ∀ z, |a z| ≤ A) : SignalL2 V →L[ℂ] SignalL2 V :=
  let W := (shortTimeFourierIsometry ψ hψ).toContinuousLinearMap
  W.adjoint.comp ((boundedRealL2Multiplier a ha hA haA).comp W)

theorem boundedShortTimeAntiWick_one (ψ : 𝓢(V, ℂ))
    (hψ : ∫⁻ x : V, ‖ψ x‖ₑ ^ (2 : ℕ) = 1) (a : V × V → ℝ) (ha : Measurable a)
    (ha₁ : ∀ z, |a z| ≤ 1) :
    boundedShortTimeAntiWick ψ hψ a ha zero_lt_one ha₁ = shortTimeAntiWick ψ hψ a ha ha₁ := by
  simp only [boundedShortTimeAntiWick, boundedRealL2Multiplier_one, shortTimeAntiWick, antiWick]

private theorem ae_inner_shortTimeFourier_mask (ψ : 𝓢(V, ℂ))
    (hψ : ∫⁻ x : V, ‖ψ x‖ₑ ^ (2 : ℕ) = 1) (a : V × V → ℝ) (ha : Measurable a)
    {A : ℝ} (hA : 0 < A) (haA : ∀ z, |a z| ≤ A) (f g : 𝓢(V, ℂ)) :
    let W := shortTimeFourierIsometry ψ hψ
    let M := boundedRealL2Multiplier a ha hA haA
    (fun z => ⟪M (W (f.toLp 2 μ)) z, W (g.toLp 2 μ) z⟫_ℂ) =ᵐ[μphase]
      fun z => (a z : ℂ) * stftProduct ψ f g z.2 z.1 := by
  dsimp only
  filter_upwards [coeFn_boundedRealL2Multiplier a ha hA haA
      (shortTimeFourierIsometry ψ hψ (f.toLp 2 μ)),
    shortTimeFourierIsometry_toLp ψ hψ f, shortTimeFourierIsometry_toLp ψ hψ g] with z hm hf hg
  rw [hm, hf, hg, RCLike.inner_apply', map_mul, Complex.conj_ofReal]
  rw [← stftProduct_eq ψ f g z.1 z.2]
  ring

/-- Pairing the anti-Wick operator on Schwartz signals gives an integrable
    phase-space pairing. -/
private theorem inner_boundedShortTimeAntiWick (ψ : 𝓢(V, ℂ))
    (hψ : ∫⁻ x : V, ‖ψ x‖ₑ ^ (2 : ℕ) = 1) (a : V × V → ℝ) (ha : Measurable a)
    {A : ℝ} (hA : 0 < A) (haA : ∀ z, |a z| ≤ A) (f g : 𝓢(V, ℂ)) :
    Integrable (fun z => (a z : ℂ) * stftProduct ψ f g z.2 z.1) μphase ∧
      ⟪boundedShortTimeAntiWick ψ hψ a ha hA haA (f.toLp 2 μ), g.toLp 2 μ⟫_ℂ =
        ∫ z, (a z : ℂ) * stftProduct ψ f g z.2 z.1 ∂μphase := by
  have h := ae_inner_shortTimeFourier_mask ψ hψ a ha hA haA f g
  refine ⟨(L2.integrable_inner _ _).congr h, ?_⟩
  simpa only [boundedShortTimeAntiWick, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left, L2.inner_def] using integral_congr_ae h

/-- Differentiation of the mask along the position coordinate on each
    fixed-frequency slice. -/
def IsWeakAntiWickPositionDerivative (a b : V × V → ℝ) (d : V) : Prop :=
  ∀ ξ : V, ∀ φ : 𝓢(V, ℂ),
    (∫ y, (b (y, ξ) : ℂ) * φ y ∂μ) = -(∫ y, (a (y, ξ) : ℂ) * D d φ y ∂μ)

/-- The weak spatial derivative of the mask gives the commutator with
    differentiation, evaluated on two Schwartz signals. -/
theorem shortTimeAntiWick_spatial_commutator (ψ f g : 𝓢(V, ℂ))
    (hψ : ∫⁻ x : V, ‖ψ x‖ₑ ^ (2 : ℕ) = 1) (d : V)
    (a b : V × V → ℝ) (ha : Measurable a) (hb : Measurable b) (ha₁ : ∀ z, |a z| ≤ 1)
    {B : ℝ} (hB : 0 < B) (hbB : ∀ z, |b z| ≤ B)
    (hweak : IsWeakAntiWickPositionDerivative a b d) :
    ⟪boundedShortTimeAntiWick ψ hψ b hb hB hbB (f.toLp 2 μ), g.toLp 2 μ⟫_ℂ =
      -⟪shortTimeAntiWick ψ hψ a ha ha₁ ((D d f).toLp 2 μ), g.toLp 2 μ⟫_ℂ -
        ⟪shortTimeAntiWick ψ hψ a ha ha₁ (f.toLp 2 μ), (D d g).toLp 2 μ⟫_ℂ := by
  have h₀ := inner_boundedShortTimeAntiWick ψ hψ b hb hB hbB f g
  have h₁ := inner_boundedShortTimeAntiWick ψ hψ a ha zero_lt_one ha₁ (D d f) g
  have h₂ := inner_boundedShortTimeAntiWick ψ hψ a ha zero_lt_one ha₁ f (D d g)
  have hs : Integrable (fun z : V × V =>
      (a z : ℂ) * stftProduct ψ (D d f) g z.2 z.1 +
        (a z : ℂ) * stftProduct ψ f (D d g) z.2 z.1) μphase := h₁.1.add h₂.1
  rw [← boundedShortTimeAntiWick_one, h₀.2, h₁.2, h₂.2, sub_eq_add_neg, ← neg_add,
    ← integral_add h₁.1 h₂.1]
  rw [integral_prod_symm _ h₀.1, integral_prod_symm _ hs, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  change (∫ y, (b (y, ξ) : ℂ) * stftProduct ψ f g ξ y ∂μ) =
    -(∫ y, (a (y, ξ) : ℂ) * stftProduct ψ (D d f) g ξ y +
      (a (y, ξ) : ℂ) * stftProduct ψ f (D d g) ξ y ∂μ)
  rw [hweak ξ (stftProduct ψ f g ξ), lineDerivOp_stftProduct]
  simp only [SchwartzMap.add_apply, mul_add]

theorem norm_inner_boundedShortTimeAntiWick_le (ψ : 𝓢(V, ℂ))
    (hψ : ∫⁻ x : V, ‖ψ x‖ₑ ^ (2 : ℕ) = 1) (b : V × V → ℝ) (hb : Measurable b)
    {B : ℝ} (hB : 0 < B) (hbB : ∀ z, |b z| ≤ B) (f g : SignalL2 V) :
    ‖⟪boundedShortTimeAntiWick ψ hψ b hb hB hbB f, g⟫_ℂ‖ ≤ B * ‖f‖ * ‖g‖ := by
  let W := shortTimeFourierIsometry ψ hψ
  let M : PhaseL2 V →L[ℂ] PhaseL2 V := boundedRealL2Multiplier b hb hB hbB
  simp only [boundedShortTimeAntiWick, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left]
  change ‖⟪M (W f), W g⟫_ℂ‖ ≤ _
  calc
    _ ≤ ‖M (W f)‖ * ‖W g‖ := norm_inner_le_norm _ _
    _ ≤ ‖M‖ * ‖W f‖ * ‖W g‖ :=
      mul_le_mul_of_nonneg_right (M.le_opNorm (W f)) (norm_nonneg _)
    _ ≤ _ := by
      rw [W.norm_map, W.norm_map]
      have hM : ‖M‖ ≤ B := norm_boundedRealL2Multiplier_le b hb hB hbB
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hM (norm_nonneg _)) (norm_nonneg _)

/-- The weak second-order commutator as two first-order mask pairings. -/
theorem shortTimeAntiWick_secondOrder_commutator (ψ f g : 𝓢(V, ℂ))
    (hψ : ∫⁻ x : V, ‖ψ x‖ₑ ^ (2 : ℕ) = 1) (d₁ d₂ : V)
    (a b₁ b₂ : V × V → ℝ) (ha : Measurable a) (hb₁ : Measurable b₁)
    (hb₂ : Measurable b₂) (ha₁ : ∀ z, |a z| ≤ 1) {B₁ B₂ : ℝ}
    (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (hb₁B : ∀ z, |b₁ z| ≤ B₁)
    (hb₂B : ∀ z, |b₂ z| ≤ B₂) (hw₁ : IsWeakAntiWickPositionDerivative a b₁ d₁)
    (hw₂ : IsWeakAntiWickPositionDerivative a b₂ d₂) :
    let Q := shortTimeAntiWick ψ hψ a ha ha₁
    ⟪Q (f.toLp 2 μ), (D d₂ (D d₁ g)).toLp 2 μ⟫_ℂ -
        ⟪Q ((D d₁ (D d₂ f)).toLp 2 μ), g.toLp 2 μ⟫_ℂ =
      -⟪boundedShortTimeAntiWick ψ hψ b₂ hb₂ hB₂ hb₂B (f.toLp 2 μ), (D d₁ g).toLp 2 μ⟫_ℂ +
        ⟪boundedShortTimeAntiWick ψ hψ b₁ hb₁ hB₁ hb₁B ((D d₂ f).toLp 2 μ), g.toLp 2 μ⟫_ℂ := by
  have h₁ := shortTimeAntiWick_spatial_commutator ψ (D d₂ f) g hψ d₁
    a b₁ ha hb₁ ha₁ hB₁ hb₁B hw₁
  have h₂ := shortTimeAntiWick_spatial_commutator ψ f (D d₁ g) hψ d₂
    a b₂ ha hb₂ ha₁ hB₂ hb₂B hw₂
  dsimp only
  rw [h₁, h₂]
  abel

/-- Pairing the second-order commutator moves one derivative to the test
    function, so its bound uses only first derivatives of the mask. -/
theorem shortTimeAntiWick_secondOrder_commutator_bound (ψ f g : 𝓢(V, ℂ))
    (hψ : ∫⁻ x : V, ‖ψ x‖ₑ ^ (2 : ℕ) = 1) (d₁ d₂ : V)
    (a b₁ b₂ : V × V → ℝ) (ha : Measurable a) (hb₁ : Measurable b₁)
    (hb₂ : Measurable b₂) (ha₁ : ∀ z, |a z| ≤ 1) {B₁ B₂ : ℝ}
    (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (hb₁B : ∀ z, |b₁ z| ≤ B₁)
    (hb₂B : ∀ z, |b₂ z| ≤ B₂) (hw₁ : IsWeakAntiWickPositionDerivative a b₁ d₁)
    (hw₂ : IsWeakAntiWickPositionDerivative a b₂ d₂) :
    let Q := shortTimeAntiWick ψ hψ a ha ha₁
    ‖⟪Q (f.toLp 2 μ), (D d₂ (D d₁ g)).toLp 2 μ⟫_ℂ -
        ⟪Q ((D d₁ (D d₂ f)).toLp 2 μ), g.toLp 2 μ⟫_ℂ‖ ≤
      B₂ * ‖f.toLp 2 μ‖ * ‖(D d₁ g).toLp 2 μ‖ +
        B₁ * ‖(D d₂ f).toLp 2 μ‖ * ‖g.toLp 2 μ‖ := by
  let u : SignalL2 V := f.toLp 2 μ
  let v : SignalL2 V := g.toLp 2 μ
  let du : SignalL2 V := (D d₂ f).toLp 2 μ
  let dv : SignalL2 V := (D d₁ g).toLp 2 μ
  let Q := shortTimeAntiWick ψ hψ a ha ha₁
  let Q₁ := boundedShortTimeAntiWick ψ hψ b₁ hb₁ hB₁ hb₁B
  let Q₂ := boundedShortTimeAntiWick ψ hψ b₂ hb₂ hB₂ hb₂B
  have hcancel {x y p q : ℂ} {P Q : ℝ} (he : x - y = -p + q)
      (hp : ‖p‖ ≤ P) (hq : ‖q‖ ≤ Q) : ‖x - y‖ ≤ P + Q := by
    rw [he]
    exact (norm_add_le (-p) q).trans (add_le_add ((norm_neg p).le.trans hp) hq)
  have he :
      ⟪Q u, (D d₂ (D d₁ g)).toLp 2 μ⟫_ℂ - ⟪Q ((D d₁ (D d₂ f)).toLp 2 μ), v⟫_ℂ =
        -⟪Q₂ u, dv⟫_ℂ + ⟪Q₁ du, v⟫_ℂ :=
    shortTimeAntiWick_secondOrder_commutator ψ f g hψ d₁ d₂
    a b₁ b₂ ha hb₁ hb₂ ha₁ hB₁ hB₂ hb₁B hb₂B hw₁ hw₂
  have hp : ‖⟪Q₂ u, dv⟫_ℂ‖ ≤ B₂ * ‖u‖ * ‖dv‖ :=
    norm_inner_boundedShortTimeAntiWick_le ψ hψ b₂ hb₂ hB₂ hb₂B u dv
  have hq : ‖⟪Q₁ du, v⟫_ℂ‖ ≤ B₁ * ‖du‖ * ‖v‖ :=
    norm_inner_boundedShortTimeAntiWick_le ψ hψ b₁ hb₁ hB₁ hb₁B du v
  exact hcancel he hp hq

end NavierStokes
