import RootOverlapCutoffTaylor
import RootChannelMovingMaskMeasurability

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Phase" => V × V
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2

private noncomputable abbrev phaseVolume := (volume : Measure V).prod (volume : Measure V)

/-- A uniform quadratic remainder gives the phase-uniform first-order
    estimate used to differentiate the collar mask synthesis. -/
theorem uniform_phaseTaylor_of_quadratic {X : Type*} {c : ℝ → X → ℝ} {dc : X → ℝ} {τ L : ℝ}
    (hL : 0 ≤ L) (hT : ∀ h z, |c (τ + h) z - c τ z - h * dc z| ≤ L / 2 * h ^ 2) :
    ∀ ε > (0 : ℝ), ∀ᶠ t in 𝓝 τ, ∀ z,
      |c t z - c τ z - (t - τ) * dc z| ≤ ε * |t - τ| := by
  intro ε hε
  have hLp : 0 < L + 1 := by linarith
  filter_upwards [Metric.ball_mem_nhds τ (div_pos hε hLp)] with t ht z
  rw [Metric.mem_ball, Real.dist_eq] at ht
  have ht' := (le_div_iff₀ hLp).mp ht.le
  have hsmall : L / 2 * |t - τ| ≤ ε :=
    (mul_le_mul_of_nonneg_right (by linarith : L / 2 ≤ L + 1) (abs_nonneg _)).trans
      (by simpa only [mul_comm] using ht')
  have htz := hT (t - τ) z
  rw [show τ + (t - τ) = t by ring] at htz
  calc
    _ ≤ L / 2 * (t - τ) ^ 2 := htz
    _ = (L / 2 * |t - τ|) * |t - τ| := by rw [← sq_abs (t - τ)]; ring
    _ ≤ ε * |t - τ| := mul_le_mul_of_nonneg_right hsmall (abs_nonneg _)

set_option maxHeartbeats 1050000 in
/-- The squared symbol-weighted phase mass of the actual packet analysis is
    strongly measurable when the bounded real symbol is jointly measurable. -/
theorem stronglyMeasurable_rootVelocityPhaseSquareMass
    {T : Type*} [MeasurableSpace T]
    (p : V → ℝ) (hp : Measurable p) (hp₁ : ∀ ξ, |p ξ| ≤ 1)
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1)
    (b : T → Phase → ℝ) (hb : Measurable (Function.uncurry b)) {K : ℝ} (hK : 0 < K)
    (hb₁ : ∀ t η, |b t η| ≤ K) (u : T → Packet) (hu : StronglyMeasurable u) :
    StronglyMeasurable (fun t => ∫ η, |b t η| ^ 2 *
      ‖rootVelocityPacketAnalysis p hp hp₁ ψ hψ (u t) η‖ ^ 2 ∂phaseVolume) := by
  letI : MeasurableSpace.CountablyGenerated Phase := BorelSpace.countablyGenerated
  letI : IsSeparable phaseVolume := isSeparable_of_sigmaFinite phaseVolume
  let C := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) vol
  let P := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 => Lp ℂ 2 vol)
  let B := rootFourierBand p hp hp₁
  let F := shortTimeFourierIsometry ψ hψ
  let f (i : Fin 3) (t : T) := F (B (C (u t) i))
  have hf (i : Fin 3) : StronglyMeasurable (f i) :=
    ((F.continuous.comp B.continuous).comp ((continuous_apply i).comp
      (P.continuous.comp C.continuous))).comp_stronglyMeasurable hu
  let hb₀ (t : T) : Measurable (b t) := hb.comp (measurable_const.prodMk measurable_id)
  let g (i : Fin 3) (t : T) := boundedRealL2Multiplier (b t) (hb₀ t) hK (hb₁ t) (f i t)
  let b' (t : T) (η : Phase) := b t η / K
  have hb' (t : T) : Measurable (b' t) := (hb₀ t).div_const K
  have hb'₁ (t : T) (η : Phase) : |b' t η| ≤ 1 := by
    change |b t η / K| ≤ 1
    rw [abs_div, abs_of_pos hK]
    exact (div_le_one₀ hK).mpr (hb₁ t η)
  have hg (i : Fin 3) : StronglyMeasurable (g i) := by
    change StronglyMeasurable (fun t => (K : ℂ) • realL2Multiplier (b' t) (hb' t) (hb'₁ t) (f i t))
    exact stronglyMeasurable_const.smul
      (stronglyMeasurable_realL2Multiplier_apply_of_joint_mask b' (hb.div_const K) hb' hb'₁ (hf i))
  have hEq (t : T) : (∫ η, |b t η| ^ 2 *
      ‖rootVelocityPacketAnalysis p hp hp₁ ψ hψ (u t) η‖ ^ 2 ∂phaseVolume) =
        ∑ i : Fin 3, ‖g i t‖ ^ 2 := by
    simp only [← integral_sq_norm_lp_eq]
    rw [← integral_finset_sum Finset.univ (fun i _ =>
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (g i t))).mp (Lp.memLp (g i t)))]
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr (fun i =>
      coeFn_boundedRealL2Multiplier (b t) (hb₀ t) hK (hb₁ t) (f i t)),
      ae_vectorL2Coordinates_symm phaseVolume (WithLp.toLp 2 (fun i => f i t))] with η hgη hη
    change rootVelocityPacketAnalysis p hp hp₁ ψ hψ (u t) η =
      WithLp.toLp 2 (fun i => f i t η) at hη
    rw [hη, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change |b t η| ^ 2 * ‖f i t η‖ ^ 2 = ‖g i t η‖ ^ 2
    rw [show g i t η = _ from hgη i, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  rw [funext hEq]
  simpa only [Finset.sum_apply] using
    Finset.stronglyMeasurable_sum Finset.univ (fun i _ => (hg i).norm.pow 2)

set_option maxHeartbeats 1000000 in
/-- On the actual velocity packet analysis, integrability of the overlap
    phase mass and uniform quadratic Taylor bounds give the corresponding
    activation time budget. -/
theorem integrable_rootCollarActivationMass_and_integral_le_overlap
    {μ : Measure ℝ} (p : V → ℝ) (hp : Measurable p) (hp₁ : ∀ ξ, |p ξ| ≤ 1)
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1)
    (c m dc dm : ℝ → Phase → ℝ)
    (hcj : Measurable (Function.uncurry c)) (hmj : Measurable (Function.uncurry m))
    (hdcj : Measurable (Function.uncurry dc)) (hdmj : Measurable (Function.uncurry dm))
    (hc : ∀ t η, c t η ∈ Icc (0 : ℝ) 1) (hm : ∀ t η, m t η ∈ Icc (0 : ℝ) 1)
    {Lc Lm : ℝ} (hLc : 0 ≤ Lc) (hLm : 0 ≤ Lm)
    (hcT : ∀ t h η, |c (t + h) η - c t η - h * dc t η| ≤ Lc / 2 * h ^ 2)
    (hmT : ∀ t h η, |m (t + h) η - m t η - h * dm t η| ≤ Lm / 2 * h ^ 2)
    (u : ℝ → Packet) (hu : StronglyMeasurable u) :
    let ρ (t : ℝ) (η : Phase) := ‖rootVelocityPacketAnalysis p hp hp₁ ψ hψ (u t) η‖ ^ 2
    let Ω (t : ℝ) := ∫ η, (c t η * m t η) * ρ t η ∂phaseVolume
    let β (t : ℝ) (η : Phase) := dc t η * m t η + c t η * dm t η
    let Γ (t : ℝ) := ∫ η, |β t η| ^ 2 * ρ t η ∂phaseVolume
    Integrable Ω μ → Integrable Γ μ ∧
      (∫ t, Γ t ∂μ) ≤ 4 * (Lc + Lm) * ∫ t, Ω t ∂μ := by
  intro ρ Ω β Γ hΩ
  have hβ : Measurable (Function.uncurry β) := (hdcj.mul hmj).add (hcj.mul hdmj)
  have hsq (t : ℝ) (η : Phase) : |dc t η| ≤ Real.sqrt (2 * Lc) ∧ |dm t η| ≤ Real.sqrt (2 * Lm) := by
    constructor
    · apply Real.le_sqrt_of_sq_le
      rw [sq_abs]
      exact (sq_nonnegativeCutoff_timeDerivative_le (fun τ => (hc τ η).1) hLc (fun h => hcT t h η)).trans
        (mul_le_of_le_one_right (by positivity) (hc t η).2)
    · apply Real.le_sqrt_of_sq_le
      rw [sq_abs]
      exact (sq_nonnegativeCutoff_timeDerivative_le (fun τ => (hm τ η).1) hLm (fun h => hmT t h η)).trans
        (mul_le_of_le_one_right (by positivity) (hm t η).2)
  let K : ℝ := Real.sqrt (2 * Lc) + Real.sqrt (2 * Lm) + 1
  have hK : 0 < K := by dsimp only [K]; positivity
  have hβ₁ (t : ℝ) (η : Phase) : |β t η| ≤ K := by
    calc
      _ ≤ |dc t η * m t η| + |c t η * dm t η| := abs_add_le _ _
      _ ≤ Real.sqrt (2 * Lc) + Real.sqrt (2 * Lm) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (hm t η).1, abs_of_nonneg (hc t η).1]
        exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (hm t η).2).trans (hsq t η).1)
          ((mul_le_of_le_one_left (abs_nonneg _) (hc t η).2).trans (hsq t η).2)
      _ ≤ K := le_add_of_nonneg_right zero_le_one
  have hΓm : AEStronglyMeasurable Γ μ :=
    (stronglyMeasurable_rootVelocityPhaseSquareMass p hp hp₁ ψ hψ β hβ hK hβ₁ u hu).aestronglyMeasurable
  have hpoint (t : ℝ) : Γ t ≤ 4 * (Lc + Lm) * Ω t := by
    let A := rootVelocityPacketAnalysis p hp hp₁ ψ hψ (u t)
    have hρ : Integrable (ρ t) phaseVolume :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable A)).mp (Lp.memLp A)
    have hmSlice (f : ℝ → Phase → ℝ) (hf : Measurable (Function.uncurry f)) : Measurable (f t) :=
      hf.comp (measurable_const.prodMk measurable_id)
    exact (integrable_cutoffProductActivation_and_integral_le_overlap hLc hLm c m (dc t) (dm t) (ρ t) hc hm
      (hmSlice c hcj) (hmSlice m hmj) (hmSlice dc hdcj) (hmSlice dm hdmj)
      (hcT t) (hmT t) hρ (Eventually.of_forall fun _ => sq_nonneg _)).2.2
  have hΓ₀ (t : ℝ) : 0 ≤ Γ t := integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hmajor := hΩ.const_mul (4 * (Lc + Lm))
  have hΓ : Integrable Γ μ := hmajor.mono' hΓm (Eventually.of_forall fun t => by
    simpa only [Real.norm_of_nonneg (hΓ₀ t)] using hpoint t)
  refine ⟨hΓ, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono_ae hΓ hmajor (Eventually.of_forall hpoint)

end NavierStokes
