import PeriodicAnnularSupDerivative
import AffineCutoffGradientProduct
import RootSolenoidalDetectorPlateau

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4600000 in
/-- On a sufficiently small wavelength ball, the component that
    witnesses the critical point keeps its sign. Its smooth spatial
    average has a fixed positive absolute lower bound. -/
theorem exists_periodicTerminalAnnular_signedPointAverage {c A : ℝ} (hc : 0 < c) (hA : 0 < A) :
    ∃ b : ContDiffBump (0 : V), ∃ d > (0 : ℝ),
      ∀ {w : Space → Space}, SmoothPeriodicSolenoidal w →
      ∀ S : Finset WaveVector, (∀ k, -k ∈ S ↔ k ∈ S) →
      ∀ {a : ℝ}, 0 < a → (∀ k ∈ S, frequencyMagnitude k ≤ 4 * a) →
      let v := periodicTerminalAnnularVelocity S w
      (∀ x, ‖v x‖ ≤ A * a) → ∀ center : Space, c * a ≤ ‖v center‖ →
      ∃ i : Fin 3, d ≤ |∫ y : V, b y * (a⁻¹ * v (center + a⁻¹ • chart y) i)| := by
  obtain ⟨D, hD, hBernstein⟩ := exists_periodicTerminalAnnularVelocity_supDerivative_bound
  let r := c / (2 * (D * A))
  have hr : 0 < r := by dsimp only [r]; positivity
  let b : ContDiffBump (0 : V) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hbInt : Integrable (b : V → ℝ) vol := b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  have hBall (y : V) (hy : y ∈ Function.support (b : V → ℝ)) : y ∈ Metric.closedBall (0 : V) r := by
    rw [b.support_eq] at hy
    exact Metric.ball_subset_closedBall hy
  have hbEnergy : 0 < ∫ y : V, b y := by
    let B := Metric.ball (0 : V) (r / 2)
    have hOne : ∀ᵐ y ∂((vol).restrict B), b y = 1 := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      exact b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    have hPos : 0 < (vol B).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos vol 0 (half_pos hr)).ne' measure_ball_ne_top
    calc
      _ < (vol B).toReal := hPos
      _ = ∫ y in B, b y := by rw [integral_congr_ae hOne]; simp [Measure.real]
      _ ≤ _ := setIntegral_le_integral hbInt (Eventually.of_forall fun _ => b.nonneg)
  let d := (c / 2) * ∫ y : V, b y
  refine ⟨b, d, mul_pos (half_pos hc) hbEnergy, ?_⟩
  intro w hw S hSym a ha hModes v hsup center hpoint
  let pos (y : V) := center + a⁻¹ • chart y
  let z := v center
  have hdiff : Differentiable ℝ v :=
    (smooth_periodicTerminalAnnularVelocity S w).differentiable (by simp)
  have hDeriv (x : Space) : ‖fderiv ℝ v x‖ ≤ (D * A) * a ^ 2 :=
    (hBernstein hw S hSym ha (mul_nonneg hA.le ha.le) hModes hsup x).trans_eq (by ring)
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3)) (fun i => |z i|) Finset.univ_nonempty
  have hComp : c * a ≤ |z i| := hpoint.trans
    ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j => by simpa only [Real.norm_eq_abs] using hi j (Finset.mem_univ j))
  let sign : ℝ := if 0 ≤ z i then 1 else -1
  have hSign : sign * z i = |z i| := by
    dsimp only [sign]
    split_ifs with hz
    · rw [one_mul, abs_of_nonneg hz]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hz)]
  have hMove (y : V) (hy : y ∈ Metric.closedBall (0 : V) r) :
      ‖v (pos y) - z‖ ≤ c * a / 2 := by
    have hChart : ‖chart y‖ ≤ ‖y‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      fun j => PiLp.norm_apply_le y j
    have hyNorm : ‖y‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_zero_right] using hy
    have hLip := Convex.norm_image_sub_le_of_norm_fderiv_le
      (s := (univ : Set Space)) (fun x _ => hdiff x) (fun x _ => hDeriv x)
      (convex_univ : Convex ℝ (univ : Set Space)) (mem_univ center) (mem_univ (pos y))
    have hPosNorm : ‖pos y - center‖ ≤ r / a := by
      change ‖center + a⁻¹ • chart y - center‖ ≤ _
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le), div_eq_mul_inv, mul_comm r]
      exact mul_le_mul_of_nonneg_left (hChart.trans hyNorm) (inv_nonneg.mpr ha.le)
    calc
      _ ≤ (D * A) * a ^ 2 * ‖pos y - center‖ := hLip
      _ ≤ (D * A) * a ^ 2 * (r / a) := mul_le_mul_of_nonneg_left hPosNorm (by positivity)
      _ = _ := by dsimp only [r]; field_simp [ha.ne', hD.ne', hA.ne']
  let g (y : V) := b y * (a⁻¹ * v (pos y) i)
  have hg : Integrable g vol := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact b.continuous.mul (continuous_const.mul ((continuous_apply i).comp
        (hdiff.continuous.comp (continuous_const.add (chart.continuous.const_smul _)))))
    · exact b.hasCompactSupport.mul_right
  have hpointwise (y : V) : (c / 2) * b y ≤ sign * g y := by
    by_cases hby : b y = 0
    · simp only [g, hby, mul_zero, zero_mul, le_rfl]
    have hy := hBall y hby
    have hdiffi : |v (pos y) i - z i| ≤ c * a / 2 :=
      (norm_le_pi_norm (v (pos y) - z) i).trans (hMove y hy)
    have hSignedDiff : -(c * a / 2) ≤ sign * (v (pos y) i - z i) := by
      dsimp only [sign]
      split_ifs <;> simp only [one_mul, neg_one_mul] <;>
        linarith only [(abs_le.mp hdiffi).1, (abs_le.mp hdiffi).2]
    have hValue : c / 2 ≤ sign * (a⁻¹ * v (pos y) i) := by
      rw [mul_comm a⁻¹ (v (pos y) i), ← mul_assoc, ← div_eq_mul_inv]
      apply (le_div_iff₀ ha).mpr
      linarith only [hSignedDiff, hSign, hComp]
    exact (mul_le_mul_of_nonneg_right hValue b.nonneg).trans_eq (by dsimp only [g]; ring)
  refine ⟨i, ?_⟩
  change d ≤ |∫ y : V, g y|
  calc
    _ = ∫ y : V, (c / 2) * b y := (integral_const_mul _ _).symm
    _ ≤ ∫ y : V, sign * g y := integral_mono (hbInt.const_mul _) (hg.const_mul _) hpointwise
    _ = sign * (∫ y : V, g y) := integral_const_mul _ _
    _ ≤ _ := by
      dsimp only [sign]
      split_ifs <;> simp only [one_mul, neg_one_mul]
      · exact le_abs_self _
      · exact neg_le_abs _

set_option maxHeartbeats 2700000 in
/-- Three fixed real Schwartz tests detect a critical annular point in
    a centered physical cutoff that equals one on the test support. -/
theorem exists_periodicTerminalAnnular_signedPointRead {c A : ℝ} (hc : 0 < c) (hA : 0 < A) :
    ∃ r > (0 : ℝ), ∃ d > (0 : ℝ), ∃ Ψ : Fin 3 → 𝓢(V, C³),
      (∀ i y, Ψ i y = complexAffineVelocity (complexPacketRealVelocity (Ψ i y))) ∧
      ∀ {w : Space → Space}, SmoothPeriodicSolenoidal w →
      ∀ S : Finset WaveVector, (∀ k, -k ∈ S ↔ k ∈ S) →
      ∀ {a : ℝ}, 0 < a → (∀ k ∈ S, frequencyMagnitude k ≤ 4 * a) →
      let v := periodicTerminalAnnularVelocity S w
      (∀ x, ‖v x‖ ≤ A * a) → ∀ center : Space, c * a ≤ ‖v center‖ →
      ∀ χ : V → ℝ, (∀ y ∈ Metric.closedBall (0 : V) r, χ y = 1) →
      ∀ U : Packet, (∀ᵐ y ∂vol, U y =
        complexAffineVelocity (χ y • (a⁻¹ • v (center + a⁻¹ • chart y)))) →
      ∃ i : Fin 3, d ≤ |(⟪U, (Ψ i).toLp 2 vol⟫_ℂ).re| := by
  obtain ⟨b, d, hd, hAverage⟩ := exists_periodicTerminalAnnular_signedPointAverage hc hA
  let profile (i : Fin 3) (y : V) := complexAffineVelocityCLM (b y • basis i)
  have hprofile (i : Fin 3) : ContDiff ℝ ∞ (profile i) :=
    complexAffineVelocityCLM.contDiff.comp (b.contDiff.smul contDiff_const)
  have hcompact (i : Fin 3) : HasCompactSupport (profile i) := by
    have h : HasCompactSupport (fun y : V => b y • basis i) := b.hasCompactSupport.smul_right
    exact h.comp_left (map_zero complexAffineVelocityCLM)
  let Ψ (i : Fin 3) : 𝓢(V, C³) := (hcompact i).toSchwartzMap (hprofile i)
  have hΨ (i : Fin 3) (y : V) : Ψ i y = complexAffineVelocity (b y • basis i) := rfl
  refine ⟨b.rOut, b.rIn_pos.trans b.rIn_lt_rOut, d, hd, Ψ, ?_, ?_⟩
  · intro i y
    rw [hΨ]
    congr 1
  intro w hw S hSym a ha hModes v hsup center hpoint χ hχ U hU
  let pos (y : V) := center + a⁻¹ • chart y
  obtain ⟨i, hi⟩ := hAverage hw S hSym ha hModes hsup center hpoint
  let g (y : V) := b y * (a⁻¹ * v (pos y) i)
  let φ := (Ψ i).toLp 2 vol
  have hRead : (⟪U, φ⟫_ℂ).re = ∫ y : V, g y := by
    calc
      _ = (∫ y : V, ⟪U y, φ y⟫_ℂ).re := congrArg Complex.re (L2.inner_def U φ)
      _ = ∫ y : V, (⟪U y, φ y⟫_ℂ).re := (integral_re (𝕜 := ℂ) (L2.integrable_inner U φ)).symm
      _ = _ := ?_
    apply integral_congr_ae
    filter_upwards [hU, (Ψ i).coeFn_toLp 2 vol] with y hy hφ
    change φ y = Ψ i y at hφ
    rw [hy, hφ, hΨ, re_inner_complexAffineVelocity]
    by_cases hby : b y = 0
    · simp [g, hby, dotVelocity]
    have hSupport : y ∈ Function.support (b : V → ℝ) := hby
    rw [b.support_eq] at hSupport
    have hOne := hχ y (Metric.ball_subset_closedBall hSupport)
    simp [dotVelocity, basis, hOne, g, pos, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  exact ⟨i, hRead.symm ▸ hi⟩

set_option maxHeartbeats 2700000 in
/-- The physical cutoff itself can serve as the averaging weight.
    A transverse test equals the selected coordinate vector across
    its support, so it detects the same signed local average. -/
theorem exists_periodicTerminalAnnular_transversePointRead {c A : ℝ} (hc : 0 < c) (hA : 0 < A) :
    ∃ b : ContDiffBump (0 : V), ∃ d > (0 : ℝ), ∃ Ψ : Fin 3 → 𝓢(V, C³),
      (∀ i y, Ψ i y = complexAffineVelocity (complexPacketRealVelocity (Ψ i y))) ∧
      (∀ i ξ, (∑ k : Fin 3, (ξ k : ℂ) * (𝓕 (Ψ i) : 𝓢(V, C³)) ξ k) = 0) ∧
      ∀ {w : Space → Space}, SmoothPeriodicSolenoidal w →
      ∀ S : Finset WaveVector, (∀ k, -k ∈ S ↔ k ∈ S) →
      ∀ {a : ℝ}, 0 < a → (∀ k ∈ S, frequencyMagnitude k ≤ 4 * a) →
      let v := periodicTerminalAnnularVelocity S w
      (∀ x, ‖v x‖ ≤ A * a) → ∀ center : Space, c * a ≤ ‖v center‖ →
      ∀ U : Packet, (∀ᵐ y ∂vol, U y =
        complexAffineVelocity (b y • (a⁻¹ • v (center + a⁻¹ • chart y)))) →
      ∃ i : Fin 3, d ≤ |(⟪U, (Ψ i).toLp 2 vol⟫_ℂ).re| := by
  classical
  obtain ⟨b, d, hd, hAverage⟩ := exists_periodicTerminalAnnular_signedPointAverage hc hA
  choose Ψ hReal hPlateau hTransverse using
    exists_realSchwartz_transverse_detector_plateau (b.rIn_pos.trans b.rIn_lt_rOut)
  refine ⟨b, d, hd, Ψ, hReal, hTransverse, ?_⟩
  intro w hw S hSym a ha hModes v hsup center hpoint U hU
  let pos (y : V) := center + a⁻¹ • chart y
  obtain ⟨i, hi⟩ := hAverage hw S hSym ha hModes hsup center hpoint
  let g (y : V) := b y * (a⁻¹ * v (pos y) i)
  let φ := (Ψ i).toLp 2 vol
  have hRead : (⟪U, φ⟫_ℂ).re = ∫ y : V, g y := by
    calc
      _ = (∫ y : V, ⟪U y, φ y⟫_ℂ).re := congrArg Complex.re (L2.inner_def U φ)
      _ = ∫ y : V, (⟪U y, φ y⟫_ℂ).re := (integral_re (𝕜 := ℂ) (L2.integrable_inner U φ)).symm
      _ = _ := ?_
    apply integral_congr_ae
    filter_upwards [hU, (Ψ i).coeFn_toLp 2 vol] with y hy hφ
    change φ y = Ψ i y at hφ
    rw [hy, hφ]
    by_cases hby : b y = 0
    · rw [hby, zero_smul, show complexAffineVelocity (0 : Space) = 0 from map_zero complexAffineVelocityCLM]
      simp [g, hby]
    have hSupport : y ∈ Function.support (b : V → ℝ) := hby
    rw [b.support_eq] at hSupport
    rw [hPlateau i y (Metric.ball_subset_closedBall hSupport), re_inner_complexAffineVelocity]
    simp [dotVelocity, basis, g, pos, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  exact ⟨i, hRead.symm ▸ hi⟩

#print axioms exists_periodicTerminalAnnular_signedPointAverage
#print axioms exists_periodicTerminalAnnular_signedPointRead
#print axioms exists_periodicTerminalAnnular_transversePointRead

end NavierStokes
