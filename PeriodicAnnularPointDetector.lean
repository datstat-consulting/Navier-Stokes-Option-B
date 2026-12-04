import PeriodicAnnularPointRead
import RootRealAnnularDetectorApproximation
import AffineLerayAdjointRange

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Field" => 𝓢(V, EuclideanSpace ℂ (Fin 3))
local notation "Packet" => AffinePacketVectorL2
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4400000 in
/-- A critical point selects one of a fixed finite family of real
    solenoidal annular tests of its centered wavelength cutoff. The
    first-hit read survives the affine Leray projection in any frame. -/
theorem exists_periodicTerminalAnnular_bandedPointRead {c A : ℝ} (hc : 0 < c) (hA : 0 < A) :
    ∃ χ : V → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ y, |χ y| ≤ 1) ∧
    ∃ ρ > (0 : ℝ), ∃ R ≥ ρ, ∃ Ψ : Fin 3 → Field, ∃ d > (0 : ℝ), ∃ M > (0 : ℝ),
      let K : Set V := {ξ | ρ ≤ ‖ξ‖} ∩ Metric.closedBall 0 R
      IsCompact K ∧
      (∀ i, (∀ y, Ψ i y = complexAffineVelocity (complexPacketRealVelocity (Ψ i y))) ∧
        (∀ ξ ∉ K, (𝓕 (Ψ i) : Field) ξ = 0) ∧ (Ψ i).toLp 2 vol ∈ annularEuclideanSolenoidalBand K) ∧
      ∀ {w : Space → Space}, SmoothPeriodicSolenoidal w →
      ∀ S : Finset WaveVector, (∀ k, -k ∈ S ↔ k ∈ S) →
      ∀ {a : ℝ}, 0 < a → (∀ k ∈ S, frequencyMagnitude k ≤ 4 * a) →
      let v := periodicTerminalAnnularVelocity S w
      (∀ x, ‖v x‖ ≤ A * a) → ∀ center : Space, c * a ≤ ‖v center‖ →
      ∃ U : Packet, (∀ᵐ y ∂vol, U y =
        complexAffineVelocity (χ y • (a⁻¹ • v (center + a⁻¹ • chart y)))) ∧
        ‖U‖ ≤ M ∧ ∃ i : Fin 3, d ≤ |(⟪U, (Ψ i).toLp 2 vol⟫_ℂ).re| ∧
          ∀ D : EuclideanSpace ℂ (Fin 3) ≃L[ℂ] EuclideanSpace ℂ (Fin 3),
            d ≤ |⟪affinePhysicalLeray D U, (Ψ i).toLp 2 vol⟫_ℝ| := by
  obtain ⟨χ, d₀, hd₀, Φ, hΦ, hTransverse, hRead⟩ := exists_periodicTerminalAnnular_transversePointRead hc hA
  let B := Metric.ball (0 : V) χ.rOut
  let C := ‖complexAffineVelocityCLM‖ * A
  let vB := (vol B).toReal
  let M := 1 + Real.sqrt (vB * C ^ 2)
  have hM : 0 < M := by dsimp only [M]; positivity
  have hχzero (y : V) (hy : y ∉ B) : χ y = 0 := by
    by_contra hn
    have hs : y ∈ Function.support (χ : V → ℝ) := hn
    rw [χ.support_eq] at hs
    exact hy hs
  obtain ⟨ρ, hρ, R, hR, Ψ, hK, hΨ⟩ :=
    exists_realSchwartz_annularDetector_approximants_preserving_solenoidal Φ hΦ (div_pos (half_pos hd₀) hM)
  have hSolenoidal (i : Fin 3) := (hΨ i).2.2.2.2.2 (hTransverse i)
  refine ⟨χ, χ.contDiff, χ.hasCompactSupport, fun y => (abs_of_nonneg χ.nonneg).trans_le χ.le_one,
    ρ, hρ, R, hR, Ψ, d₀ / 2, half_pos hd₀, M, hM, hK, fun i => ⟨(hΨ i).1, (hΨ i).2.1,
      mem_annularEuclideanSolenoidalBand.mpr ⟨(hΨ i).2.2.1, hSolenoidal i⟩⟩, ?_⟩
  intro w hw S hSym a ha hModes v hsup center hpoint
  let pos (y : V) := center + a⁻¹ • chart y
  let field (y : V) := complexAffineVelocityCLM (χ y • (a⁻¹ • v (pos y)))
  have hpos : Continuous pos := continuous_const.add (chart.continuous.const_smul _)
  have hfield : Continuous field := complexAffineVelocityCLM.continuous.comp
    (χ.continuous.smul (((smooth_periodicTerminalAnnularVelocity S w).continuous.comp hpos).const_smul _))
  have hcompact : HasCompactSupport field := by
    apply χ.hasCompactSupport.mono'
    intro y hy
    by_contra hn
    apply hy
    change complexAffineVelocityCLM (χ y • (a⁻¹ • v (pos y))) = 0
    rw [image_eq_zero_of_notMem_tsupport hn, zero_smul, map_zero]
  have hMem := hfield.memLp_of_hasCompactSupport (p := 2) (μ := vol) hcompact
  let U : Packet := hMem.toLp field
  have hU : ∀ᵐ y ∂vol, U y = field y := hMem.coeFn_toLp
  refine ⟨U, hU, ?_⟩
  have hField (y : V) : ‖field y‖ ≤ C := by
    dsimp only [field, C]
    refine (complexAffineVelocityCLM.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [norm_smul, Real.norm_of_nonneg χ.nonneg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
    calc
      _ ≤ 1 * (a⁻¹ * (A * a)) :=
        mul_le_mul χ.le_one (mul_le_mul_of_nonneg_left (hsup _) (inv_nonneg.mpr ha.le))
          (by positivity) zero_le_one
      _ = A := by field_simp
  letI : IsFiniteMeasure ((vol).restrict B) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hInt : Integrable (fun y => ‖U y‖ ^ 2) vol :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable U)).mp (Lp.memLp U)
  have hBound : ∀ᵐ y ∂vol, ‖U y‖ ^ 2 ≤ B.indicator (fun _ => C ^ 2) y := by
    filter_upwards [hU] with y hy
    rw [hy]
    by_cases hyB : y ∈ B
    · rw [indicator_of_mem hyB]
      exact pow_le_pow_left₀ (norm_nonneg _) (hField y) 2
    · rw [indicator_of_notMem hyB]
      dsimp only [field]
      rw [hχzero y hyB, zero_smul, map_zero, norm_zero]
      norm_num
  have hConst : Integrable (fun _ : V => C ^ 2) ((vol).restrict B) := integrable_const _
  have hSq : ‖U‖ ^ 2 ≤ vB * C ^ 2 := by
    rw [← integral_sq_norm_lp_eq U]
    calc
      _ ≤ ∫ y : V, B.indicator (fun _ => C ^ 2) y :=
        integral_mono_ae hInt ((integrable_indicator_iff measurableSet_ball).2 hConst) hBound
      _ = _ := by rw [integral_indicator measurableSet_ball, setIntegral_const]; rfl
  have hNorm : ‖U‖ ≤ M := by
    have hN := (Real.le_sqrt (norm_nonneg U) (show 0 ≤ vB * C ^ 2 by positivity)).mpr hSq
    dsimp only [M]
    linarith only [hN]
  obtain ⟨i, hi⟩ := hRead hw S hSym ha hModes hsup center hpoint U hU
  have hErr := abs_re_inner_sub_le_packetApproximation U ((Φ i).toLp 2 vol) ((Ψ i).toLp 2 vol)
  have hClose := (hΨ i).2.2.2.2.1
  have hError : |(⟪U, (Ψ i).toLp 2 vol⟫_ℂ).re - (⟪U, (Φ i).toLp 2 vol⟫_ℂ).re| < d₀ / 2 := by
    refine hErr.trans_lt ((mul_le_mul_of_nonneg_right hNorm (norm_nonneg _)).trans_lt ?_)
    calc
      _ < M * (d₀ / 2 / M) := mul_lt_mul_of_pos_left hClose hM
      _ = _ := by field_simp
  have hAbs := abs_abs_sub_abs_le_abs_sub (⟪U, (Φ i).toLp 2 vol⟫_ℂ).re (⟪U, (Ψ i).toLp 2 vol⟫_ℂ).re
  rw [abs_sub_comm (⟪U, (Φ i).toLp 2 vol⟫_ℂ).re] at hAbs
  have hBandRead : d₀ / 2 ≤ |(⟪U, (Ψ i).toLp 2 vol⟫_ℂ).re| := by
    linarith only [hi, (le_abs_self _).trans hAbs, hError]
  refine ⟨hNorm, i, hBandRead, fun D => ?_⟩
  have hAdj := affinePhysicalLeray_adjoint_eq_self_of_euclidean D ((Ψ i).toLp 2 vol) (hSolenoidal i)
  have hPair : ⟪U, (affinePhysicalLeray D).adjoint ((Ψ i).toLp 2 vol)⟫_ℝ =
      ⟪affinePhysicalLeray D U, (Ψ i).toLp 2 vol⟫_ℝ :=
    ContinuousLinearMap.adjoint_inner_right (affinePhysicalLeray D) U ((Ψ i).toLp 2 vol)
  rw [hAdj] at hPair
  rw [← hPair]
  exact hBandRead

#print axioms exists_periodicTerminalAnnular_bandedPointRead

end NavierStokes
