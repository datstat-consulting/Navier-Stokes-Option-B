import RootRealAnnularDetectorApproximation
import RootForceFourierMultiplier

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
local notation "Field" => 𝓢(V, C³)

private theorem inner_cutoff_eq_inner_cutoffDetector
    (χ η : V → ℝ) (hPlateau : ∀ y, χ y ≠ 0 → η y = 1)
    (v : V → C³) (small wide : Packet) (φ θ : Field)
    (hsmall : ∀ᵐ y ∂vol, small y = (χ y : ℂ) • v y)
    (hwide : ∀ᵐ y ∂vol, wide y = (η y : ℂ) • v y)
    (hθ : ∀ y, θ y = (χ y : ℂ) • φ y) :
    ⟪small, φ.toLp 2 vol⟫_ℂ = ⟪wide, θ.toLp 2 vol⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hsmall, hwide, φ.coeFn_toLp 2 vol, θ.coeFn_toLp 2 vol] with y hs hw hφ hθLp
  rw [hs, hw, hφ, hθLp, hθ, inner_smul_left, inner_smul_right, inner_smul_left]
  by_cases hy : χ y = 0
  · rw [hy, Complex.ofReal_zero, map_zero, zero_mul, zero_mul]
  · rw [hPlateau y hy, Complex.ofReal_one, map_one, one_mul, Complex.conj_ofReal]

/-- The small cutoff at a signed point hit can be moved onto each of the
    fixed detector profiles. The same read then applies to the wider cutoff
    of that velocity, after one uniform annular approximation. -/
theorem exists_annularRootDetector_of_rematched_cutoff {ι : Type*} [Finite ι]
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hCompact : HasCompactSupport χ)
    (φ : ι → Field) (hφ : ∀ i y, φ i y = complexAffineVelocity (complexPacketRealVelocity (φ i y)))
    {charge cap : ℝ} (hcharge : 0 < charge) (hcap : 0 < cap) :
    ∃ r > (0 : ℝ), ∃ R ≥ r, ∃ ψ : ι → Field,
      let K : Set V := {ξ | r ≤ ‖ξ‖} ∩ Metric.closedBall 0 R
      IsCompact K ∧
      (∀ i, (∀ y, ψ i y = complexAffineVelocity (complexPacketRealVelocity (ψ i y))) ∧
        (ψ i).toLp 2 vol ∈ packetFourierBand K) ∧
      ∀ (η : V → ℝ), (∀ y, χ y ≠ 0 → η y = 1) →
      ∀ (v : V → C³) (small wide : Packet),
        (∀ᵐ y ∂vol, small y = (χ y : ℂ) • v y) →
        (∀ᵐ y ∂vol, wide y = (η y : ℂ) • v y) → ‖wide‖ ≤ cap →
      ∀ i, charge ≤ |(⟪small, (φ i).toLp 2 vol⟫_ℂ).re| →
        charge / 2 ≤ |(⟪wide, (ψ i).toLp 2 vol⟫_ℂ).re| := by
  let a (i : ι) (y : V) := χ y • φ i y
  have hCont (i : ι) : ContDiff ℝ ∞ (a i) :=
    hχ.smul ((φ i).smooth ⊤)
  have hSupport (i : ι) : HasCompactSupport (a i) := by
    apply hCompact.mono'
    intro y hy
    by_contra hy'
    apply hy
    apply PiLp.ext
    intro j
    change χ y • φ i y j = (0 : ℂ)
    rw [Complex.real_smul, image_eq_zero_of_notMem_tsupport hy', Complex.ofReal_zero, zero_mul]
  let θ (i : ι) : Field := (hSupport i).toSchwartzMap (hCont i)
  have hθ (i : ι) (y : V) : θ i y = (χ y : ℂ) • φ i y := by
    apply PiLp.ext
    intro j
    change χ y • φ i y j = (χ y : ℂ) * φ i y j
    exact Complex.real_smul
  have hReal (i : ι) (y : V) : θ i y = complexAffineVelocity (complexPacketRealVelocity (θ i y)) := by
    rw [hθ]
    apply PiLp.ext
    intro j
    change (χ y : ℂ) * φ i y j = (((χ y : ℂ) * φ i y j).re : ℂ)
    have hr : φ i y j = ((φ i y j).re : ℂ) := congrArg (fun z : C³ => z j) (hφ i y)
    rw [show (((χ y : ℂ) * φ i y j).re : ℂ) = (χ y : ℂ) * ((φ i y j).re : ℂ) by
      rw [Complex.re_ofReal_mul, Complex.ofReal_mul], ← hr]
  obtain ⟨r, hr, R, hR, ψ, hK, hψ⟩ :=
    exists_realSchwartz_annularDetector_approximants θ hReal (div_pos (half_pos hcharge) hcap)
  refine ⟨r, hr, R, hR, ψ, hK, fun i => ⟨(hψ i).1, (hψ i).2.2.1⟩, ?_⟩
  intro η hPlateau v small wide hsmall hwide hNorm i hRead
  have hExact := inner_cutoff_eq_inner_cutoffDetector χ η hPlateau v small wide (φ i) (θ i)
    hsmall hwide (hθ i)
  have hArch : charge ≤ |(⟪wide, (θ i).toLp 2 vol⟫_ℂ).re| := by
    rwa [← hExact]
  have hClose : ‖(ψ i).toLp 2 vol - (θ i).toLp 2 vol‖ < charge / 2 / cap := (hψ i).2.2.2.2
  have hError := abs_re_inner_sub_le_packetApproximation wide ((θ i).toLp 2 vol) ((ψ i).toLp 2 vol)
  have hDebit : |(⟪wide, (ψ i).toLp 2 vol⟫_ℂ).re - (⟪wide, (θ i).toLp 2 vol⟫_ℂ).re| < charge / 2 :=
    hError.trans_lt <| (mul_le_mul_of_nonneg_right hNorm (norm_nonneg _)).trans_lt <| calc
      _ < cap * (charge / 2 / cap) := mul_lt_mul_of_pos_left hClose hcap
      _ = _ := by field_simp
  have hTriangle := abs_abs_sub_abs_le_abs_sub (⟪wide, (θ i).toLp 2 vol⟫_ℂ).re
    (⟪wide, (ψ i).toLp 2 vol⟫_ℂ).re
  rw [abs_sub_comm (⟪wide, (θ i).toLp 2 vol⟫_ℂ).re] at hTriangle
  linarith only [hArch, (le_abs_self _).trans hTriangle, hDebit]

#print axioms exists_annularRootDetector_of_rematched_cutoff

/-- For a detector supported where the root symbol equals one, only the
    Fourier error seen by that symbol can change its signed pairing. -/
theorem abs_re_inner_rootDetector_sub_le_fourierLeakage
    (p : V → ℝ) (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1)
    {K : Set V} (hOne : ∀ ξ ∈ K, p ξ = 1) (full selected v : Packet)
    (hv : v ∈ packetFourierBand K) :
    |(⟪full, v⟫_ℂ).re - (⟪selected, v⟫_ℂ).re| ≤
      Real.sqrt (∫ ξ : V, ‖(p ξ : ℂ) • (𝓕 (full - selected) : Packet) ξ‖ ^ 2 ∂vol) * ‖v‖ := by
  let F := Lp.fourierTransformₗᵢ V C³
  let x : Packet := F (full - selected)
  let z : Packet := F v
  let P := rootVectorFrequencyMultiplier p hp hb x
  have hPair : ⟪x, z⟫_ℂ = ⟪P, z⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    change ∀ᵐ ξ ∂vol, ξ ∉ K → z ξ = 0 at hv
    filter_upwards [coeFn_rootVectorFrequencyMultiplier hp hb x, hv] with ξ hP hOut
    rw [show P ξ = (p ξ : ℂ) • x ξ from hP]
    by_cases hξ : ξ ∈ K
    · rw [hOne ξ hξ, Complex.ofReal_one, one_smul]
    · rw [hOut hξ, inner_zero_right, inner_zero_right]
  have hNorm : ‖P‖ = Real.sqrt (∫ ξ : V, ‖(p ξ : ℂ) • x ξ‖ ^ 2 ∂vol) := by
    rw [← Real.sqrt_sq (norm_nonneg P), ← integral_sq_norm_lp_eq P]
    congr 1
    apply integral_congr_ae
    filter_upwards [coeFn_rootVectorFrequencyMultiplier hp hb x] with ξ hξ
    rw [show P ξ = _ from hξ]
  rw [← Complex.sub_re, ← inner_sub_left, ← F.inner_map_map (full - selected) v]
  change |(⟪x, z⟫_ℂ).re| ≤ _
  rw [hPair]
  calc
    _ ≤ ‖⟪P, z⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖P‖ * ‖z‖ := norm_inner_le_norm _ _
    _ = _ := by
      rw [hNorm, F.norm_map v]
      rfl

#print axioms abs_re_inner_rootDetector_sub_le_fourierLeakage

end NavierStokes
