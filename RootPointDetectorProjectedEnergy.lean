import RootLocalizedDetectorMass

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
local notation "Signal" => Lp ℂ 2 vol
private noncomputable abbrev phaseVolume := (vol).prod vol

private theorem unitPhaseSymbol_bound (ξ : V) : |(fun _ : V => (1 : ℝ)) ξ| ≤ 1 := by simp

private theorem rootFourierBand_unit_eq_self (u : Signal) :
    rootFourierBand (fun _ => 1) measurable_const unitPhaseSymbol_bound u = u := by
  let F := Lp.fourierTransformₗᵢ V ℂ
  apply F.injective
  apply Lp.ext
  filter_upwards [ae_fourier_rootFourierBand measurable_const unitPhaseSymbol_bound u] with ξ hξ
  simpa only [Complex.ofReal_one, one_mul] using hξ

/-- Coherent analysis with a symbol is ordinary coherent analysis of the
    physical vector projection by that same symbol. -/
theorem rootVelocityPacketAnalysis_eq_unweighted_projected
    (p : V → ℝ) (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1)
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1) (u : Packet) :
    rootVelocityPacketAnalysis p hp hb ψ hψ u =
      rootVelocityPacketAnalysis (fun _ => 1) measurable_const unitPhaseSymbol_bound ψ hψ
        (rootFrequencyProjectedForce p hp hb u) := by
  let C := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) vol
  let D := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) phaseVolume
  let P := rootFourierBand p hp hb
  let J := rootFourierBand (fun _ => 1) measurable_const unitPhaseSymbol_bound
  let A := shortTimeFourierIsometry ψ hψ
  let q := rootFrequencyProjectedForce p hp hb u
  have hFourier : (𝓕 q : Packet) = rootVectorFrequencyMultiplier p hp hb (𝓕 u) :=
    (Lp.fourierTransformₗᵢ V C³).apply_symm_apply _
  have hCoord (i : Fin 3) : C q i = P (C u i) := by
    apply (Lp.fourierTransformₗᵢ V ℂ).injective
    apply Lp.ext
    filter_upwards [ae_fourier_vectorL2Coordinates q i, coeFn_rootVectorFrequencyMultiplier hp hb (𝓕 u),
      ae_fourier_rootFourierBand hp hb (C u i), ae_fourier_vectorL2Coordinates u i] with ξ hv hm hP hi
    change (𝓕 (C q i) : Signal) ξ = (𝓕 (P (C u i)) : Signal) ξ
    rw [hv, hFourier, hm, hP, hi]
    rfl
  change D.symm (WithLp.toLp 2 fun i => A (P (C u i))) =
    D.symm (WithLp.toLp 2 fun i => A (J (C q i)))
  apply congrArg D.symm
  apply PiLp.ext
  intro i
  change A (P (C u i)) = A (J (C q i))
  rw [show J (C q i) = C q i from rootFourierBand_unit_eq_self _, hCoord i]

/-- A detector supported on the symbol's plateau reads the physical root
    cutoff and its projected packet with exactly the same sign. -/
theorem inner_rootFrequencyProjectedForce_eq_of_detector_band
    (p : V → ℝ) (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1)
    {K : Set V} (hOne : ∀ ξ ∈ K, p ξ = 1) (u v : Packet) (hv : v ∈ packetFourierBand K) :
    ⟪rootFrequencyProjectedForce p hp hb u, v⟫_ℂ = ⟪u, v⟫_ℂ := by
  let F := Lp.fourierTransformₗᵢ V C³
  let q := rootFrequencyProjectedForce p hp hb u
  rw [← F.inner_map_map q v, ← F.inner_map_map u v]
  change ⟪F q, F v⟫_ℂ = ⟪F u, F v⟫_ℂ
  have hq : F q = rootVectorFrequencyMultiplier p hp hb (F u) := F.apply_symm_apply _
  rw [hq, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  change ∀ᵐ ξ ∂vol, ξ ∉ K → F v ξ = 0 at hv
  filter_upwards [coeFn_rootVectorFrequencyMultiplier hp hb (F u), hv] with ξ hξ hOut
  rw [hξ]
  by_cases h : ξ ∈ K
  · rw [hOne ξ h, Complex.ofReal_one, one_smul]
  · rw [hOut h, inner_zero_right, inner_zero_right]

/-- The upper cap in the common phase-ball estimate need only hold for
    the actual Fourier-projected root velocity. -/
theorem exists_rootVelocityPacketMass_ball_of_finiteDetectors_projected_cap {ι : Type*} [Fintype ι]
    (p : V → ℝ) (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1)
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1)
    {K : Set V} (hK : IsCompact K) (hOne : ∀ ξ ∈ K, p ξ = 1)
    (v : ι → Packet) (hv : ∀ j, v j ∈ packetFourierBand K)
    {d M : ℝ} (hd : 0 < d) (hM : 0 < M) :
    let B := 1 + ∑ j, ‖v j‖
    ∃ n : ℕ, ∀ j u, ‖rootFrequencyProjectedForce p hp hb u‖ ≤ M →
      d ≤ |(⟪u, v j⟫_ℂ).re| →
      (d / B / 2) ^ 2 ≤ ∫ z in Metric.closedBall (0 : V × V) (n + 1 : ℝ),
        ‖rootVelocityPacketAnalysis p hp hb ψ hψ u z‖ ^ 2 ∂phaseVolume := by
  obtain ⟨n, hn⟩ := exists_rootVelocityPacketMass_ball_of_finiteDetectors (fun _ => 1) measurable_const
    unitPhaseSymbol_bound ψ hψ hK (fun _ _ => rfl) v hv hd hM
  refine ⟨n, fun j u hu hRead => ?_⟩
  rw [rootVelocityPacketAnalysis_eq_unweighted_projected p hp hb ψ hψ u]
  apply hn j (rootFrequencyProjectedForce p hp hb u) hu
  rwa [inner_rootFrequencyProjectedForce_eq_of_detector_band p hp hb hOne u (v j) (hv j)]

#print axioms rootVelocityPacketAnalysis_eq_unweighted_projected
#print axioms inner_rootFrequencyProjectedForce_eq_of_detector_band
#print axioms exists_rootVelocityPacketMass_ball_of_finiteDetectors_projected_cap

end NavierStokes
