import RootChannelMomentOperator
import RootChannelMovingMaskMeasurability

open Filter MeasureTheory Set
open scoped ContDiff ENNReal SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Signal" => Lp ℂ 2 vol
private noncomputable abbrev phaseVol := (vol).prod vol

/-- For a jointly measurable mask, the bounded phase moment readout is
almost-everywhere strongly measurable and represents the physical moment on
each slice with compact phase support. -/
theorem exists_aestronglyMeasurable_rootChannelSpatialGradientMoment_of_joint_mask
    {T : Type*} [MeasurableSpace T] {μ : Measure T}
    (p : V → ℝ) (hp : ContDiff ℝ ∞ p) (hpc : HasCompactSupport p) (hb : ∀ ξ, |p ξ| ≤ 1)
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ x : V, ‖ψ x‖ₑ ^ (2 : ℕ)) = 1)
    {K : Set (V × V)} (hK : IsCompact K) (b d : V)
    (a : T → V × V → ℝ) (hjoint : Measurable (Function.uncurry a))
    (ha : ∀ t, Measurable (a t)) (hab : ∀ t z, |a t z| ≤ 1)
    (haK : ∀ᵐ t ∂μ, ∀ᵐ z ∂phaseVol, z ∉ K → a t z = 0)
    (f : T → Signal) (hf : AEStronglyMeasurable f μ) :
    ∃ C ≥ (0 : ℝ), ∃ Z : T → Signal,
      AEStronglyMeasurable Z μ ∧ (∀ t, ‖Z t‖ ≤ C * ‖d‖ * ‖f t‖) ∧
      ∀ᵐ t ∂μ, ∃ w : 𝓢(V, ℂ), w.toLp 2 vol =
        rootFourierBand p hp.continuous.measurable hb (shortTimeAntiWick ψ hψ (a t) (ha t) (hab t) (f t)) ∧
        Z t = (rootChannelSpatialGradientMoment b d w).toLp 2 vol := by
  obtain ⟨C, hC, M, hNorm, hRep⟩ := exists_rootChannelPhaseGradientMomentOperator p hp hpc hb ψ hψ hK b
  letI : MeasurableSpace.CountablyGenerated (V × V) := BorelSpace.countablyGenerated
  letI : IsSeparable phaseVol := isSeparable_of_sigmaFinite phaseVol
  let A := shortTimeFourierIsometry ψ hψ
  let c (t : T) := realL2Multiplier (a t) (ha t) (hab t) (A (f t))
  let c₀ (t : T) := realL2Multiplier (a t) (ha t) (hab t) (A (hf.mk f t))
  have hc₀ : StronglyMeasurable c₀ := stronglyMeasurable_realL2Multiplier_apply_of_joint_mask
    (ν := phaseVol) a hjoint ha hab (A.continuous.comp_stronglyMeasurable hf.stronglyMeasurable_mk)
  have hc : AEStronglyMeasurable c μ := hc₀.aestronglyMeasurable.congr <| hf.ae_eq_mk.symm.mono fun t ht => by
    dsimp only [c₀, c]
    rw [ht]
  let Z (t : T) := M d (c t)
  refine ⟨C, hC, Z, (M d).continuous.comp_aestronglyMeasurable hc, fun t => ?_, ?_⟩
  · have hct : ‖c t‖ ≤ ‖f t‖ :=
      (norm_realL2Multiplier_apply_le (ha t) (hab t) (A (f t))).trans_eq (A.norm_map (f t))
    exact (hNorm d (c t)).trans (mul_le_mul_of_nonneg_left hct (mul_nonneg hC (norm_nonneg d)))
  · filter_upwards [haK] with t ht
    obtain ⟨w, hw, hMoment⟩ := hRep (a t) (ha t) (hab t) ht (f t)
    exact ⟨w, hw, hMoment d⟩

end NavierStokes
