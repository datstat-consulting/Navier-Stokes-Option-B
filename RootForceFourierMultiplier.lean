import RootForceFourierRestriction
import RootVectorMaskTransport

/-!
# Bounded Fourier projections of root forces

A smooth frequency symbol bounded by one acts on all vector components by the
same multiplier. Its physical Fourier projection commutes with the negative
Bessel coordinate.
-/

open Filter MeasureTheory
open scoped ENNReal FourierTransform

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2

/-- Multiplication of a vector spectrum by a single real symbol. -/
noncomputable def rootVectorFrequencyMultiplier
    (p : V → ℝ) (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1) (u : Packet) : Packet :=
  rootVectorSignalTransport (realL2Multiplier p hp hb) u

theorem coeFn_rootVectorFrequencyMultiplier
    {p : V → ℝ} (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1) (u : Packet) :
    (rootVectorFrequencyMultiplier p hp hb u : V → C³) =ᵐ[vol]
      fun ξ => (p ξ : ℂ) • u ξ := by
  let C := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) vol
  let P := realL2Multiplier (μ := vol) p hp hb
  filter_upwards [ae_vectorL2Coordinates_symm vol (WithLp.toLp 2 (fun i => P (C u i))),
    ae_all_iff.mpr (fun i => coeFn_realL2Multiplier hp hb (C u i)),
    ae_all_iff.mpr (fun i => ae_vectorL2Coordinates vol u i)] with ξ hξ hm hc
  change rootVectorFrequencyMultiplier p hp hb u ξ = _ at hξ
  rw [hξ]
  apply WithLp.ofLp_injective 2
  funext i
  change P (C u i) ξ = (p ξ : ℂ) * (u ξ).ofLp i
  exact (hm i).trans (congrArg ((p ξ : ℂ) * ·) (hc i))

theorem ae_norm_rootVectorFrequencyMultiplier_le
    {p : V → ℝ} (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1) (u : Packet) :
    ∀ᵐ ξ ∂vol, ‖rootVectorFrequencyMultiplier p hp hb u ξ‖ ≤ ‖u ξ‖ := by
  filter_upwards [coeFn_rootVectorFrequencyMultiplier hp hb u] with ξ hξ
  rw [hξ, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hb ξ)

/-- Apply the symbol to the Fourier transform of a physical force. -/
noncomputable def rootFrequencyProjectedForce
    (p : V → ℝ) (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1) (u : Packet) : Packet :=
  𝓕⁻ (rootVectorFrequencyMultiplier p hp hb (𝓕 u))

/-- Applying the symbol before taking the negative Bessel coordinate agrees
    with multiplication of the coordinate by the same symbol. -/
theorem negativeBesselSnapshot_rootFrequencyProjectedForce
    (s : ℝ) (hs : 0 ≤ s) {p : V → ℝ} (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1) (u : Packet) :
    negativeBesselSnapshot s hs (rootFrequencyProjectedForce p hp hb u) =
      rootVectorFrequencyMultiplier p hp hb (negativeBesselSnapshot s hs u) := by
  let v := rootFrequencyProjectedForce p hp hb u
  have hfv : (𝓕 v : Packet) = rootVectorFrequencyMultiplier p hp hb (𝓕 u) :=
    (Lp.fourierTransformₗᵢ V C³).apply_symm_apply _
  change negativeBesselSnapshot s hs v = _
  apply Lp.ext
  filter_upwards [represents_negativeBesselSnapshot s hs v, represents_negativeBesselSnapshot s hs u,
    coeFn_rootVectorFrequencyMultiplier hp hb (𝓕 u),
    coeFn_rootVectorFrequencyMultiplier hp hb (negativeBesselSnapshot s hs u)] with ξ hv hu hm hw
  rw [hfv] at hv
  rw [hv, hm, hw, hu]
  exact smul_comm _ _ _

/-- The projected raw force has a pointwise smaller negative Bessel readout
    in the frequency variable. -/
theorem ae_norm_negativeBesselSnapshot_rootFrequencyProjectedForce_le
    (s : ℝ) (hs : 0 ≤ s) {p : V → ℝ} (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1) (u : Packet) :
    ∀ᵐ ξ ∂vol,
      ‖negativeBesselSnapshot s hs (rootFrequencyProjectedForce p hp hb u) ξ‖ ≤
        ‖negativeBesselSnapshot s hs u ξ‖ := by
  rw [negativeBesselSnapshot_rootFrequencyProjectedForce]
  exact ae_norm_rootVectorFrequencyMultiplier_le hp hb (negativeBesselSnapshot s hs u)

theorem norm_negativeBesselSnapshot_rootFrequencyProjectedForce_le
    (s : ℝ) (hs : 0 ≤ s) {p : V → ℝ} (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1) (u : Packet) :
    ‖negativeBesselSnapshot s hs (rootFrequencyProjectedForce p hp hb u)‖ ≤
      ‖negativeBesselSnapshot s hs u‖ :=
  Lp.norm_le_norm_of_ae_le (ae_norm_negativeBesselSnapshot_rootFrequencyProjectedForce_le s hs hp hb u)

end NavierStokes
