import RootChannelEnergy
import AntiWickSpatialDerivative

open Filter MeasureTheory
open scoped ENNReal SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Signal" => Lp ℂ 2 vol
local notation "Phase" => PhaseL2 V
private noncomputable abbrev phaseVolume := (volume : Measure V).prod (volume : Measure V)

local instance : IsScalarTower ℝ ℂ Signal := IsScalarTower.restrictScalars ℝ ℂ Signal
local instance : IsScalarTower ℝ ℂ (Lp ℂ 2 phaseVolume) := IsScalarTower.restrictScalars ℝ ℂ _

set_option maxHeartbeats 1300000 in
/-- Differentiating a banded moving mask gives the derivative of the
    input and the anti-Wick operator of the time derivative of the symbol. -/
theorem hasDerivAt_rootBandedChannel
    (p : V → ℝ) (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1)
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ x : V, ‖ψ x‖ₑ ^ (2 : ℕ)) = 1)
    {τ K : ℝ} {a : ℝ → V × V → ℝ} {a' : V × V → ℝ} (hK : 0 < K)
    (ha : ∀ t, Measurable (a t)) (hab : ∀ t z, |a t z| ≤ 1)
    (ha' : Measurable a') (hbound : ∀ z, |a' z| ≤ K)
    (hTaylor : ∀ ε > (0 : ℝ), ∀ᶠ t in 𝓝 τ, ∀ z, |a t z - a τ z - (t - τ) * a' z| ≤ ε * |t - τ|)
    {u : ℝ → Signal} {u' : Signal} (hu : HasDerivAt u u' τ) :
    let B := rootFourierBand p hp hb
    let Q (t : ℝ) := shortTimeAntiWick ψ hψ (a t) (ha t) (hab t)
    let Q' := boundedShortTimeAntiWick ψ hψ a' ha' hK hbound
    HasDerivAt (fun t => B (Q t (B (u t))))
      (B (Q τ (B u')) + B (Q' (B (u τ)))) τ := by
  intro B Q Q'
  let W : Signal →L[ℂ] Phase := (shortTimeFourierIsometry ψ hψ).toContinuousLinearMap
  let A : Signal →L[ℝ] Phase := (W.comp B).restrictScalars ℝ
  let Z : Phase →L[ℝ] Signal := (B.comp W.adjoint).restrictScalars ℝ
  let M (t : ℝ) : Phase →L[ℝ] Phase :=
    (realL2Multiplier (μ := phaseVolume) (a t) (ha t) (hab t)).restrictScalars ℝ
  let M' : Phase →L[ℝ] Phase :=
    (boundedRealL2Multiplier (μ := phaseVolume) a' ha' hK hbound).restrictScalars ℝ
  have hM : HasDerivAt M M' τ := by
    have hm := hasDerivAt_boundedRealL2Multiplier (μ := phaseVolume) zero_lt_one hK ha ha' hab hbound hTaylor
    simp only [boundedRealL2Multiplier_one] at hm
    exact hm
  have hA : HasDerivAt (fun t => A (u t)) (A u') τ := A.hasFDerivAt.comp_hasDerivAt τ hu
  have hdiff : HasDerivAt (fun t => Z (M t (A (u t))))
      (Z (M' (A (u τ)) + M τ (A u'))) τ := Z.hasFDerivAt.comp_hasDerivAt τ (hM.clm_apply hA)
  change HasDerivAt (fun t => Z (M t (A (u t)))) (Z (M τ (A u')) + Z (M' (A (u τ)))) τ
  rw [add_comm, ← map_add]
  exact hdiff

/-- The finite root channel has a signed activation term formed from
    the derivative symbols of its actual shells. -/
theorem hasDerivAt_finiteRootChannel_moving_mask
    {ι : Type*} (S : Finset ι)
    (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ x : V, ‖ψ j x‖ₑ ^ (2 : ℕ)) = 1)
    {τ : ℝ} {K : ι → ℝ} {a : ℝ → ι → V × V → ℝ} {a' : ι → V × V → ℝ}
    (hK : ∀ j, 0 < K j) (ha : ∀ t j, Measurable (a t j)) (hab : ∀ t j z, |a t j z| ≤ 1)
    (ha' : ∀ j, Measurable (a' j)) (hbound : ∀ j z, |a' j z| ≤ K j)
    (hTaylor : ∀ j ∈ S, ∀ ε > (0 : ℝ), ∀ᶠ t in 𝓝 τ,
      ∀ z, |a t j z - a τ j z - (t - τ) * a' j z| ≤ ε * |t - τ|)
    {u : ℝ → Signal} {u' : Signal} (hu : HasDerivAt u u' τ) :
    let B := fun j => rootFourierBand (p j) (hp j) (hb j)
    let Q' := fun j => boundedShortTimeAntiWick (ψ j) (hψ j) (a' j) (ha' j) (hK j) (hbound j)
    HasDerivAt (fun t => finiteRootChannel S p hp hb ψ hψ (a t) (ha t) (hab t) (u t))
      (finiteRootChannel S p hp hb ψ hψ (a τ) (ha τ) (hab τ) u' + ∑ j ∈ S, B j (Q' j (B j (u τ)))) τ := by
  intro B Q'
  unfold finiteRootChannel
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun j hj => hasDerivAt_rootBandedChannel (p j) (hp j) (hb j) (ψ j) (hψ j)
    (hK j) (fun t => ha t j) (fun t => hab t j) (ha' j) (hbound j) (hTaylor j hj) hu

end NavierStokes
