import RootChannelMovingDerivative
import RootChannelVelocity

open Filter MeasureTheory
open scoped ENNReal SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Signal" => Lp ℂ 2 vol
local notation "Packet" => AffinePacketVectorL2

local instance : IsScalarTower ℝ ℂ Signal := IsScalarTower.restrictScalars ℝ ℂ Signal
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet

/-- The actual three-component finite mask differentiates with the same
    activation term in each component. -/
theorem hasDerivAt_finiteRootVelocity_moving_mask
    {ι : Type*} (S : Finset ι)
    (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ x : V, ‖ψ j x‖ₑ ^ (2 : ℕ)) = 1)
    {τ : ℝ} {K : ι → ℝ} {a : ℝ → ι → V × V → ℝ} {a' : ι → V × V → ℝ}
    (hK : ∀ j, 0 < K j) (ha : ∀ t j, Measurable (a t j)) (hab : ∀ t j z, |a t j z| ≤ 1)
    (ha' : ∀ j, Measurable (a' j)) (hbound : ∀ j z, |a' j z| ≤ K j)
    (hTaylor : ∀ j ∈ S, ∀ ε > (0 : ℝ), ∀ᶠ t in 𝓝 τ,
      ∀ z, |a t j z - a τ j z - (t - τ) * a' j z| ≤ ε * |t - τ|)
    {u : ℝ → Packet} {u' : Packet} (hu : HasDerivAt u u' τ) :
    let C := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) vol
    let B := fun j => rootFourierBand (p j) (hp j) (hb j)
    let Q' := fun j => boundedShortTimeAntiWick (ψ j) (hψ j) (a' j) (ha' j) (hK j) (hbound j)
    let activation := C.symm (WithLp.toLp 2 fun i => ∑ j ∈ S, B j (Q' j (B j (C (u τ) i))))
    HasDerivAt (fun t => finiteRootVelocity S p hp hb ψ hψ (a t) (ha t) (hab t) (u t))
      (finiteRootVelocity S p hp hb ψ hψ (a τ) (ha τ) (hab τ) u' + activation) τ := by
  intro C B Q' activation
  let T₀ := C.toContinuousLinearEquiv.trans (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 => Signal))
  let T : Packet →L[ℝ] (Fin 3 → Signal) := T₀.toContinuousLinearMap.restrictScalars ℝ
  let Z : (Fin 3 → Signal) →L[ℝ] Packet := T₀.symm.toContinuousLinearMap.restrictScalars ℝ
  let f (t : ℝ) (i : Fin 3) := finiteRootChannel S p hp hb ψ hψ (a t) (ha t) (hab t) (T (u t) i)
  let g (i : Fin 3) := finiteRootChannel S p hp hb ψ hψ (a τ) (ha τ) (hab τ) (T u' i)
  let d (i : Fin 3) := ∑ j ∈ S, B j (Q' j (B j (T (u τ) i)))
  have h (i : Fin 3) : HasDerivAt (fun t => T (u t) i) (T u' i) τ := by
    let U : Packet →L[ℝ] Signal := (ContinuousLinearMap.proj i).comp T
    exact U.hasFDerivAt.comp_hasDerivAt τ hu
  have hf : HasDerivAt f (g + d) τ := hasDerivAt_pi.mpr fun i =>
    hasDerivAt_finiteRootChannel_moving_mask S p hp hb ψ hψ hK ha hab ha' hbound hTaylor (h i)
  change HasDerivAt (fun t => Z (f t)) (Z g + Z d) τ
  rw [← map_add]
  exact Z.hasFDerivAt.comp_hasDerivAt τ hf

end NavierStokes
