import RootChannelVelocity

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Signal" => Lp ℂ 2 vol
private noncomputable abbrev phaseVolume := (volume : Measure V).prod (volume : Measure V)

private theorem shortTimeAntiWick_apply_sub_mask
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1)
    (a b : V × V → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (hb : Measurable b) (hb₁ : ∀ z, |b z| ≤ 1) (hδ : ∀ z, |b z - a z| ≤ 1)
    (u : Signal) :
    shortTimeAntiWick ψ hψ b hb hb₁ u - shortTimeAntiWick ψ hψ a ha ha₁ u =
      shortTimeAntiWick ψ hψ (fun z => b z - a z) (hb.sub ha) hδ u := by
  let F := shortTimeFourierIsometry ψ hψ
  let M := F.toContinuousLinearMap.adjoint
  let x := realL2Multiplier a ha ha₁ (F u)
  let y := realL2Multiplier b hb hb₁ (F u)
  let z := realL2Multiplier (fun z => b z - a z) (hb.sub ha) hδ (F u)
  have hM : y - x = z := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub y x, coeFn_realL2Multiplier ha ha₁ (F u),
      coeFn_realL2Multiplier hb hb₁ (F u), coeFn_realL2Multiplier (hb.sub ha) hδ (F u)]
      with η hsub haη hbη hδ₂
    rw [hsub]
    change y η - x η = z η
    rw [show x η = _ from haη, show y η = _ from hbη, show z η = _ from hδ₂,
      Complex.ofReal_sub, sub_mul]
  change M y - M x = M z
  rw [← map_sub, hM]

private theorem finiteRootChannel_sub_mask {ι : Type*} (S : Finset ι)
    (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hp₁ : ∀ j ξ, |p j ξ| ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (a b : ι → V × V → ℝ) (ha : ∀ j, Measurable (a j)) (ha₁ : ∀ j z, |a j z| ≤ 1)
    (hb : ∀ j, Measurable (b j)) (hb₁ : ∀ j z, |b j z| ≤ 1)
    (hδ : ∀ j z, |b j z - a j z| ≤ 1) (u : Signal) :
    finiteRootChannel S p hp hp₁ ψ hψ b hb hb₁ u -
      finiteRootChannel S p hp hp₁ ψ hψ a ha ha₁ u =
    finiteRootChannel S p hp hp₁ ψ hψ (fun j z => b j z - a j z) (fun j => (hb j).sub (ha j)) hδ u := by
  unfold finiteRootChannel
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← map_sub, shortTimeAntiWick_apply_sub_mask (ψ j) (hψ j) (a j) (b j)
    (ha j) (ha₁ j) (hb j) (hb₁ j) (hδ j)]

/-- A signed change of the multiscale mask acts through the same root
    velocity operator as the original mask. -/
theorem finiteRootVelocity_sub_mask {ι : Type*} (S : Finset ι)
    (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hp₁ : ∀ j ξ, |p j ξ| ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (a b : ι → V × V → ℝ) (ha : ∀ j, Measurable (a j)) (ha₁ : ∀ j z, |a j z| ≤ 1)
    (hb : ∀ j, Measurable (b j)) (hb₁ : ∀ j z, |b j z| ≤ 1)
    (hδ : ∀ j z, |b j z - a j z| ≤ 1) (u : AffinePacketVectorL2) :
    finiteRootVelocity S p hp hp₁ ψ hψ b hb hb₁ u - finiteRootVelocity S p hp hp₁ ψ hψ a ha ha₁ u =
    finiteRootVelocity S p hp hp₁ ψ hψ (fun j z => b j z - a j z) (fun j => (hb j).sub (ha j)) hδ u := by
  unfold finiteRootVelocity
  rw [← map_sub]
  apply congrArg (vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) vol).symm
  apply PiLp.ext
  intro i
  exact finiteRootChannel_sub_mask S p hp hp₁ ψ hψ a b ha ha₁ hb hb₁ hδ
    ((vectorL2Coordinates vol) u i)

/-- For nested masks the increment is controlled by the tube masses that
    cover the added mask, with the existing radial Fourier weight. -/
theorem weighted_fourier_finiteRootVelocity_sub_le_addedTubes
    {ι κ : Type*} [DecidableEq ι]
    (S : Finset ι) (J : Finset κ) (shell : κ → ι) (T : κ → Set (V × V))
    (hT : ∀ i ∈ J, MeasurableSet (T i)) (hS : ∀ i ∈ J, shell i ∈ S)
    (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hp₁ : ∀ j ξ, |p j ξ| ≤ 1)
    (hpartition : ∀ ξ, ∑ j ∈ S, p j ξ ^ 2 ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (a b : ι → V × V → ℝ) (ha : ∀ j, Measurable (a j)) (ha₁ : ∀ j z, |a j z| ≤ 1)
    (hb : ∀ j, Measurable (b j)) (hb₁ : ∀ j z, |b j z| ≤ 1)
    (ha₀ : ∀ j z, 0 ≤ a j z) (hab : ∀ j z, a j z ≤ b j z)
    (hcover : ∀ j ∈ S, ∀ᵐ z ∂phaseVolume,
      b j z - a j z ≤ ∑ i ∈ J.filter (fun i => shell i = j), (T i).indicator (fun _ => (1 : ℝ)) z)
    (u : AffinePacketVectorL2) (w : V → ℝ) (hwm : Measurable w) (hw₀ : ∀ ξ, 0 ≤ w ξ) (d : ι → ℝ)
    (hd : ∀ j ∈ S, 0 ≤ d j) (hs : ∀ j ∈ S, ∀ ξ, p j ξ ≠ 0 → w ξ ≤ d j) :
    let δ := finiteRootVelocity S p hp hp₁ ψ hψ b hb hb₁ u - finiteRootVelocity S p hp hp₁ ψ hψ a ha ha₁ u
    let z (ξ : V) := (w ξ : ℂ) • (𝓕 δ) ξ
    MemLp z 2 vol ∧ (∫ ξ, ‖z ξ‖ ^ 2) ≤
      ∑ i ∈ J, d (shell i) ^ 2 * (∫ η in T i,
        ‖rootVelocityPacketAnalysis (p (shell i)) (hp (shell i)) (hp₁ (shell i)) (ψ (shell i)) (hψ (shell i)) u η‖ ^ 2
          ∂phaseVolume) := by
  have hδ₀ (j : ι) (z : V × V) : 0 ≤ b j z - a j z := sub_nonneg.mpr (hab j z)
  have hδ₁ (j : ι) (z : V × V) : |b j z - a j z| ≤ 1 := by
    rw [abs_of_nonneg (hδ₀ j z)]
    exact (sub_le_self _ (ha₀ j z)).trans ((le_abs_self _).trans (hb₁ j z))
  dsimp only
  rw [finiteRootVelocity_sub_mask S p hp hp₁ ψ hψ a b ha ha₁ hb hb₁ hδ₁ u]
  exact weighted_fourier_finiteRootVelocity_le_tubes S J shell T hT hS p hp hp₁ hpartition ψ hψ
    (fun j z => b j z - a j z) (fun j => (hb j).sub (ha j)) hδ₁ hδ₀ hcover u w hwm hw₀ d hd hs

end NavierStokes
