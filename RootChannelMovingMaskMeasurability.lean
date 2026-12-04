import RootChannelVelocity
import L2ProductSlices

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap Topology

namespace NavierStokes

set_option maxHeartbeats 850000 in
/-- Joint measurability of a bounded scalar mask gives strong time
    measurability when the mask multiplies an `L²`-valued path. -/
theorem stronglyMeasurable_realL2Multiplier_apply_of_joint_mask
    {T Y : Type*} [MeasurableSpace T] [MeasurableSpace Y]
    {ν : Measure Y} [SFinite ν] [IsSeparable ν]
    (a : T → Y → ℝ) (hjoint : Measurable (Function.uncurry a))
    (ha : ∀ t, Measurable (a t)) (hb : ∀ t y, |a t y| ≤ 1)
    {u : T → Lp ℂ 2 ν} (hu : StronglyMeasurable u) :
    StronglyMeasurable (fun t => realL2Multiplier (a t) (ha t) (hb t) (u t)) := by
  let L := Lp ℂ 2 ν
  letI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  letI : SecondCountableTopology L := Lp.SecondCountableTopology
  letI : MeasurableSpace L := borel L
  letI : BorelSpace L := ⟨rfl⟩
  let F (t : T) : L →L[ℂ] L := realL2Multiplier (a t) (ha t) (hb t)
  have hfix (f : L) : Measurable (fun t => F t f) := by
    apply measurable_of_measurable_dist
    intro g
    let f₀ := (Lp.aestronglyMeasurable f).mk f
    let g₀ := (Lp.aestronglyMeasurable g).mk g
    have hf₀ : Measurable f₀ := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
    have hg₀ : Measurable g₀ := (Lp.aestronglyMeasurable g).stronglyMeasurable_mk.measurable
    let d (z : T × Y) : ℂ := (a z.1 z.2 : ℂ) * f₀ z.2 - g₀ z.2
    have hd : Measurable d := ((Complex.continuous_ofReal.measurable.comp hjoint).mul
      (hf₀.comp measurable_snd)).sub (hg₀.comp measurable_snd)
    let J (t : T) := ∫ y, ‖d (t, y)‖ ^ 2 ∂ν
    have hJ : Measurable J := (hd.stronglyMeasurable.norm.pow 2).integral_prod_right.measurable
    have heq : (fun t => dist (F t f) g) = fun t => Real.sqrt (J t) := by
      funext t
      have hnorm : ‖F t f - g‖ ^ 2 = J t := by
        rw [← integral_sq_norm_lp_eq]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_sub (F t f) g, coeFn_realL2Multiplier (ha t) (hb t) f,
          (Lp.aestronglyMeasurable f).ae_eq_mk, (Lp.aestronglyMeasurable g).ae_eq_mk]
          with y hsub hF hf hg
        change (F t f - g) y = F t f y - g y at hsub
        change F t f y = (a t y : ℂ) * f y at hF
        change f y = f₀ y at hf
        change g y = g₀ y at hg
        change ‖(F t f - g) y‖ ^ 2 = ‖(a t y : ℂ) * f₀ y - g₀ y‖ ^ 2
        rw [hsub, hF, hf, hg]
      rw [dist_eq_norm, ← hnorm, Real.sqrt_sq (norm_nonneg _)]
    rw [heq]
    exact Real.continuous_sqrt.measurable.comp hJ
  have hswap : Measurable (Function.uncurry (fun (f : L) (t : T) => F t f)) :=
    measurable_uncurry_of_continuous_of_measurable (fun t => (F t).continuous) hfix
  have hdouble : Measurable (Function.uncurry (fun (t : T) (f : L) => F t f)) :=
    hswap.comp (measurable_snd.prodMk measurable_fst)
  exact (hdouble.comp (measurable_id.prodMk hu.measurable)).stronglyMeasurable

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Signal" => Lp ℂ 2 vol
private noncomputable abbrev phaseVolume := (volume : Measure V).prod (volume : Measure V)

private theorem stronglyMeasurable_shortTimeAntiWick_apply_of_joint_mask
    {T : Type*} [MeasurableSpace T]
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1)
    (a : T → V × V → ℝ) (hjoint : Measurable (Function.uncurry a))
    (ha : ∀ t, Measurable (a t)) (hb : ∀ t z, |a t z| ≤ 1)
    {u : T → Signal} (hu : StronglyMeasurable u) :
    StronglyMeasurable (fun t => shortTimeAntiWick ψ hψ (a t) (ha t) (hb t) (u t)) := by
  letI : MeasurableSpace.CountablyGenerated (V × V) := BorelSpace.countablyGenerated
  letI : IsSeparable phaseVolume := isSeparable_of_sigmaFinite phaseVolume
  let A := shortTimeFourierIsometry ψ hψ
  have h : StronglyMeasurable (fun t => realL2Multiplier (a t) (ha t) (hb t) (A (u t))) :=
    stronglyMeasurable_realL2Multiplier_apply_of_joint_mask (ν := phaseVolume)
      a hjoint ha hb (A.continuous.comp_stronglyMeasurable hu)
  exact A.toContinuousLinearMap.adjoint.continuous.comp_stronglyMeasurable h

/-- The vector velocity synthesized by a finite root mask is strongly
    measurable in time when the phase masks are jointly measurable. -/
theorem stronglyMeasurable_finiteRootVelocity_of_joint_mask
    {T ι : Type*} [MeasurableSpace T] (I : Finset ι)
    (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hp₁ : ∀ j ξ, |p j ξ| ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (a : T → ι → V × V → ℝ) (hjoint : ∀ j ∈ I, Measurable (fun z : T × (V × V) => a z.1 j z.2))
    (ha : ∀ t j, Measurable (a t j)) (hb : ∀ t j z, |a t j z| ≤ 1)
    {u : T → AffinePacketVectorL2} (hu : StronglyMeasurable u) :
    StronglyMeasurable (fun t => finiteRootVelocity I p hp hp₁ ψ hψ (a t) (ha t) (hb t) (u t)) := by
  let C := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) vol
  let P := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 => Signal)
  let F (t : T) (i : Fin 3) := finiteRootChannel I p hp hp₁ ψ hψ (a t) (ha t) (hb t) (C (u t) i)
  have hcoord (i : Fin 3) : StronglyMeasurable (fun t => C (u t) i) :=
    (((continuous_apply i).comp P.continuous).comp C.continuous).comp_stronglyMeasurable hu
  have hF (i : Fin 3) : StronglyMeasurable (fun t => F t i) := by
    let B (j : ι) := rootFourierBand (p j) (hp j) (hp₁ j)
    let term (j : ι) (t : T) := B j
      (shortTimeAntiWick (ψ j) (hψ j) (a t j) (ha t j) (hb t j) (B j (C (u t) i)))
    have hterm (j : ι) (hj : j ∈ I) : StronglyMeasurable (term j) :=
      (B j).continuous.comp_stronglyMeasurable
        (stronglyMeasurable_shortTimeAntiWick_apply_of_joint_mask (ψ j) (hψ j) (fun t => a t j)
          (hjoint j hj) (fun t => ha t j) (fun t => hb t j)
          ((B j).continuous.comp_stronglyMeasurable (hcoord i)))
    change StronglyMeasurable (fun t => ∑ j ∈ I, term j t)
    have hEq : (fun t => ∑ j ∈ I, term j t) = ∑ j ∈ I, term j :=
      funext fun t => (Finset.sum_apply t I term).symm
    rw [hEq]
    exact Finset.stronglyMeasurable_sum I hterm
  letI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  letI : SecondCountableTopology Signal := Lp.SecondCountableTopology
  letI : MeasurableSpace Signal := borel Signal
  letI : BorelSpace Signal := ⟨rfl⟩
  have hFjoint : Measurable F := measurable_pi_lambda _ fun i => (hF i).measurable
  exact (C.symm.continuous.comp P.symm.continuous).comp_stronglyMeasurable hFjoint.stronglyMeasurable

/-- The finite root-mask synthesis preserves almost-everywhere strong
    measurability of its input velocity. -/
theorem aestronglyMeasurable_finiteRootVelocity_of_joint_mask
    {T ι : Type*} [MeasurableSpace T] {μ : Measure T} (I : Finset ι)
    (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hp₁ : ∀ j ξ, |p j ξ| ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (a : T → ι → V × V → ℝ) (hjoint : ∀ j ∈ I, Measurable (fun z : T × (V × V) => a z.1 j z.2))
    (ha : ∀ t j, Measurable (a t j)) (hb : ∀ t j z, |a t j z| ≤ 1)
    {u : T → AffinePacketVectorL2} (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun t => finiteRootVelocity I p hp hp₁ ψ hψ (a t) (ha t) (hb t) (u t)) μ := by
  have h := stronglyMeasurable_finiteRootVelocity_of_joint_mask I p hp hp₁ ψ hψ a hjoint ha hb
    hu.stronglyMeasurable_mk
  exact h.aestronglyMeasurable.congr (hu.ae_eq_mk.symm.mono fun t ht =>
    congrArg (finiteRootVelocity I p hp hp₁ ψ hψ (a t) (ha t) (hb t)) ht)

end NavierStokes
