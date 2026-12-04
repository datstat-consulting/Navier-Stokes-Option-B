import LacunaryCompactness
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.Compactness.Lindelof

/-!
# Spatial slices of cylinder fields

Consistent product and sliced `L²` fields form a linear subspace, and Fubini
identifies the norms of the two representations. Hahn–Banach extends each
test on the sliced representation to a test on the product space. In the
separable spatial space, sectionwise integration gives a measurable
representative of the slices.
-/

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

section ProductSlices

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup E]
  {μ : Measure X} {ν : Measure Y}

/-- A time-indexed spatial `L²` field has the same slices as a product field. -/
def RepresentsProductL2 (u : Lp E 2 (μ.prod ν)) (v : Lp (Lp E 2 ν) 2 μ) : Prop :=
  ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, v x y = u (x, y)

theorem RepresentsProductL2.norm_eq [SFinite μ] [SFinite ν]
    {u : Lp E 2 (μ.prod ν)} {v : Lp (Lp E 2 ν) 2 μ} (h : RepresentsProductL2 u v) :
    ‖u‖ = ‖v‖ := by
  have hs := norm_sq_productLp_eq_of_slices (Lp.memLp u) (Lp.memLp v) h
  rw [Lp.toLp_coeFn, Lp.toLp_coeFn] at hs
  simpa only [Real.sqrt_sq (norm_nonneg u), Real.sqrt_sq (norm_nonneg v)] using congrArg Real.sqrt hs

variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] [SFinite ν]

private theorem representsProductL2_zero :
    RepresentsProductL2 (0 : Lp E 2 (μ.prod ν)) (0 : Lp (Lp E 2 ν) 2 μ) := by
  filter_upwards [Lp.coeFn_zero (Lp E 2 ν) 2 μ, Measure.ae_ae_of_ae_prod (Lp.coeFn_zero E 2 (μ.prod ν))]
    with x hx hpx
  filter_upwards [hpx, Lp.coeFn_zero E 2 ν] with y hpy hy
  calc
    (0 : Lp (Lp E 2 ν) 2 μ) x y = 0 := (congrArg (fun w : Lp E 2 ν => w y) hx).trans hy
    _ = (0 : Lp E 2 (μ.prod ν)) (x, y) := hpy.symm

private theorem representsProductL2_add
    {u w : Lp E 2 (μ.prod ν)} {v z : Lp (Lp E 2 ν) 2 μ}
    (hu : RepresentsProductL2 u v) (hw : RepresentsProductL2 w z) :
    RepresentsProductL2 (u + w) (v + z) := by
  filter_upwards [hu, hw, Lp.coeFn_add v z, Measure.ae_ae_of_ae_prod (Lp.coeFn_add u w)]
    with x hux hwx hsum hprod
  filter_upwards [hux, hwx, hprod, Lp.coeFn_add (v x) (z x)] with y huy hwy hpy hsumy
  calc
    (v + z) x y = v x y + z x y := (congrArg (fun q : Lp E 2 ν => q y) hsum).trans hsumy
    _ = u (x, y) + w (x, y) := congrArg₂ (· + ·) huy hwy
    _ = (u + w) (x, y) := hpy.symm

private theorem representsProductL2_smul
    {u : Lp E 2 (μ.prod ν)} {v : Lp (Lp E 2 ν) 2 μ}
    (c : 𝕜) (h : RepresentsProductL2 u v) : RepresentsProductL2 (c • u) (c • v) := by
  filter_upwards [h, Lp.coeFn_smul c v, Measure.ae_ae_of_ae_prod (Lp.coeFn_smul c u)]
    with x hx hsmul hprod
  filter_upwards [hx, hprod, Lp.coeFn_smul c (v x)] with y hy hpy hsmuly
  calc
    (c • v) x y = c • v x y := (congrArg (fun q : Lp E 2 ν => q y) hsmul).trans hsmuly
    _ = c • u (x, y) := congrArg (c • ·) hy
    _ = (c • u) (x, y) := hpy.symm

private def productSliceSubmodule : Submodule 𝕜 (Lp E 2 (μ.prod ν) × Lp (Lp E 2 ν) 2 μ) where
  carrier := {p | RepresentsProductL2 p.1 p.2}
  zero_mem' := representsProductL2_zero
  add_mem' := representsProductL2_add
  smul_mem' c _ hp := representsProductL2_smul c hp

set_option maxHeartbeats 900000 in
/-- Each continuous scalar test of the slices has a continuous product
    test with the same values on every consistent pair. -/
theorem exists_productL2_test_of_slices [SFinite μ]
    (l : Lp (Lp E 2 ν) 2 μ →L[𝕜] 𝕜) :
    ∃ L : Lp E 2 (μ.prod ν) →L[𝕜] 𝕜,
      ∀ u v, RepresentsProductL2 u v → L u = l v := by
  let P := Lp E 2 (μ.prod ν)
  let V := Lp (Lp E 2 ν) 2 μ
  let S : Submodule 𝕜 (P × V) := productSliceSubmodule
  let p : S →ₗ[𝕜] P := (LinearMap.fst 𝕜 P V).comp S.subtype
  let q : S →ₗ[𝕜] V := (LinearMap.snd 𝕜 P V).comp S.subtype
  have hnorm (z : S) : ‖p z‖ = ‖q z‖ := RepresentsProductL2.norm_eq z.property
  have hp : Function.Injective p := by
    intro a b hab
    have hzero : p (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have hqzero : q (a - b) = 0 := norm_eq_zero.mp ((hnorm (a - b)).symm.trans (hzero ▸ norm_zero))
    apply Subtype.ext
    exact Prod.ext hab (sub_eq_zero.mp (by simpa only [map_sub] using hqzero))
  let e := LinearEquiv.ofInjective p hp
  let j : p.range →L[𝕜] V := (q.comp e.symm.toLinearMap).mkContinuous 1 (fun x => by
    change ‖q (e.symm x)‖ ≤ 1 * ‖x.val‖
    rw [one_mul, ← hnorm (e.symm x), LinearEquiv.ofInjective_symm_apply])
  obtain ⟨L, hL, _⟩ := exists_extension_norm_eq p.range (l.comp j)
  refine ⟨L, fun u v huv => ?_⟩
  let z : S := ⟨(u, v), huv⟩
  calc
    L u = L (e z).val := rfl
    _ = l (q (e.symm (e z))) := hL (e z)
    _ = l v := congrArg (fun a : S => l (q a)) (e.symm_apply_apply z)

variable [SFinite μ]

/-- Strong convergence of product fields transfers to their spatial slices. -/
theorem tendsto_slices_of_tendsto_productL2
    {u : ℕ → Lp E 2 (μ.prod ν)} {v : ℕ → Lp (Lp E 2 ν) 2 μ}
    {U : Lp E 2 (μ.prod ν)} {V : Lp (Lp E 2 ν) 2 μ}
    (hu : Tendsto u atTop (𝓝 U)) (hrep : ∀ n, RepresentsProductL2 (u n) (v n))
    (hV : RepresentsProductL2 U V) : Tendsto v atTop (𝓝 V) := by
  have heq (n : ℕ) : dist (v n) V = dist (u n) U := by
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : RepresentsProductL2 (u n - U) (v n - V) := by
      filter_upwards [hrep n, hV, Lp.coeFn_sub (v n) V,
        Measure.ae_ae_of_ae_prod (Lp.coeFn_sub (u n) U)] with x hx hUx hdiff hprod
      filter_upwards [hx, hUx, hprod, Lp.coeFn_sub (v n x) (V x)] with y hyv hyV hpy hdiffy
      calc
        (v n - V) x y = v n x y - V x y := (congrArg (fun q : Lp E 2 ν => q y) hdiff).trans hdiffy
        _ = u n (x, y) - U (x, y) := congrArg₂ (· - ·) hyv hyV
        _ = (u n - U) (x, y) := hpy.symm
    exact hsub.norm_eq.symm
  exact Metric.tendsto_atTop.mpr fun ε hε =>
    let ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu ε hε
    ⟨N, fun n hn => (heq n).trans_lt (hN n hn)⟩

/-- Weak convergence in product `L²` transfers to weak convergence of
    the spatial `L²` slices. -/
theorem weak_tendsto_slices_of_weak_tendsto_productL2
    {u : ℕ → Lp E 2 (μ.prod ν)} {v : ℕ → Lp (Lp E 2 ν) 2 μ}
    {U : Lp E 2 (μ.prod ν)} {V : Lp (Lp E 2 ν) 2 μ}
    (hu : ∀ L : Lp E 2 (μ.prod ν) →L[𝕜] 𝕜, Tendsto (fun n => L (u n)) atTop (𝓝 (L U)))
    (hrep : ∀ n, RepresentsProductL2 (u n) (v n)) (hV : RepresentsProductL2 U V) :
    ∀ l : Lp (Lp E 2 ν) 2 μ →L[𝕜] 𝕜, Tendsto (fun n => l (v n)) atTop (𝓝 (l V)) := by
  intro l
  obtain ⟨L, hL⟩ := exists_productL2_test_of_slices l
  rw [← hL U V hV]
  exact (hu L).congr fun n => hL (u n) (v n) (hrep n)

end ProductSlices

section SliceConstruction

/-- A map into a second-countable metric space is measurable if its distance
    to each fixed point is a measurable real function. -/
theorem measurable_of_measurable_dist {X Y : Type*} [MeasurableSpace X]
    [PseudoMetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : X → Y} (hd : ∀ y : Y, Measurable (fun x => dist (f x) y)) : Measurable f := by
  classical
  apply measurable_of_isOpen
  intro U hU
  have hb (y : U) : ∃ r > 0, Metric.ball (y : Y) r ⊆ U :=
    Metric.isOpen_iff.mp hU y y.property
  choose r hr hsub using hb
  let ball (y : U) := Metric.ball (y : Y) (r y)
  have hcover : U ⊆ ⋃ y : U, ball y := by
    intro y hy
    exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hr ⟨y, hy⟩)⟩
  obtain ⟨S, hS, hcov⟩ := (HereditarilyLindelofSpace.isLindelof U).elim_countable_subcover
    ball (fun _ => Metric.isOpen_ball) hcover
  have hEq : U = ⋃ y ∈ S, ball y :=
    Set.Subset.antisymm hcov (Set.iUnion₂_subset fun y _ => hsub y)
  rw [hEq]
  simp only [Set.preimage_iUnion]
  exact MeasurableSet.biUnion hS fun y _ =>
    measurableSet_lt (hd (y : Y)) measurable_const

set_option maxHeartbeats 1000000 in
/-- Every product `L²` field with a separable spatial `L²` space has
    a Bochner `L²` representative of its spatial slices. -/
theorem exists_productL2_slices {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [TopologicalSpace.SeparableSpace E]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] [IsSeparable ν]
    (u : Lp E 2 (μ.prod ν)) : ∃ v : Lp (Lp E 2 ν) 2 μ, RepresentsProductL2 u v := by
  classical
  let L := Lp E 2 ν
  letI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  letI : SecondCountableTopology L := Lp.SecondCountableTopology
  letI : MeasurableSpace L := borel L
  letI : BorelSpace L := ⟨rfl⟩
  let f := (Lp.aestronglyMeasurable u).mk u
  have hf : StronglyMeasurable f := (Lp.aestronglyMeasurable u).stronglyMeasurable_mk
  have huf : (u : X × Y → E) =ᵐ[μ.prod ν] f := (Lp.aestronglyMeasurable u).ae_eq_mk
  have hsq : Integrable (fun z => ‖f z‖ ^ 2) (μ.prod ν) :=
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)).congr
      (huf.mono fun _ hz => congrArg (fun w : E => ‖w‖ ^ 2) hz)
  let S : Set X := {x | Integrable (fun y => ‖f (x, y)‖ ^ 2) ν}
  have hS : MeasurableSet S :=
    measurableSet_integrable (f := fun x y => ‖f (x, y)‖ ^ 2) (hf.norm.pow 2)
  have hmem (x : X) (hx : x ∈ S) : MemLp (fun y => f (x, y)) 2 ν :=
    (memLp_two_iff_integrable_sq_norm
      (hf.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hx
  let v (x : X) : L := if hx : x ∈ S then (hmem x hx).toLp (fun y => f (x, y)) else 0
  have hvx (x : X) (hx : x ∈ S) : (v x : Y → E) =ᵐ[ν] fun y => f (x, y) := by
    rw [show v x = (hmem x hx).toLp (fun y => f (x, y)) from dif_pos hx]
    exact (hmem x hx).coeFn_toLp
  have hmeas : Measurable v := by
    apply measurable_of_measurable_dist
    intro w
    let w₀ := (Lp.aestronglyMeasurable w).mk w
    have hw : StronglyMeasurable w₀ := (Lp.aestronglyMeasurable w).stronglyMeasurable_mk
    let J (x : X) := ∫ y, ‖f (x, y) - w₀ y‖ ^ 2 ∂ν
    have hsub : StronglyMeasurable (fun z : X × Y => f z - w₀ z.2) :=
      hf.sub (hw.comp_measurable measurable_snd)
    have hdiff : StronglyMeasurable (Function.uncurry fun x y => ‖f (x, y) - w₀ y‖ ^ 2) := by
      change StronglyMeasurable ((fun z : X × Y => ‖f z - w₀ z.2‖) ^ (2 : ℕ))
      exact hsub.norm.pow 2
    have hJ : Measurable J :=
      hdiff.integral_prod_right.measurable
    have heq : (fun x => dist (v x) w) =
        fun x => if x ∈ S then Real.sqrt (J x) else dist 0 w := by
      funext x
      by_cases hx : x ∈ S
      · rw [if_pos hx, dist_eq_norm]
        have hnorm : ‖v x - w‖ ^ 2 = J x := by
          rw [← integral_sq_norm_lp_eq]
          apply integral_congr_ae
          filter_upwards [Lp.coeFn_sub (v x) w, hvx x hx, (Lp.aestronglyMeasurable w).ae_eq_mk]
            with y hsub hvy hwy
          change (v x - w) y = v x y - w y at hsub
          rw [hsub, hvy, hwy]
        rw [← hnorm, Real.sqrt_sq (norm_nonneg _)]
      · rw [if_neg hx, show v x = 0 from dif_neg hx]
    rw [heq]
    exact Measurable.ite hS (Real.continuous_sqrt.measurable.comp hJ) measurable_const
  have hae : ∀ᵐ x ∂μ, (v x : Y → E) =ᵐ[ν] fun y => f (x, y) :=
    hsq.prod_right_ae.mono fun x hx => hvx x hx
  have hnorm : (fun x => ∫ y, ‖f (x, y)‖ ^ 2 ∂ν) =ᵐ[μ] fun x => ‖v x‖ ^ 2 := by
    filter_upwards [hae] with x hx
    rw [← integral_sq_norm_lp_eq]
    exact integral_congr_ae (hx.symm.mono fun _ hy => congrArg (fun q : E => ‖q‖ ^ 2) hy)
  have hv : MemLp v 2 μ :=
    (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).mpr (hsq.integral_prod_left.congr hnorm)
  refine ⟨hv.toLp v, ?_⟩
  filter_upwards [hv.coeFn_toLp, hae, Measure.ae_ae_of_ae_prod huf] with x hv₁ hv₂ hux
  filter_upwards [hv₂, hux] with y hfy huy
  exact ((congrArg (fun q : L => q y) hv₁).trans hfy).trans huy.symm

/-- The Bochner `L²` field of spatial slices of a cylinder field. -/
noncomputable def productL2Slices {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [TopologicalSpace.SeparableSpace E]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] [IsSeparable ν]
    (u : Lp E 2 (μ.prod ν)) : Lp (Lp E 2 ν) 2 μ :=
  (exists_productL2_slices u).choose

theorem represents_productL2Slices {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [TopologicalSpace.SeparableSpace E]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] [IsSeparable ν]
    (u : Lp E 2 (μ.prod ν)) : RepresentsProductL2 u (productL2Slices u) :=
  (exists_productL2_slices u).choose_spec

end SliceConstruction

end NavierStokes
