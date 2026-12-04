import AncientGradient
import L2ProductSlices
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Distributional derivatives in weak cylinder limits

The pairs of spatial fields and their distributional derivatives form a
closed Hilbert subspace. Its orthogonal projection gives a bounded test on
the time-space limit, so the distributional identity holds almost
everywhere in time with all spatial tests on the same full-measure set.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "L²" F:max => Lp F 2 (volume : Measure V)
local notation "Pairs" F:max => WithLp 2 (L² F × L² F)

section DistributionalGraph

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

private noncomputable def temperedProbe (φ : 𝓢(V, ℂ)) : L² F →L[ℂ] F :=
  (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) F φ).comp
    (Lp.toTemperedDistributionCLM F volume 2)

private noncomputable def gradientProbe (d : V) (φ : 𝓢(V, ℂ)) : Pairs F →L[ℂ] F :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ (L² F) (L² F)
  ((temperedProbe φ).comp (ContinuousLinearMap.snd ℂ (L² F) (L² F))).comp e.toContinuousLinearMap -
    ((temperedProbe (-LineDeriv.lineDerivOp d φ)).comp
      (ContinuousLinearMap.fst ℂ (L² F) (L² F))).comp e.toContinuousLinearMap

private noncomputable def distributionalGradientGraph (d : V) : Submodule ℂ (Pairs F) :=
  ⨅ φ : 𝓢(V, ℂ), (gradientProbe d φ).toLinearMap.ker

private theorem isClosed_distributionalGradientGraph (d : V) :
    IsClosed (distributionalGradientGraph (F := F) d : Set (Pairs F)) := by
  rw [distributionalGradientGraph, Submodule.coe_iInf]
  exact isClosed_iInter fun φ => (gradientProbe (F := F) d φ).isClosed_ker

private theorem mem_distributionalGradientGraph_iff (d : V) (u g : L² F) :
    WithLp.toLp 2 (u, g) ∈ distributionalGradientGraph d ↔
      LineDeriv.lineDerivOp d (Lp.toTemperedDistribution u) = Lp.toTemperedDistribution g := by
  rw [distributionalGradientGraph, Submodule.mem_iInf]
  have hprobe (φ : 𝓢(V, ℂ)) : WithLp.toLp 2 (u, g) ∈ (gradientProbe d φ).toLinearMap.ker ↔
      (LineDeriv.lineDerivOp d (Lp.toTemperedDistribution u)) φ = (Lp.toTemperedDistribution g) φ := by
    change (Lp.toTemperedDistribution g) φ -
      (Lp.toTemperedDistribution u) (-LineDeriv.lineDerivOp d φ) = 0 ↔ _
    rw [TemperedDistribution.lineDerivOp_apply_apply, sub_eq_zero, eq_comm]
  refine ⟨fun h => ?_, fun h φ => (hprobe φ).2 (congrArg (fun T : 𝓢'(V, F) => T φ) h)⟩
  ext φ
  exact (hprobe φ).1 (h φ)

/-- Strong limits in the two spatial `L²` factors preserve a
    distributional directional derivative. -/
theorem lineDeriv_eq_of_tendsto_L2 (d : V) {u g : ℕ → L² F} {U G : L² F}
    (hu : Tendsto u atTop (𝓝 U)) (hg : Tendsto g atTop (𝓝 G))
    (hderiv : ∀ n, LineDeriv.lineDerivOp d (Lp.toTemperedDistribution (u n)) =
      Lp.toTemperedDistribution (g n)) :
    LineDeriv.lineDerivOp d (Lp.toTemperedDistribution U) = Lp.toTemperedDistribution G := by
  let pair := (WithLp.prodContinuousLinearEquiv 2 ℂ (L² F) (L² F)).symm
  have hPair : Tendsto (fun n => WithLp.toLp 2 (u n, g n)) atTop (𝓝 (WithLp.toLp 2 (U, G))) :=
    (pair.continuous.tendsto (U, G)).comp (hu.prodMk_nhds hg)
  exact (mem_distributionalGradientGraph_iff d U G).1
    ((isClosed_distributionalGradientGraph d).mem_of_tendsto hPair
      (Eventually.of_forall fun n => (mem_distributionalGradientGraph_iff d _ _).2 (hderiv n)))

set_option maxHeartbeats 1100000 in
private theorem ae_mem_closedSubmodule_of_weakLp_pair_limit {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S : Submodule ℂ (Pairs F)} (hclosed : IsClosed (S : Set (Pairs F)))
    {u g : ℕ → Lp (L² F) 2 μ} {U G : Lp (L² F) 2 μ}
    (hu : ∀ l : Lp (L² F) 2 μ →L[ℂ] ℂ, Tendsto (fun n => l (u n)) atTop (𝓝 (l U)))
    (hg : ∀ l : Lp (L² F) 2 μ →L[ℂ] ℂ, Tendsto (fun n => l (g n)) atTop (𝓝 (l G)))
    (hmem : ∀ n, ∀ᵐ t ∂μ, WithLp.toLp 2 (u n t, g n t) ∈ S) :
    ∀ᵐ t ∂μ, WithLp.toLp 2 (U t, G t) ∈ S := by
  letI : IsClosed (S : Set (Pairs F)) := hclosed
  letI : CompleteSpace S := IsClosed.completeSpace_coe
  let Q : Pairs F →L[ℂ] Pairs F := ContinuousLinearMap.id ℂ (Pairs F) - S.starProjection
  have hQ (v : Pairs F) : Q v = 0 ↔ v ∈ S := by
    change v - S.starProjection v = 0 ↔ _
    rw [sub_eq_zero, eq_comm]
    exact S.starProjection_eq_self_iff
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ (L² F) (L² F)
  let left := e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℂ (L² F) (L² F))
  let right := e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℂ (L² F) (L² F))
  have hsum (f k : L² F) : left f + right k = WithLp.toLp 2 (f, k) := by
    apply e.injective
    rw [map_add]
    change e (e.symm (f, 0)) + e (e.symm (0, k)) = (f, k)
    simp
  let A := (Q.comp left).compLpL 2 μ
  let B := (Q.comp right).compLpL 2 μ
  have hcoe (f k : Lp (L² F) 2 μ) :
      (fun t => (A f + B k) t) =ᵐ[μ] fun t => Q (WithLp.toLp 2 (f t, k t)) := by
    filter_upwards [Lp.coeFn_add (A f) (B k), (Q.comp left).coeFn_compLpL f,
      (Q.comp right).coeFn_compLpL k] with t ht hA hB
    calc
      (A f + B k) t = A f t + B k t := ht
      _ = Q (left (f t)) + Q (right (k t)) := congrArg₂ (· + ·) hA hB
      _ = Q (WithLp.toLp 2 (f t, k t)) := by rw [← map_add, hsum]
  have hn (n : ℕ) : A (u n) + B (g n) = 0 := by
    apply Lp.ext
    filter_upwards [hcoe (u n) (g n), hmem n, Lp.coeFn_zero (Pairs F) 2 μ] with t h he hz
    exact h.trans (((hQ _).2 he).trans hz.symm)
  let z := A U + B G
  let l := innerSL ℂ z
  have hlim : Tendsto (fun n => l (A (u n) + B (g n))) atTop (𝓝 (l z)) := by
    simpa only [map_add, ContinuousLinearMap.comp_apply, z] using (hu (l.comp A)).add (hg (l.comp B))
  have hl : l z = 0 := by
    have hconst : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 (l z)) :=
      hlim.congr fun n => (congrArg (fun w : Lp (Pairs F) 2 μ => l w) (hn n)).trans (map_zero l)
    exact tendsto_nhds_unique hconst tendsto_const_nhds
  have hz : A U + B G = 0 := inner_self_eq_zero.mp hl
  filter_upwards [hcoe U G, Lp.coeFn_zero (Pairs F) 2 μ] with t ht hzero
  apply (hQ _).1
  calc
    _ = (A U + B G) t := ht.symm
    _ = 0 := (congrArg (fun f : Lp (Pairs F) 2 μ => f t) hz).trans hzero

/-- Weak convergence of the velocity and gradient in the Bochner `L²`
    space of a time strip preserves the distributional derivative. -/
theorem ae_lineDeriv_eq_of_weakLp_limit {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (d : V) {u g : ℕ → Lp (L² F) 2 μ} {U G : Lp (L² F) 2 μ}
    (hu : ∀ l : Lp (L² F) 2 μ →L[ℂ] ℂ, Tendsto (fun n => l (u n)) atTop (𝓝 (l U)))
    (hg : ∀ l : Lp (L² F) 2 μ →L[ℂ] ℂ, Tendsto (fun n => l (g n)) atTop (𝓝 (l G)))
    (hderiv : ∀ n, ∀ᵐ t ∂μ, LineDeriv.lineDerivOp d (Lp.toTemperedDistribution (u n t)) =
      Lp.toTemperedDistribution (g n t)) :
    ∀ᵐ t ∂μ, LineDeriv.lineDerivOp d (Lp.toTemperedDistribution (U t)) =
      Lp.toTemperedDistribution (G t) :=
  (ae_mem_closedSubmodule_of_weakLp_pair_limit (isClosed_distributionalGradientGraph d) hu hg
    (fun n => (hderiv n).mono fun _ h => (mem_distributionalGradientGraph_iff d _ _).2 h)).mono
      fun _ h => (mem_distributionalGradientGraph_iff d _ _).1 h

/-- Strong velocity convergence and weak convergence of the three gradient
    rows identify all spatial distributional derivatives of the limit. -/
theorem ae_spatialGradient_eq_of_strong_weakLp_limit {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : ℕ → Lp (L² F) 2 μ} {g : ℕ → Fin 3 → Lp (L² F) 2 μ}
    {U : Lp (L² F) 2 μ} {G : Fin 3 → Lp (L² F) 2 μ}
    (hu : Tendsto u atTop (𝓝 U))
    (hg : ∀ i z, Tendsto (fun n => ⟪z, g n i⟫_ℂ) atTop (𝓝 ⟪z, G i⟫_ℂ))
    (hderiv : ∀ n, ∀ᵐ t ∂μ, ∀ i,
      LineDeriv.lineDerivOp (EuclideanSpace.basisFun (Fin 3) ℝ i) (Lp.toTemperedDistribution (u n t)) =
        Lp.toTemperedDistribution (g n i t)) :
    ∀ᵐ t ∂μ, ∀ i,
      LineDeriv.lineDerivOp (EuclideanSpace.basisFun (Fin 3) ℝ i) (Lp.toTemperedDistribution (U t)) =
        Lp.toTemperedDistribution (G i t) := by
  apply ae_all_iff.mpr
  intro i
  refine ae_lineDeriv_eq_of_weakLp_limit (EuclideanSpace.basisFun (Fin 3) ℝ i)
    (u := u) (g := fun n => g n i) (U := U) (G := G i)
    (fun l => (l.continuous.tendsto U).comp hu) ?_ (fun n => (hderiv n).mono fun _ h => h i)
  intro l
  simpa only [InnerProductSpace.toDual_symm_apply] using hg i
    ((InnerProductSpace.toDual ℂ (Lp (L² F) 2 μ)).symm l)

set_option maxHeartbeats 600000 in
/-- For the smooth localized approximants, the gradient includes both
    the cutoff times the velocity derivative and the derivative of the
    cutoff times the velocity. Their weak limit is the derivative of
    the strong cutoff-velocity limit. -/
theorem ae_spatialGradient_eq_of_localized_smooth_limit
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {χ : V → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {W : ℕ → X → V → F}
    {u : ℕ → Lp (L² F) 2 μ} {g : ℕ → Fin 3 → Lp (L² F) 2 μ}
    {U : Lp (L² F) 2 μ} {G : Fin 3 → Lp (L² F) 2 μ}
    (hW : ∀ n, ∀ᵐ t ∂μ, ContDiff ℝ ∞ (W n t))
    (hvelocity : ∀ n, ∀ᵐ t ∂μ, ∀ᵐ x ∂volume, u n t x = χ x • W n t x)
    (hgradient : ∀ n, ∀ᵐ t ∂μ, ∀ i, ∀ᵐ x ∂volume,
      g n i t x = χ x • lineDeriv ℝ (W n t) x (EuclideanSpace.basisFun (Fin 3) ℝ i) +
        lineDeriv ℝ χ x (EuclideanSpace.basisFun (Fin 3) ℝ i) • W n t x)
    (hu : Tendsto u atTop (𝓝 U))
    (hg : ∀ i z, Tendsto (fun n => ⟪z, g n i⟫_ℂ) atTop (𝓝 ⟪z, G i⟫_ℂ)) :
    ∀ᵐ t ∂μ, ∀ i,
      LineDeriv.lineDerivOp (EuclideanSpace.basisFun (Fin 3) ℝ i) (Lp.toTemperedDistribution (U t)) =
        Lp.toTemperedDistribution (G i t) := by
  apply ae_spatialGradient_eq_of_strong_weakLp_limit hu hg
  intro n
  filter_upwards [hW n, hvelocity n, hgradient n] with t hWt hUt hGt i
  let d := EuclideanSpace.basisFun (Fin 3) ℝ i
  let φ : 𝓢(V, F) := hχc.smul_right.toSchwartzMap (hχ.smul hWt)
  have hu_eq : u n t = φ.toLp 2 volume := by
    apply Lp.ext
    exact Filter.EventuallyEq.trans hUt (φ.coeFn_toLp 2 volume).symm
  have hg_eq : g n i t = (LineDeriv.lineDerivOp d φ).toLp 2 volume := by
    apply Lp.ext
    filter_upwards [hGt i, (LineDeriv.lineDerivOp d φ).coeFn_toLp 2 volume] with x hx hgx
    rw [hx, hgx, SchwartzMap.lineDerivOp_apply]
    change χ x • lineDeriv ℝ (W n t) x d + lineDeriv ℝ χ x d • W n t x =
      lineDeriv ℝ (χ • W n t) x d
    have hχd := hχ.differentiable (by simp) x
    have hWd := hWt.differentiable (by simp) x
    rw [hχd.lineDeriv_eq_fderiv, hWd.lineDeriv_eq_fderiv, (hχd.smul hWd).lineDeriv_eq_fderiv,
      fderiv_smul hχd hWd]
    simp [add_comm]
  change LineDeriv.lineDerivOp d (Lp.toTemperedDistribution (u n t)) =
    Lp.toTemperedDistribution (g n i t)
  rw [hu_eq, hg_eq, Lp.toTemperedDistribution_toLp_eq, Lp.toTemperedDistribution_toLp_eq]
  exact TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq φ d

set_option maxHeartbeats 650000 in
/-- The gradient of a smooth cutoff sequence can be passed to the limit
    using strong and weak convergence in product `L²` on the cylinder. -/
theorem ae_spatialGradient_eq_of_localized_smooth_product_limit
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {χ : V → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {W : ℕ → X → V → F}
    {u : ℕ → Lp (L² F) 2 μ} {g : ℕ → Fin 3 → Lp (L² F) 2 μ}
    {U : Lp (L² F) 2 μ} {G : Fin 3 → Lp (L² F) 2 μ}
    {uProduct : ℕ → Lp F 2 (μ.prod volume)} {gProduct : ℕ → Fin 3 → Lp F 2 (μ.prod volume)}
    {UProduct : Lp F 2 (μ.prod volume)} {GProduct : Fin 3 → Lp F 2 (μ.prod volume)}
    (hW : ∀ n, ∀ᵐ t ∂μ, ContDiff ℝ ∞ (W n t))
    (hvelocity : ∀ n, ∀ᵐ t ∂μ, ∀ᵐ x ∂volume, u n t x = χ x • W n t x)
    (hgradient : ∀ n, ∀ᵐ t ∂μ, ∀ i, ∀ᵐ x ∂volume,
      g n i t x = χ x • lineDeriv ℝ (W n t) x (EuclideanSpace.basisFun (Fin 3) ℝ i) +
        lineDeriv ℝ χ x (EuclideanSpace.basisFun (Fin 3) ℝ i) • W n t x)
    (huRep : ∀ n, RepresentsProductL2 (uProduct n) (u n)) (hURep : RepresentsProductL2 UProduct U)
    (hgRep : ∀ n i, RepresentsProductL2 (gProduct n i) (g n i))
    (hGRep : ∀ i, RepresentsProductL2 (GProduct i) (G i))
    (hu : Tendsto uProduct atTop (𝓝 UProduct))
    (hg : ∀ i z, Tendsto (fun n => ⟪z, gProduct n i⟫_ℂ) atTop (𝓝 ⟪z, GProduct i⟫_ℂ)) :
    ∀ᵐ t ∂μ, ∀ i,
      LineDeriv.lineDerivOp (EuclideanSpace.basisFun (Fin 3) ℝ i) (Lp.toTemperedDistribution (U t)) =
        Lp.toTemperedDistribution (G i t) := by
  refine ae_spatialGradient_eq_of_localized_smooth_limit hχ hχc hW hvelocity hgradient
    (tendsto_slices_of_tendsto_productL2 hu huRep hURep) ?_
  intro i z
  have hweak (L : Lp F 2 (μ.prod (volume : Measure V)) →L[ℂ] ℂ) :
      Tendsto (fun n => L (gProduct n i)) atTop (𝓝 (L (GProduct i))) := by
    simpa only [InnerProductSpace.toDual_symm_apply] using hg i
      ((InnerProductSpace.toDual ℂ (Lp F 2 (μ.prod (volume : Measure V)))).symm L)
  exact weak_tendsto_slices_of_weak_tendsto_productL2 hweak (fun n => hgRep n i)
    (hGRep i) (innerSL ℂ z)

end DistributionalGraph

end NavierStokes
