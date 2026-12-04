import AncientOrbitExtraction
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# Ancient traces from local weak momentum

Each compactly supported smooth test requires a time bound only on its
support. The compact snapshot set lets finitely many such tests control
the strong time modulus at any prescribed accuracy.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "L²" F:max => Lp F 2 (volume : Measure V)

/-- Compactly supported smooth velocity tests on the affine chart. -/
abbrev CompactVelocityTest (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  {φ : 𝓢(V, F) // HasCompactSupport (φ : V → F)}

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem denseRange_compactVelocityTest_toLp :
    DenseRange (fun φ : CompactVelocityTest F => φ.val.toLp 2 (volume : Measure V)) := by
  apply (Lp.dense_hasCompactSupport_contDiff (F := F) (μ := (volume : Measure V))
    (by simp : (2 : ℝ≥0∞) ≠ ⊤)).mono
  rintro f ⟨g, hg, hcompact, hsmooth⟩
  let φ : CompactVelocityTest F := ⟨hcompact.toSchwartzMap hsmooth, hcompact⟩
  exact ⟨φ, Lp.ext ((SchwartzMap.coeFn_toLp φ.val 2 volume).trans hg.symm)⟩

theorem exists_ball_support_compactVelocityTest (φ : CompactVelocityTest F) :
    ∃ r > (0 : ℝ), tsupport (φ.val : V → F) ⊆ Metric.ball 0 r ∧
      ∀ i : Fin 3, tsupport ((LineDeriv.lineDerivOp
        (EuclideanSpace.basisFun (Fin 3) ℝ i) φ.val : 𝓢(V, F)) : V → F) ⊆ Metric.ball 0 r := by
  have hcompact : IsCompact (tsupport (φ.val : V → F)) := φ.property
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball (0 : V)).mp hcompact.isBounded
  have hsub : tsupport (φ.val : V → F) ⊆ Metric.ball 0 (max r 1) :=
    hr.trans (Metric.ball_subset_ball (le_max_left _ _))
  refine ⟨max r 1, zero_lt_one.trans_le (le_max_right _ _), hsub, fun i => ?_⟩
  exact (SchwartzMap.tsupport_lineDerivOp_subset _ _).trans hsub

/-- Evaluation of a velocity snapshot on a compactly supported test. -/
noncomputable def compactVelocityPairing (φ : CompactVelocityTest F) : L² F →L[ℝ] ℝ :=
  innerSL ℝ (φ.val.toLp 2 volume)

theorem compactVelocityPairing_separates {u v : L² F}
    (h : ∀ φ : CompactVelocityTest F, compactVelocityPairing φ u = compactVelocityPairing φ v) :
    u = v := by
  have hclosed : IsClosed {w : L² F | ⟪w, u⟫_ℝ = ⟪w, v⟫_ℝ} :=
    isClosed_eq ((innerSL ℝ).flip u).continuous ((innerSL ℝ).flip v).continuous
  have hsub : range (fun φ : CompactVelocityTest F => φ.val.toLp 2 (volume : Measure V)) ⊆
      {w : L² F | ⟪w, u⟫_ℝ = ⟪w, v⟫_ℝ} := by
    rintro _ ⟨φ, rfl⟩
    exact h φ
  have hall (w : L² F) : ⟪w, u⟫_ℝ = ⟪w, v⟫_ℝ :=
    closure_minimal hsub hclosed (denseRange_compactVelocityTest_toLp w)
  have hz : ⟪u - v, u - v⟫_ℝ = 0 := by rw [inner_sub_right, hall (u - v), sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

/-- The divergence flux and stretching tested on one spatial region.
    The components of `Dφ` are the spatial derivatives of the test. -/
noncomputable def localMomentumFluxPairing {ν : Measure V} (φ : Lp F 2 ν)
    (Dφ : Fin 3 → Lp F 2 ν) : ((Fin 3 → Lp F 2 ν) × Lp F 2 ν) →L[ℝ] ℝ :=
  -(∑ i : Fin 3, (innerSL ℝ (Dφ i)).comp
    ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin 3 → Lp F 2 ν) (Lp F 2 ν)))) +
    (innerSL ℝ φ).comp (ContinuousLinearMap.snd ℝ (Fin 3 → Lp F 2 ν) (Lp F 2 ν))

theorem localMomentumFluxPairing_apply {ν : Measure V} (φ : Lp F 2 ν)
    (Dφ : Fin 3 → Lp F 2 ν) (Q : Fin 3 → Lp F 2 ν) (b : Lp F 2 ν) :
    localMomentumFluxPairing φ Dφ (Q, b) = -(∑ i : Fin 3, ⟪Dφ i, Q i⟫_ℝ) + ⟪φ, b⟫_ℝ := by
  simp only [localMomentumFluxPairing, ContinuousLinearMap.add_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply]
  rfl

private theorem scalarLpNorm_comp_le {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} {p : ℝ≥0∞}
    (A : E →L[ℝ] ℝ) (f : X → E) :
    eLpNorm (fun t => A (f t)) p μ ≤ ENNReal.ofReal ‖A‖ * eLpNorm f p μ := by
  have hb : ∀ᵐ t ∂μ, ‖A (f t)‖ ≤ ‖((‖A‖ : ℝ) • f) t‖ := by
    refine Eventually.of_forall fun t => ?_
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (norm_nonneg A)]
    exact A.le_opNorm (f t)
  have h := eLpNorm_mono_ae (p := p) hb
  rwa [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (norm_nonneg A)] at h

/-- Local `L²` bounds on the flux and stretching and an `L^(4/3)` dual
    residual control the scalar momentum derivative on a finite time strip.
    The residual acts on its own test space, which can have a stronger norm. -/
theorem memLp_and_eLpNorm_local_weak_momentum_derivative_le {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {μ : Measure X} [IsFiniteMeasure μ]
    {ν : Measure V} (φ : Lp F 2 ν) (Dφ : Fin 3 → Lp F 2 ν) (ψ : H)
    {q : X → (Fin 3 → Lp F 2 ν) × Lp F 2 ν} {R : X → H →L[ℝ] ℝ}
    (hq : MemLp q 2 μ) (hR : MemLp R (4 / 3) μ) :
    MemLp (fun t => localMomentumFluxPairing φ Dφ (q t) + R t ψ) (4 / 3) μ ∧
      eLpNorm (fun t => localMomentumFluxPairing φ Dφ (q t) + R t ψ) (4 / 3) μ ≤
        (ENNReal.ofReal ‖localMomentumFluxPairing φ Dφ‖ * eLpNorm q 2 μ) * (μ univ) ^ (1 / 4 : ℝ) +
          ENNReal.ofReal ‖ContinuousLinearMap.apply ℝ ℝ ψ‖ * eLpNorm R (4 / 3) μ := by
  let A := localMomentumFluxPairing φ Dφ
  let B : (H →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ψ
  have ha := hq.continuousLinearMap_comp A
  have hr := hR.continuousLinearMap_comp B
  have hexp : (4 / 3 : ℝ≥0∞) ≤ 2 := by
    apply (ENNReal.toReal_le_toReal (ENNReal.div_ne_top (by simp) (by norm_num)) (by simp)).mp
    norm_num [ENNReal.toReal_div]
  have hone : (1 : ℝ≥0∞) ≤ 4 / 3 := by
    apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.div_ne_top (by simp) (by norm_num))).mp
    norm_num [ENNReal.toReal_div]
  have htime := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hexp ha.aestronglyMeasurable
  have hexponent : 1 / (4 / 3 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = (1 / 4 : ℝ) := by
    norm_num [ENNReal.toReal_div]
  rw [hexponent] at htime
  have ha' := ha.mono_exponent hexp
  change MemLp ((fun t => A (q t)) + (fun t => B (R t))) (4 / 3) μ ∧
    eLpNorm ((fun t => A (q t)) + (fun t => B (R t))) (4 / 3) μ ≤ _
  refine ⟨ha'.add hr, (eLpNorm_add_le ha'.aestronglyMeasurable hr.aestronglyMeasurable hone).trans ?_⟩
  exact add_le_add (htime.trans (mul_le_mul' (scalarLpNorm_comp_le A q) le_rfl))
    (scalarLpNorm_comp_le B R)

/-- A bound in time for each compactly supported momentum test yields strong
    time equicontinuity when the spatial snapshots have compact range. -/
theorem uniformEquicontinuous_of_local_weak_momentum {ι : Type*}
    {a b : ℝ} {K : Set (L² F)} (hK : IsCompact K)
    {u : ι → ℝ → L² F} (hu : ∀ n t, t ∈ Icc a b → u n t ∈ K)
    (g : ι → ℝ → CompactVelocityTest F → ℝ)
    (hbound : ∀ φ, ∃ M ≥ (0 : ℝ), ∀ n,
      AEStronglyMeasurable (fun t => g n t φ) (volume.restrict (Ioc a b)) ∧
      eLpNorm (fun t => g n t φ) (4 / 3) (volume.restrict (Ioc a b)) ≤ ENNReal.ofReal M)
    (hmomentum : ∀ n s t, s ∈ Icc a b → t ∈ Icc a b → s ≤ t → ∀ φ,
      compactVelocityPairing φ (u n t) - compactVelocityPairing φ (u n s) =
        ∫ r in s..t, g n r φ) :
    UniformEquicontinuous (fun n (t : Icc a b) => u n t) := by
  refine uniformEquicontinuous_of_compact_separating_tests hK
    (fun φ => compactVelocityPairing φ) (fun φ => (compactVelocityPairing φ).continuous)
    (fun _ _ _ _ h => compactVelocityPairing_separates h) (fun n t => hu n t t.property) ?_
  intro φ
  obtain ⟨M, hM, h⟩ := hbound φ
  exact uniformEquicontinuous_of_L43_derivative_family hM
    (fun n t => compactVelocityPairing φ (u n t)) (fun n r => g n r φ)
    (fun n => (h n).1) (fun n => (h n).2)
    (fun n s t hs ht hst => hmomentum n s t hs ht hst φ)

/-- The local weak momentum estimates yield a single compact ancient orbit.
    Uniform convergence on each backward window preserves the terminal mass. -/
theorem exists_compact_ancient_orbit_of_local_weak_momentum
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) {K : Set (L² F)} (hK : IsCompact K)
    {u : ℕ → ℝ → L² F} (hu : ∀ n t, t ∈ Icc (-(L n)) 0 → u n t ∈ K)
    (g : ℕ → ℝ → CompactVelocityTest F → ℝ)
    (hbound : ∀ (k : ℕ) φ, ∃ M ≥ (0 : ℝ), ∀ n, (k : ℝ) ≤ L n →
      AEStronglyMeasurable (fun t => g n t φ) (volume.restrict (Ioc (-(k : ℝ)) 0)) ∧
      eLpNorm (fun t => g n t φ) (4 / 3) (volume.restrict (Ioc (-(k : ℝ)) 0)) ≤ ENNReal.ofReal M)
    (hmomentum : ∀ k n : ℕ, (k : ℝ) ≤ L n → ∀ s t,
      s ∈ Icc (-(k : ℝ)) 0 → t ∈ Icc (-(k : ℝ)) 0 → s ≤ t → ∀ φ,
      compactVelocityPairing φ (u n t) - compactVelocityPairing φ (u n s) =
        ∫ r in s..t, g n r φ)
    {m : ℝ} (hm : 0 < m) (hmass : ∀ n, m ≤ ‖u n 0‖) :
    ∃ (σ : ℕ → ℕ) (W : C(ℝ, L² F)), StrictMono σ ∧ IsCompact (closure (W '' Iic 0)) ∧
      (∀ k : ℕ, TendstoUniformlyOn (fun n => u (σ n)) W atTop (Icc (-(k : ℝ)) 0)) ∧
      m ≤ ‖W 0‖ ∧ W 0 ≠ 0 := by
  have htime (k : ℕ) : UniformEquicontinuous
      (fun (n : {n : ℕ // (k : ℝ) ≤ L n}) (t : Icc (-(k : ℝ)) 0) => u n t) := by
    refine uniformEquicontinuous_of_local_weak_momentum hK
      (u := fun (n : {n : ℕ // (k : ℝ) ≤ L n}) t => u n t)
      (fun n t ht => hu n t ⟨(neg_le_neg n.property).trans ht.1, ht.2⟩)
      (fun n => g n) ?_ (fun n => hmomentum k n n.property)
    intro φ
    obtain ⟨M, hM, h⟩ := hbound k φ
    exact ⟨M, hM, fun n => h n n.property⟩
  obtain ⟨σ, W, hσ, hcompact, hlim⟩ :=
    exists_compact_ancient_orbit_of_uniformEquicontinuous hK hL u hu htime
  have htrace : Tendsto (fun n => u (σ n) 0) atTop (𝓝 (W 0)) := (hlim 0).tendsto_at (by simp)
  have hmasslim : m ≤ ‖W 0‖ := ge_of_tendsto htrace.norm (Eventually.of_forall fun n => hmass (σ n))
  exact ⟨σ, W, hσ, hcompact, hlim, hmasslim, fun hz => hm.not_ge (by simpa [hz] using hmasslim)⟩

end NavierStokes
