import CompactTerminalTrace
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Weak time estimates in the affine chart

The (H^1) test space is the closure of the graph of the three spatial
derivatives of Schwartz tests in (L^2). Its real dual gives the
negative-Sobolev norm for the weak momentum equation.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "L²" F:max => Lp F 2 (volume : Measure V)

section SobolevTests

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private noncomputable def schwartzGradientGraph : 𝓢(V, F) →ₗ[ℝ] (L² F × (Fin 3 → L² F)) :=
  (SchwartzMap.toLpCLM ℝ F 2 volume).toLinearMap.prod
    (LinearMap.pi fun i => (SchwartzMap.toLpCLM ℝ F 2 volume).toLinearMap.comp
      (LineDeriv.lineDerivOpCLM ℝ (𝓢(V, F)) (EuclideanSpace.basisFun (Fin 3) ℝ i)).toLinearMap)

/-- The closed first-order Sobolev graph of Schwartz velocity tests. -/
noncomputable def sobolevTestSubspace : Submodule ℝ (L² F × (Fin 3 → L² F)) :=
  (LinearMap.range (schwartzGradientGraph F)).topologicalClosure

noncomputable abbrev SobolevTestSpace := ↥(sobolevTestSubspace F)

/-- The real dual of the closed Schwartz graph with the operator norm. -/
noncomputable def NegativeSobolevSpace := SobolevTestSpace F →L[ℝ] ℝ

noncomputable instance : NormedAddCommGroup (NegativeSobolevSpace F) :=
  ContinuousLinearMap.toNormedAddCommGroup (E := SobolevTestSpace F) (σ₁₂ := RingHom.id ℝ)

noncomputable instance : NormedSpace ℝ (NegativeSobolevSpace F) :=
  ContinuousLinearMap.toNormedSpace (E := SobolevTestSpace F)

instance : CompleteSpace (NegativeSobolevSpace F) := by
  change CompleteSpace (SobolevTestSpace F →L[ℝ] ℝ)
  infer_instance

noncomputable instance : CoeFun (NegativeSobolevSpace F) (fun _ => SobolevTestSpace F → ℝ) :=
  ⟨fun w => (show SobolevTestSpace F →L[ℝ] ℝ from w)⟩

private theorem negativeSobolev_add_apply (u v : NegativeSobolevSpace F) (φ : SobolevTestSpace F) :
    (u + v) φ = u φ + v φ := rfl

private theorem negativeSobolev_sub_apply (u v : NegativeSobolevSpace F) (φ : SobolevTestSpace F) :
    (u - v) φ = u φ - v φ := rfl

noncomputable def sobolevSchwartzTest (φ : 𝓢(V, F)) : SobolevTestSpace F :=
  ⟨schwartzGradientGraph F φ, subset_closure ⟨φ, rfl⟩⟩

theorem denseRange_sobolevSchwartzTest : DenseRange (sobolevSchwartzTest F) := by
  intro z
  rw [closure_subtype, ← range_comp]
  exact z.property

private noncomputable def sobolevValue : SobolevTestSpace F →L[ℝ] L² F :=
  (ContinuousLinearMap.fst ℝ (L² F) (Fin 3 → L² F)).comp (sobolevTestSubspace F).subtypeL

private noncomputable def sobolevPartial (i : Fin 3) : SobolevTestSpace F →L[ℝ] L² F :=
  (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.snd ℝ (L² F) (Fin 3 → L² F)).comp (sobolevTestSubspace F).subtypeL)

private theorem norm_sobolevValue_apply_le (φ : SobolevTestSpace F) : ‖sobolevValue F φ‖ ≤ ‖φ‖ :=
  norm_fst_le φ.val

private theorem norm_sobolevPartial_apply_le (i : Fin 3) (φ : SobolevTestSpace F) :
    ‖sobolevPartial F i φ‖ ≤ ‖φ‖ :=
  (norm_le_pi_norm φ.val.2 i).trans (norm_snd_le φ.val)

private noncomputable def dualSobolevPairing (A : SobolevTestSpace F →L[ℝ] L² F) :
    L² F →L[ℝ] NegativeSobolevSpace F :=
  ((ContinuousLinearMap.compL ℝ (SobolevTestSpace F) (L² F) ℝ).flip A).comp (innerSL ℝ)

private noncomputable def sobolevEvaluation (φ : SobolevTestSpace F) : NegativeSobolevSpace F →L[ℝ] ℝ :=
  ContinuousLinearMap.apply ℝ ℝ φ

/-- View an (L^2) snapshot as a negative-Sobolev functional. -/
noncomputable def negativeSobolevSnapshot : L² F →L[ℝ] NegativeSobolevSpace F :=
  dualSobolevPairing F (sobolevValue F)

private noncomputable def negativeSobolevDivergenceLinear :
    (Fin 3 → L² F) →ₗ[ℝ] NegativeSobolevSpace F :=
  -∑ i : Fin 3, (dualSobolevPairing F (sobolevPartial F i)).toLinearMap.comp (LinearMap.proj i)

private theorem negativeSobolevDivergenceLinear_apply (Q : Fin 3 → L² F) (φ : SobolevTestSpace F) :
    negativeSobolevDivergenceLinear F Q φ = -∑ i : Fin 3, ⟪Q i, sobolevPartial F i φ⟫_ℝ := by
  change sobolevEvaluation F φ (negativeSobolevDivergenceLinear F Q) = _
  simp only [negativeSobolevDivergenceLinear, LinearMap.neg_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, ContinuousLinearMap.coe_coe, map_neg, map_sum]
  rfl

private theorem norm_negativeSobolevDivergenceLinear_le (Q : Fin 3 → L² F) :
    ‖negativeSobolevDivergenceLinear F Q‖ ≤ ∑ i, ‖Q i‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ => norm_nonneg (Q i))
  intro φ
  change ‖negativeSobolevDivergenceLinear F Q φ‖ ≤ _
  rw [negativeSobolevDivergenceLinear_apply, norm_neg, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
    (mul_le_mul_of_nonneg_left (norm_sobolevPartial_apply_le F i φ) (norm_nonneg _))

omit [InnerProductSpace ℝ F] in
private theorem sum_norm_flux_le (Q : Fin 3 → L² F) : (∑ i, ‖Q i‖) ≤ 3 * ‖Q‖ := by
  calc
    _ ≤ ∑ _ : Fin 3, ‖Q‖ := Finset.sum_le_sum fun i _ => norm_le_pi_norm Q i
    _ = _ := by simp [nsmul_eq_mul]

/-- Distributional divergence of an (L^2) flux in the test-space dual. -/
noncomputable def negativeSobolevDivergence : (Fin 3 → L² F) →L[ℝ] NegativeSobolevSpace F :=
  (negativeSobolevDivergenceLinear F).mkContinuous 3 fun Q =>
    (norm_negativeSobolevDivergenceLinear_le F Q).trans (sum_norm_flux_le F Q)

@[simp]
theorem negativeSobolevSnapshot_schwartz (u : L² F) (φ : 𝓢(V, F)) :
    negativeSobolevSnapshot F u (sobolevSchwartzTest F φ) = ⟪u, φ.toLp 2 volume⟫_ℝ := rfl

@[simp]
theorem negativeSobolevDivergence_schwartz (Q : Fin 3 → L² F) (φ : 𝓢(V, F)) :
    negativeSobolevDivergence F Q (sobolevSchwartzTest F φ) =
      -∑ i : Fin 3, ⟪Q i, (LineDeriv.lineDerivOp (EuclideanSpace.basisFun (Fin 3) ℝ i) φ).toLp 2 volume⟫_ℝ := by
  exact negativeSobolevDivergenceLinear_apply F Q (sobolevSchwartzTest F φ)

theorem negativeSobolevSnapshot_injective : Function.Injective (negativeSobolevSnapshot F) := by
  intro u v h
  have hall : ∀ w : L² F, ⟪u, w⟫_ℝ = ⟪v, w⟫_ℝ := by
    have hc : IsClosed {w : L² F | ⟪u, w⟫_ℝ = ⟪v, w⟫_ℝ} :=
      isClosed_eq (innerSL ℝ u).continuous (innerSL ℝ v).continuous
    have hsub : range (SchwartzMap.toLpCLM ℝ F 2 (volume : Measure V)) ⊆
        {w : L² F | ⟪u, w⟫_ℝ = ⟪v, w⟫_ℝ} := by
      rintro _ ⟨φ, rfl⟩
      exact congrArg (fun w : NegativeSobolevSpace F => w (sobolevSchwartzTest F φ)) h
    intro w
    exact closure_minimal hsub hc
      (SchwartzMap.denseRange_toLpCLM (F := F) (μ := (volume : Measure V))
        (by simp : (2 : ℝ≥0∞) ≠ ⊤) w)
  have hz : ⟪u - v, u - v⟫_ℝ = 0 := by rw [inner_sub_left, hall (u - v), sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

theorem norm_negativeSobolevSnapshot_apply_le (u : L² F) : ‖negativeSobolevSnapshot F u‖ ≤ ‖u‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro φ
  change ‖⟪u, sobolevValue F φ⟫_ℝ‖ ≤ _
  exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
    (mul_le_mul_of_nonneg_left (norm_sobolevValue_apply_le F φ) (norm_nonneg _))

theorem norm_negativeSobolevDivergence_apply_le (Q : Fin 3 → L² F) :
    ‖negativeSobolevDivergence F Q‖ ≤ ∑ i, ‖Q i‖ := by
  exact norm_negativeSobolevDivergenceLinear_le F Q

end SobolevTests

private theorem memLp_and_eLpNorm_linear_of_bound {X E G : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {μ : Measure X} {p : ℝ≥0∞} {f : X → E} (hf : MemLp f p μ)
    (A : E →L[ℝ] G) {C : ℝ} (hC : 0 ≤ C) (hA : ∀ u, ‖A u‖ ≤ C * ‖u‖) :
    MemLp (fun x => A (f x)) p μ ∧
      eLpNorm (fun x => A (f x)) p μ ≤ ENNReal.ofReal C * eLpNorm f p μ := by
  refine ⟨hf.continuousLinearMap_comp A, ?_⟩
  have hb : ∀ᵐ x ∂μ, ‖A (f x)‖ ≤ ‖(C • f) x‖ := by
    refine Eventually.of_forall fun x => ?_
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hC]
    exact hA (f x)
  have h := eLpNorm_mono_ae (p := p) hb
  rwa [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hC] at h

private theorem one_le_four_div_three : (1 : ℝ≥0∞) ≤ 4 / 3 := by
  apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.div_ne_top (by simp) (by norm_num))).mp
  norm_num [ENNReal.toReal_div]

/-- The time estimate for two square-integrable terms acted on by bounded
    linear maps and a residual in `L^{4/3}`. -/
theorem memLp_and_eLpNorm_linear_flux_add_le {X E G H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {μ : Measure X} [IsFiniteMeasure μ]
    {Q : X → E} {b : X → G} {R : X → H}
    (hQ : MemLp Q 2 μ) (hb : MemLp b 2 μ) (hR : MemLp R (4 / 3) μ)
    (A : E →L[ℝ] H) (B : G →L[ℝ] H) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hA : ∀ q, ‖A q‖ ≤ C * ‖q‖) (hB : ∀ v, ‖B v‖ ≤ D * ‖v‖) :
    MemLp (fun t => A (Q t) + B (b t) + R t) (4 / 3) μ ∧
      eLpNorm (fun t => A (Q t) + B (b t) + R t) (4 / 3) μ ≤
        (ENNReal.ofReal C * eLpNorm Q 2 μ + ENNReal.ofReal D * eLpNorm b 2 μ) *
          (μ univ) ^ (1 / 4 : ℝ) + eLpNorm R (4 / 3) μ := by
  let a (t : X) := A (Q t)
  let d (t : X) := B (b t)
  have ⟨ha, haNorm⟩ := memLp_and_eLpNorm_linear_of_bound hQ A hC hA
  have ⟨hd, hdNorm⟩ := memLp_and_eLpNorm_linear_of_bound hb B hD hB
  have h₂ : MemLp (a + d) 2 μ := ha.add hd
  have h₂Norm : eLpNorm (a + d) 2 μ ≤ ENNReal.ofReal C * eLpNorm Q 2 μ +
      ENNReal.ofReal D * eLpNorm b 2 μ :=
    (eLpNorm_add_le ha.aestronglyMeasurable hd.aestronglyMeasurable (by norm_num)).trans
      (add_le_add haNorm hdNorm)
  have hexp : (4 / 3 : ℝ≥0∞) ≤ 2 := by
    apply (ENNReal.toReal_le_toReal (ENNReal.div_ne_top (by simp) (by norm_num)) (by simp)).mp
    norm_num [ENNReal.toReal_div]
  have h₄ : MemLp (a + d) (4 / 3) μ := h₂.mono_exponent hexp
  have htime := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hexp h₂.aestronglyMeasurable
  have hexponent : 1 / (4 / 3 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = (1 / 4 : ℝ) := by
    norm_num [ENNReal.toReal_div]
  rw [hexponent] at htime
  change MemLp ((a + d) + R) (4 / 3) μ ∧ eLpNorm ((a + d) + R) (4 / 3) μ ≤ _
  refine ⟨h₄.add hR,
    (eLpNorm_add_le h₄.aestronglyMeasurable hR.aestronglyMeasurable one_le_four_div_three).trans ?_⟩
  exact add_le_add ((htime.trans (mul_le_mul' h₂Norm le_rfl))) le_rfl

section WeakTime

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The divergence flux contains diffusion, convection and pressure.
    Stretching and the residual enter as terms of order zero. -/
noncomputable def affineWeakTimeDerivative (Q : Fin 3 → L² F) (b : L² F) (R : NegativeSobolevSpace F) :
    NegativeSobolevSpace F :=
  negativeSobolevDivergence F Q + negativeSobolevSnapshot F b + R

theorem affineWeakTimeDerivative_schwartz (Q : Fin 3 → L² F) (b : L² F)
    (R : NegativeSobolevSpace F) (φ : 𝓢(V, F)) :
    affineWeakTimeDerivative Q b R (sobolevSchwartzTest F φ) =
      (-∑ i : Fin 3, ⟪Q i,
        (LineDeriv.lineDerivOp (EuclideanSpace.basisFun (Fin 3) ℝ i) φ).toLp 2 volume⟫_ℝ) +
        ⟪b, φ.toLp 2 volume⟫_ℝ + R (sobolevSchwartzTest F φ) := by
  simp only [affineWeakTimeDerivative, negativeSobolev_add_apply,
    negativeSobolevDivergence_schwartz, negativeSobolevSnapshot_schwartz]

/-- On a finite time strip, square-integrable diffusion, stress, pressure
    and stretching give the weak (L^{4/3}) time bound together with the
    residual of the normalized equation. -/
theorem memLp_and_eLpNorm_affineWeakTimeDerivative_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ]
    {Q : X → Fin 3 → L² F} {b : X → L² F} {R : X → NegativeSobolevSpace F}
    (hQ : MemLp Q 2 μ) (hb : MemLp b 2 μ) (hR : MemLp R (4 / 3) μ) :
    MemLp (fun t => affineWeakTimeDerivative (Q t) (b t) (R t)) (4 / 3) μ ∧
      eLpNorm (fun t => affineWeakTimeDerivative (Q t) (b t) (R t)) (4 / 3) μ ≤
        (3 * eLpNorm Q 2 μ + eLpNorm b 2 μ) * (μ univ) ^ (1 / 4 : ℝ) + eLpNorm R (4 / 3) μ := by
  have hdiv (q : Fin 3 → L² F) : ‖negativeSobolevDivergence F q‖ ≤ 3 * ‖q‖ :=
    (norm_negativeSobolevDivergence_apply_le F q).trans (sum_norm_flux_le F q)
  simpa only [affineWeakTimeDerivative, ENNReal.ofReal_ofNat, ENNReal.ofReal_one, one_mul] using
    memLp_and_eLpNorm_linear_flux_add_le hQ hb hR (negativeSobolevDivergence F)
      (negativeSobolevSnapshot F) (by norm_num) zero_le_one hdiv
      (fun u => by simpa only [one_mul] using norm_negativeSobolevSnapshot_apply_le F u)

/-- The scalar weak momentum identities on Schwartz tests give exactly
    the dual-valued time increments used in the compactness argument. -/
theorem negativeSobolev_increment_of_weak_momentum {s t : ℝ} (hst : s ≤ t)
    {u : ℝ → L² F} {Q : ℝ → Fin 3 → L² F} {b : ℝ → L² F} {R : ℝ → NegativeSobolevSpace F}
    (hQ : MemLp Q 2 (volume.restrict (Ioc s t))) (hb : MemLp b 2 (volume.restrict (Ioc s t)))
    (hR : MemLp R (4 / 3) (volume.restrict (Ioc s t)))
    (hmomentum : ∀ φ : 𝓢(V, F), ⟪u t - u s, φ.toLp 2 volume⟫_ℝ =
      ∫ r in s..t, affineWeakTimeDerivative (Q r) (b r) (R r) (sobolevSchwartzTest F φ)) :
    negativeSobolevSnapshot F (u t) - negativeSobolevSnapshot F (u s) =
      ∫ r in s..t, affineWeakTimeDerivative (Q r) (b r) (R r) := by
  let μ := (volume : Measure ℝ).restrict (Ioc s t)
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  let G (r : ℝ) := affineWeakTimeDerivative (Q r) (b r) (R r)
  have hG : IntervalIntegrable G volume s t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr
      ((memLp_and_eLpNorm_affineWeakTimeDerivative_le (μ := μ) hQ hb hR).1.integrable one_le_four_div_three)
  let P := negativeSobolevSnapshot F (u t) - negativeSobolevSnapshot F (u s)
  let Z := ∫ r in s..t, G r
  have hclosed : IsClosed {φ : SobolevTestSpace F | P φ = Z φ} :=
    isClosed_eq (show SobolevTestSpace F →L[ℝ] ℝ from P).continuous
      (show SobolevTestSpace F →L[ℝ] ℝ from Z).continuous
  have htest : range (sobolevSchwartzTest F) ⊆ {φ : SobolevTestSpace F | P φ = Z φ} := by
    rintro _ ⟨φ, rfl⟩
    let ev := sobolevEvaluation F (sobolevSchwartzTest F φ)
    have hev : Z (sobolevSchwartzTest F φ) = ∫ r in s..t, G r (sobolevSchwartzTest F φ) :=
      (ev.intervalIntegral_comp_comm hG).symm
    change P (sobolevSchwartzTest F φ) = Z (sobolevSchwartzTest F φ)
    rw [hev]
    simpa only [P, G, negativeSobolev_sub_apply, negativeSobolevSnapshot_schwartz, inner_sub_left]
      using hmomentum φ
  change (show SobolevTestSpace F →L[ℝ] ℝ from P) = (show SobolevTestSpace F →L[ℝ] ℝ from Z)
  apply ContinuousLinearMap.ext
  intro φ
  exact closure_minimal htest hclosed (denseRange_sobolevSchwartzTest F φ)

/-- Weak momentum and a uniform flux budget give strong time compactness of
    the snapshots on a strip where they have compact spatial range. -/
theorem compact_snapshots_uniform_subsequence_of_affine_weak_momentum
    {a z M : ℝ} (hM : 0 ≤ M) {K : Set (L² F)} (hK : IsCompact K)
    {u : ℕ → ℝ → L² F} (hu : ∀ n t, t ∈ Icc a z → u n t ∈ K)
    {Q : ℕ → ℝ → Fin 3 → L² F} {b : ℕ → ℝ → L² F} {R : ℕ → ℝ → NegativeSobolevSpace F}
    (hQ : ∀ n, MemLp (Q n) 2 (volume.restrict (Ioc a z)))
    (hb : ∀ n, MemLp (b n) 2 (volume.restrict (Ioc a z)))
    (hR : ∀ n, MemLp (R n) (4 / 3) (volume.restrict (Ioc a z)))
    (hbudget : ∀ n, (3 * eLpNorm (Q n) 2 (volume.restrict (Ioc a z)) +
      eLpNorm (b n) 2 (volume.restrict (Ioc a z))) * ENNReal.ofReal (z - a) ^ (1 / 4 : ℝ) +
      eLpNorm (R n) (4 / 3) (volume.restrict (Ioc a z)) ≤ ENNReal.ofReal M)
    (hmomentum : ∀ n s t, s ∈ Icc a z → t ∈ Icc a z → s ≤ t →
      ∀ φ : 𝓢(V, F), ⟪u n t - u n s, φ.toLp 2 volume⟫_ℝ =
        ∫ r in s..t, affineWeakTimeDerivative (Q n r) (b n r) (R n r) (sobolevSchwartzTest F φ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : C(Icc a z, L² F),
      TendstoUniformly (fun n (t : Icc a z) => u (φ n) t) v atTop ∧ ∀ t, v t ∈ K := by
  let μ := (volume : Measure ℝ).restrict (Ioc a z)
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  let G (n : ℕ) (r : ℝ) := affineWeakTimeDerivative (Q n r) (b n r) (R n r)
  have hnorm n := memLp_and_eLpNorm_affineWeakTimeDerivative_le (μ := μ) (hQ n) (hb n) (hR n)
  have hvol : μ univ = ENNReal.ofReal (z - a) := by
    change (volume.restrict (Ioc a z)) univ = _
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
  apply compact_snapshots_uniform_subsequence_of_L43_derivative hM hK
    (negativeSobolevSnapshot F).continuous (negativeSobolevSnapshot_injective F) u hu G
    (fun n => (hnorm n).1.aestronglyMeasurable)
  · intro n
    exact (hnorm n).2.trans (by rw [hvol]; exact hbudget n)
  · intro n s t hs ht hst
    have hμ : volume.restrict (Ioc s t) ≤ μ :=
      Measure.restrict_mono (by intro r hr; exact ⟨hs.1.trans_lt hr.1, hr.2.trans ht.2⟩) le_rfl
    exact negativeSobolev_increment_of_weak_momentum hst ((hQ n).mono_measure hμ)
      ((hb n).mono_measure hμ) ((hR n).mono_measure hμ) (hmomentum n s t hs ht hst)

end WeakTime

end NavierStokes
