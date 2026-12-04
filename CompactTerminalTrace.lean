import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Terminal trace from compact snapshots

A continuous injection into the space of the weak time estimate has a
uniformly continuous inverse on the compact snapshot set. The strong
equicontinuity and the uniform subsequence follow on any compact time
interval.
-/

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace NavierStokes

theorem compact_snapshot_distance_modulus {E H : Type*} [MetricSpace E] [MetricSpace H]
    {K : Set E} (hK : IsCompact K) {j : E → H} (hj : Continuous j) (hinj : Function.Injective j)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ K, ∀ y ∈ K, dist (j x) (j y) < δ → dist x y < ε := by
  let D : Set (E × E) := (K ×ˢ K) ∩ {z | ε ≤ dist z.1 z.2}
  have hD : IsCompact D := (hK.prod hK).inter_right
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  by_cases hne : D.Nonempty
  · obtain ⟨z, hz, hmin⟩ := hD.exists_isMinOn hne
      ((hj.comp continuous_fst).dist (hj.comp continuous_snd)).continuousOn
    have hpos : 0 < dist (j z.1) (j z.2) := by
      by_contra! h
      have heq := hinj (dist_eq_zero.mp (le_antisymm h dist_nonneg))
      have hle : ε ≤ dist z.1 z.2 := hz.2
      rw [heq, dist_self] at hle
      exact hε.not_ge hle
    refine ⟨_, hpos, fun x hx y hy hdist => ?_⟩
    by_contra! h
    have hmem : (x, y) ∈ D := ⟨⟨hx, hy⟩, h⟩
    exact (not_lt_of_ge (isMinOn_iff.mp hmin _ hmem)) hdist
  · refine ⟨1, zero_lt_one, fun x hx y hy _ => ?_⟩
    by_contra! h
    exact hne ⟨(x, y), ⟨hx, hy⟩, h⟩

theorem compact_snapshots_uniform_subsequence_of_uniformEquicontinuous {X E : Type*}
    [MetricSpace X] [CompactSpace X] [MetricSpace E]
    {K : Set E} (hK : IsCompact K) {u : ℕ → X → E} (hu : ∀ n t, u n t ∈ K)
    (hstrong : UniformEquicontinuous u) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : C(X, E),
      TendstoUniformly (fun n t => u (φ n) t) v atTop ∧ ∀ t, v t ∈ K := by
  let U (n : ℕ) : BoundedContinuousFunction X E :=
    BoundedContinuousFunction.mkOfCompact ⟨u n, (hstrong.uniformContinuous n).continuous⟩
  have hcompact : IsCompact (closure (range U)) := by
    apply BoundedContinuousFunction.arzela_ascoli K hK
    · rintro _ t ⟨n, rfl⟩
      exact hu n t
    · apply UniformEquicontinuous.equicontinuous
      refine Metric.uniformEquicontinuous_iff.mpr fun ε hε => ?_
      obtain ⟨δ, hδ, hmodulus⟩ := Metric.uniformEquicontinuous_iff.mp hstrong ε hε
      refine ⟨δ, hδ, fun t s hts f => ?_⟩
      obtain ⟨n, hn⟩ := f.property
      have he := hmodulus t s hts n
      change dist (U n t) (U n s) < ε at he
      exact hn ▸ he
  obtain ⟨v, _, φ, hmono, hlim⟩ := hcompact.tendsto_subseq (fun n => subset_closure ⟨n, rfl⟩)
  have hlim' : TendstoUniformly (fun n t => u (φ n) t) v atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim
  exact ⟨φ, hmono, ⟨v, v.continuous⟩, hlim', fun t =>
    hK.isClosed.mem_of_tendsto (hlim'.tendsto_at t) (Eventually.of_forall fun n => hu (φ n) t)⟩

theorem uniformEquicontinuous_of_compact_injection {X E H ι : Type*}
    [MetricSpace X] [MetricSpace E] [MetricSpace H]
    {K : Set E} (hK : IsCompact K) {j : E → H} (hj : Continuous j) (hinj : Function.Injective j)
    {u : ι → X → E} (hu : ∀ n t, u n t ∈ K)
    (hweak : UniformEquicontinuous (fun n t => j (u n t))) : UniformEquicontinuous u := by
  refine Metric.uniformEquicontinuous_iff.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hmodulus⟩ := compact_snapshot_distance_modulus hK hj hinj hε
  obtain ⟨γ, hγ, htime⟩ := Metric.uniformEquicontinuous_iff.mp hweak δ hδ
  exact ⟨γ, hγ, fun t s hts n => hmodulus (u n t) (hu n t) (u n s) (hu n s) (htime t s hts n)⟩

theorem compact_snapshots_uniform_subsequence {X E H : Type*}
    [MetricSpace X] [CompactSpace X] [MetricSpace E] [MetricSpace H]
    {K : Set E} (hK : IsCompact K) {j : E → H} (hj : Continuous j) (hinj : Function.Injective j)
    {u : ℕ → X → E} (hu : ∀ n t, u n t ∈ K)
    (hweak : UniformEquicontinuous (fun n t => j (u n t))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : C(X, E),
      TendstoUniformly (fun n t => u (φ n) t) v atTop ∧ ∀ t, v t ∈ K :=
  compact_snapshots_uniform_subsequence_of_uniformEquicontinuous hK hu
    (uniformEquicontinuous_of_compact_injection hK hj hinj hu hweak)

/-- On a compact snapshot set, separate time moduli for separating tests
    imply a common time modulus in the snapshot metric. -/
theorem uniformEquicontinuous_of_compact_separating_tests {X E H α ι : Type*}
    [MetricSpace X] [MetricSpace E] [MetricSpace H]
    {K : Set E} (hK : IsCompact K) (test : ι → E → H)
    (hcont : ∀ i, Continuous (test i))
    (hsep : ∀ x ∈ K, ∀ y ∈ K, (∀ i, test i x = test i y) → x = y)
    {u : α → X → E} (hu : ∀ n t, u n t ∈ K)
    (hweak : ∀ i, UniformEquicontinuous (fun n t => test i (u n t))) :
    UniformEquicontinuous u := by
  classical
  refine Metric.uniformEquicontinuous_iff.mpr fun ε hε => ?_
  let D : Set (E × E) := (K ×ˢ K) ∩ {z | ε ≤ dist z.1 z.2}
  have hD : IsCompact D := (hK.prod hK).inter_right
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  let A := ι × {r : ℝ // 0 < r}
  let U (p : A) : Set (E × E) := {z | p.2.val < dist (test p.1 z.1) (test p.1 z.2)}
  have hU (p : A) : IsOpen (U p) := isOpen_lt continuous_const
    (((hcont p.1).comp continuous_fst).dist ((hcont p.1).comp continuous_snd))
  have hcover : D ⊆ ⋃ p, U p := by
    intro z hz
    have hne : z.1 ≠ z.2 := dist_pos.mp (hε.trans_le hz.2)
    have hsome : ∃ i, test i z.1 ≠ test i z.2 := by
      by_contra! h
      exact hne (hsep _ hz.1.1 _ hz.1.2 h)
    obtain ⟨i, hi⟩ := hsome
    have hr : 0 < dist (test i z.1) (test i z.2) := dist_pos.mpr hi
    exact mem_iUnion.mpr ⟨⟨i, ⟨_, half_pos hr⟩⟩, half_lt_self hr⟩
  obtain ⟨P, hP⟩ := hD.elim_finite_subcover U hU hcover
  have htime (P : Finset A) : ∃ δ > 0, ∀ p ∈ P, ∀ t s : X, dist t s < δ → ∀ n,
      dist (test p.1 (u n t)) (test p.1 (u n s)) < p.2.val := by
    induction P using Finset.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | @insert p P hp ih =>
      obtain ⟨δ, hδ, hsmall⟩ := ih
      obtain ⟨γ, hγ, hpTime⟩ := Metric.uniformEquicontinuous_iff.mp (hweak p.1) _ p.2.property
      refine ⟨min γ δ, lt_min hγ hδ, fun q hq t s hts n => ?_⟩
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact hpTime t s (hts.trans_le (min_le_left _ _)) n
      · exact hsmall q hq t s (hts.trans_le (min_le_right _ _)) n
  obtain ⟨δ, hδ, hsmall⟩ := htime P
  refine ⟨δ, hδ, fun t s hts n => ?_⟩
  by_contra! hfar
  have hz : (u n t, u n s) ∈ D := ⟨⟨hu n t, hu n s⟩, hfar⟩
  obtain ⟨p, hp, hdist⟩ := mem_iUnion₂.mp (hP hz)
  exact (not_lt_of_ge (hsmall p hp t s hts n).le) hdist

theorem norm_intervalIntegral_le_L43 {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {a b M : ℝ} (hab : a ≤ b) (hM : 0 ≤ M) {g : ℝ → H}
    (hgm : AEStronglyMeasurable g (volume.restrict (Ioc a b)))
    (hg : eLpNorm g (4 / 3) (volume.restrict (Ioc a b)) ≤ ENNReal.ofReal M) :
    ‖∫ t in a..b, g t‖ ≤ M * (b - a) ^ (1 / 4 : ℝ) := by
  let μ := volume.restrict (Ioc a b)
  have hqp : (1 : ℝ≥0∞) ≤ 4 / 3 := by
    apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.div_ne_top (by simp) (by norm_num))).mp
    norm_num [ENNReal.toReal_div]
  have he : 1 / (1 : ℝ≥0∞).toReal - 1 / (4 / 3 : ℝ≥0∞).toReal = (1 / 4 : ℝ) := by
    norm_num [ENNReal.toReal_div]
  have hvol : μ univ = ENNReal.ofReal (b - a) := by
    change (volume.restrict (Ioc a b)) univ = _
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
  have hp : eLpNorm g 1 μ ≤ ENNReal.ofReal M * ENNReal.ofReal (b - a) ^ (1 / 4 : ℝ) := by
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hqp hgm
    change eLpNorm g 1 μ ≤ eLpNorm g (4 / 3) μ *
      μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (4 / 3 : ℝ≥0∞).toReal) at h
    rw [hvol, he] at h
    exact h.trans (mul_le_mul_left hg _)
  have hfin : ENNReal.ofReal M * ENNReal.ofReal (b - a) ^ (1 / 4 : ℝ) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
  have hreal := ENNReal.toReal_mono hfin hp
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hM,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at hreal
  rw [intervalIntegral.integral_of_le hab]
  calc
    _ ≤ ∫ t, ‖g t‖ ∂μ := norm_integral_le_integral_norm _
    _ = (eLpNorm g 1 μ).toReal := by
      rw [eLpNorm_one_eq_lintegral_enorm, integral_norm_eq_lintegral_enorm hgm]
    _ ≤ _ := hreal

/-- An `L^(4/3)` bound on the derivative gives a common time modulus on
    every compact interval, including its endpoints. -/
theorem uniformEquicontinuous_of_L43_derivative_family {H ι : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {a b M : ℝ} (hM : 0 ≤ M)
    (u : ι → ℝ → H)
    (g : ι → ℝ → H)
    (hgm : ∀ n, AEStronglyMeasurable (g n) (volume.restrict (Ioc a b)))
    (hg : ∀ n, eLpNorm (g n) (4 / 3) (volume.restrict (Ioc a b)) ≤ ENNReal.ofReal M)
    (hincrement : ∀ n s t, s ∈ Icc a b → t ∈ Icc a b → s ≤ t →
      u n t - u n s = ∫ q in s..t, g n q) :
    UniformEquicontinuous (fun n (t : Icc a b) => u n t) := by
  have htime (n : ι) (s t : Icc a b) (hst : (s : ℝ) ≤ t) :
      dist (u n t) (u n s) ≤ M * ((t : ℝ) - s) ^ (1 / 4 : ℝ) := by
    have hsub : Ioc (s : ℝ) (t : ℝ) ⊆ Ioc a b :=
      fun q hq => ⟨s.2.1.trans_lt hq.1, hq.2.trans t.2.2⟩
    have hμ : volume.restrict (Ioc (s : ℝ) (t : ℝ)) ≤ volume.restrict (Ioc a b) :=
      Measure.restrict_mono_set _ hsub
    rw [dist_eq_norm, hincrement n s t s.2 t.2 hst]
    exact norm_intervalIntegral_le_L43 hst hM ((hgm n).mono_measure hμ)
      ((eLpNorm_mono_measure (g n) hμ).trans (hg n))
  refine Metric.uniformEquicontinuous_iff.mpr fun ε hε => ?_
  have hcont : ContinuousAt (fun x : ℝ => M * x ^ (1 / 4 : ℝ)) 0 :=
    continuousAt_const.mul (Real.continuousAt_rpow_const 0 _ (Or.inr (by norm_num)))
  obtain ⟨δ, hδ, hmod⟩ := Metric.continuousAt_iff.mp hcont ε hε
  have hsmall (n : ι) (s t : Icc a b) (hst : (s : ℝ) ≤ t) (hclose : dist t s < δ) :
      dist (u n t) (u n s) < ε := by
    change dist (t : ℝ) (s : ℝ) < δ at hclose
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)] at hclose
    have hzero : dist ((t : ℝ) - s) 0 < δ := by
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr hst)]
    have h := hmod hzero
    rw [Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0), mul_zero, dist_zero_right,
      Real.norm_of_nonneg (mul_nonneg hM (Real.rpow_nonneg (sub_nonneg.mpr hst) _))] at h
    exact (htime n s t hst).trans_lt h
  refine ⟨δ, hδ, fun s t hst n => ?_⟩
  rcases le_total (s : ℝ) (t : ℝ) with h | h
  · rw [dist_comm]
    exact hsmall n s t h (dist_comm s t ▸ hst)
  · exact hsmall n t s h hst

theorem uniformEquicontinuous_of_L43_derivative {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {a b M : ℝ} (hM : 0 ≤ M)
    (u : ℕ → ℝ → H) (g : ℕ → ℝ → H)
    (hgm : ∀ n, AEStronglyMeasurable (g n) (volume.restrict (Ioc a b)))
    (hg : ∀ n, eLpNorm (g n) (4 / 3) (volume.restrict (Ioc a b)) ≤ ENNReal.ofReal M)
    (hincrement : ∀ n s t, s ∈ Icc a b → t ∈ Icc a b → s ≤ t →
      u n t - u n s = ∫ q in s..t, g n q) :
    UniformEquicontinuous (fun n (t : Icc a b) => u n t) :=
  uniformEquicontinuous_of_L43_derivative_family hM u g hgm hg hincrement

/-- The derivative integral gives the weak time modulus used in terminal-trace
    compactness. The limit is uniform in the stronger snapshot metric. -/
theorem compact_snapshots_uniform_subsequence_of_L43_derivative {E H : Type*}
    [MetricSpace E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {a b M : ℝ} (hM : 0 ≤ M) {K : Set E} (hK : IsCompact K)
    {j : E → H} (hj : Continuous j) (hinj : Function.Injective j)
    (u : ℕ → ℝ → E) (hu : ∀ n t, t ∈ Icc a b → u n t ∈ K)
    (g : ℕ → ℝ → H)
    (hgm : ∀ n, AEStronglyMeasurable (g n) (volume.restrict (Ioc a b)))
    (hg : ∀ n, eLpNorm (g n) (4 / 3) (volume.restrict (Ioc a b)) ≤ ENNReal.ofReal M)
    (hincrement : ∀ n s t, s ∈ Icc a b → t ∈ Icc a b → s ≤ t →
      j (u n t) - j (u n s) = ∫ q in s..t, g n q) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : C(Icc a b, E),
      TendstoUniformly (fun n (t : Icc a b) => u (φ n) t) v atTop ∧ ∀ t, v t ∈ K :=
  compact_snapshots_uniform_subsequence (X := Icc a b) (u := fun n (t : Icc a b) => u n t) hK hj hinj
    (fun n t => hu n t t.2)
    (uniformEquicontinuous_of_L43_derivative hM (fun n t => j (u n t)) g hgm hg hincrement)

end NavierStokes
