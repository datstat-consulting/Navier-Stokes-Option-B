import CompactTerminalTrace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Strong local compactness from the root-chart energy bounds

Compactness of the spatial embedding reduces the strong spatial norm to
the energy norm and finitely many weak observations. A common time modulus
gives one subsequence for all of the observations. The energy bound then
upgrades this to strong space-time convergence.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

private theorem finite_weak_probes_of_compact_norm_cut {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {K : Set E} (hK : IsCompact K) (j : E →L[ℝ] H) (hinj : Function.Injective j)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ P : Finset H, ∀ x ∈ K, ε ≤ ‖x‖ → δ ≤ ∑ p ∈ P, |⟪p, j x⟫_ℝ| := by
  classical
  let D : Set E := K ∩ {x | ε ≤ ‖x‖}
  have hD : IsCompact D := hK.inter_right (isClosed_le continuous_const continuous_norm)
  by_cases hne : D.Nonempty
  · obtain ⟨y, hy, hmin⟩ := hD.exists_isMinOn hne (j.continuous.norm.continuousOn)
    have hypos : 0 < ‖j y‖ := by
      apply norm_pos_iff.mpr
      intro hz
      have hyzero : y = 0 := hinj (hz.trans j.map_zero.symm)
      exact hε.not_ge (by simpa [hyzero] using hy.2)
    let δ := ‖j y‖ ^ 2 / 2
    have hδ : 0 < δ := div_pos (sq_pos_of_pos hypos) (by norm_num)
    let U (z : D) : Set E := {x | δ < ⟪j z, j x⟫_ℝ}
    have hU (z : D) : IsOpen (U z) := isOpen_lt continuous_const
      (continuous_const.inner j.continuous)
    have hcover : D ⊆ ⋃ z, U z := by
      intro x hx
      refine mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
      change δ < ⟪j x, j x⟫_ℝ
      rw [real_inner_self_eq_norm_sq]
      exact (half_lt_self (sq_pos_of_pos hypos)).trans_le
        (pow_le_pow_left₀ (norm_nonneg _) (isMinOn_iff.mp hmin x hx) 2)
    obtain ⟨I, hI⟩ := hD.elim_finite_subcover U hU hcover
    let P := I.image (fun z : D => j z)
    refine ⟨δ, hδ, P, ?_⟩
    intro x hx hxε
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp (hI ⟨hx, hxε⟩)
    exact (hxz.le.trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun p => |⟪p, j x⟫_ℝ|) (fun _ _ => abs_nonneg _)
        (Finset.mem_image_of_mem (fun u : D => j u) hz))
  · exact ⟨1, zero_lt_one, ∅, fun x hx hxε => (hne ⟨x, hx, hxε⟩).elim⟩

set_option maxHeartbeats 700000 in
/-- A compact spatial embedding gives a finite weak observation estimate
    with an arbitrarily small coefficient on the stronger norm. -/
theorem finite_weak_probes_of_compact_embedding {V E H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : V →L[ℝ] E) (j : E →L[ℝ] H) (hinj : Function.Injective j)
    (hK : IsCompact (closure (J '' Metric.closedBall 0 1))) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ (0 : ℝ), ∃ P : Finset H, ∀ x : V,
      ‖J x‖ ≤ ε * ‖x‖ + C * ∑ p ∈ P, |⟪p, j (J x)⟫_ℝ| := by
  obtain ⟨δ, hδ, P, hP⟩ := finite_weak_probes_of_compact_norm_cut hK j hinj hε
  let C := ‖J‖ / δ
  have hC : 0 ≤ C := div_nonneg (norm_nonneg _) hδ.le
  refine ⟨C, hC, P, fun x => ?_⟩
  by_cases hx : ‖J x‖ ≤ ε * ‖x‖
  · exact hx.trans (le_add_of_nonneg_right (mul_nonneg hC (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
  have hn : 0 < ‖x‖ := by
    apply norm_pos_iff.mpr
    intro hz
    apply hx
    simp only [hz, map_zero, norm_zero, mul_zero, le_rfl]
  let v := ‖x‖⁻¹ • x
  have hv : v ∈ Metric.closedBall (0 : V) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖‖x‖⁻¹ • x‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
  have hJv : J v = ‖x‖⁻¹ • J x := J.map_smul _ _
  have hvε : ε ≤ ‖J v‖ := by
    rw [hJv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), ← div_eq_inv_mul]
    exact (le_div_iff₀ hn).mpr ((lt_of_not_ge hx).le)
  have hmass := hP (J v) (subset_closure ⟨v, hv, rfl⟩) hvε
  have hcoord (p : H) : |⟪p, j (J v)⟫_ℝ| = ‖x‖⁻¹ * |⟪p, j (J x)⟫_ℝ| := by
    rw [hJv, map_smul, real_inner_smul_right, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn.le)]
  simp_rw [hcoord, ← Finset.mul_sum, ← div_eq_inv_mul] at hmass
  have hxP : ‖x‖ ≤ (∑ p ∈ P, |⟪p, j (J x)⟫_ℝ|) / δ :=
    (le_div_iff₀ hδ).mpr (by simpa only [mul_comm] using (le_div_iff₀ hn).mp hmass)
  calc
    _ ≤ ‖J‖ * ‖x‖ := J.le_opNorm x
    _ ≤ ‖J‖ * ((∑ p ∈ P, |⟪p, j (J x)⟫_ℝ|) / δ) := mul_le_mul_of_nonneg_left hxP (norm_nonneg _)
    _ = C * ∑ p ∈ P, |⟪p, j (J x)⟫_ℝ| := by dsimp only [C]; ring
    _ ≤ _ := le_add_of_nonneg_left (mul_nonneg hε.le (norm_nonneg _))

set_option maxHeartbeats 650000 in
private theorem inner_probes_uniform_subsequence {X H ι : Type*} [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Countable ι]
    (u : ℕ → X → H) (p : ι → H) {B : ℝ}
    (hsize : ∀ n t, ‖u n t‖ ≤ B) (hu : UniformEquicontinuous u) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : ι → BoundedContinuousFunction X ℝ,
      ∀ i, TendstoUniformly (fun n t => ⟪p i, u (φ n) t⟫_ℝ) (w i) atTop := by
  have hobs (i : ι) : UniformEquicontinuous (fun n t => ⟪p i, u n t⟫_ℝ) := by
    refine Metric.uniformEquicontinuous_iff.mpr fun ε hε => ?_
    obtain ⟨η, hη, hmod⟩ := Metric.uniformContinuous_iff.mp (innerSL ℝ (p i)).uniformContinuous ε hε
    obtain ⟨δ, hδ, htime⟩ := Metric.uniformEquicontinuous_iff.mp hu η hη
    exact ⟨δ, hδ, fun s t hst n => hmod (htime s t hst n)⟩
  let Bprobe (i : ι) := ‖p i‖ * B
  let F (n : ℕ) (i : ι) : BoundedContinuousFunction X ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun t => ⟪p i, u n t⟫_ℝ)
      ((hobs i).uniformContinuous n).continuous (Bprobe i)
      (fun t => (norm_inner_le_norm (p i) (u n t)).trans (mul_le_mul_of_nonneg_left (hsize n t) (norm_nonneg _)))
  let K (i : ι) := closure (range fun n => F n i)
  have hK (i : ι) : IsCompact (K i) := by
    apply BoundedContinuousFunction.arzela_ascoli (Metric.closedBall 0 (Bprobe i)) (isCompact_closedBall _ _)
    · rintro f t ⟨n, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_inner_le_norm (p i) (u n t)).trans (mul_le_mul_of_nonneg_left (hsize n t) (norm_nonneg _))
    · apply UniformEquicontinuous.equicontinuous
      refine Metric.uniformEquicontinuous_iff.mpr fun ε hε => ?_
      obtain ⟨δ, hδ, hmod⟩ := Metric.uniformEquicontinuous_iff.mp (hobs i) ε hε
      refine ⟨δ, hδ, fun s t hst v => ?_⟩
      obtain ⟨n, hn⟩ := v.property
      have he := hmod s t hst n
      change dist (F n i s) (F n i t) < ε at he
      exact hn ▸ he
  obtain ⟨w, _, φ, hφ, hlim⟩ := (isCompact_pi_infinite hK).tendsto_subseq (x := F)
    (fun n i => subset_closure ⟨n, rfl⟩)
  exact ⟨φ, hφ, w, fun i => BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp (tendsto_pi_nhds.mp hlim i)⟩

theorem integral_sq_norm_lp_eq {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} (f : Lp E 2 μ) : (∫ t, ‖f t‖ ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  have hl : (∫⁻ t, ‖f t‖ₑ ^ (2 : ℕ) ∂μ) = ENNReal.ofReal (‖f‖ ^ 2) := by
    have he (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = x := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    rw [ENNReal.ofReal_pow (norm_nonneg _) _, ofReal_norm, Lp.enorm_def,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), ENNReal.toReal_ofNat]
    simp only [ENNReal.rpow_two, he]
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have h := ofReal_integral_eq_lintegral_ofReal hi (ae_of_all μ fun _ => sq_nonneg _)
  simp only [ENNReal.ofReal_pow (norm_nonneg _) _, ofReal_norm, hl] at h
  have hh := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (integral_nonneg (fun _ => sq_nonneg _))] at hh
  simpa only [ENNReal.toReal_pow, toReal_enorm] using hh

private theorem exists_small_positive_for_quadratic {C ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, C * δ ^ 2 < ε := by
  have hcont : ContinuousAt (fun δ : ℝ => C * δ ^ 2) 0 := by fun_prop
  obtain ⟨r, hr, hsmall⟩ := Metric.continuousAt_iff.mp hcont ε hε
  have hnear : dist (r / 2) 0 < r := by rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]; linarith only [hr]
  have h := hsmall hnear
  rw [Real.dist_eq, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at h
  exact ⟨r / 2, half_pos hr, (le_abs_self _).trans_lt h⟩

set_option maxHeartbeats 1200000 in
/-- A weak time modulus and a strong spatial energy bound give a common
    subsequence converging strongly in space-time `L²`. Compact spatial
    embedding is needed on the strong unit ball. The individual time
    snapshots may have unbounded strong spatial norm. -/
theorem exists_strongL2_subsequence_of_compact_spatial_embedding {X V E H : Type*}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {μ : Measure X} [IsFiniteMeasure μ]
    (J : V →L[ℝ] E) (j : E →L[ℝ] H) (hinj : Function.Injective j)
    (hK : IsCompact (closure (J '' Metric.closedBall 0 1))) (v : ℕ → X → V)
    (hv : ∀ n, MemLp (v n) 2 μ) {B M : ℝ}
    (henergy : ∀ n, (∫ t, ‖v n t‖ ^ 2 ∂μ) ≤ B)
    (hsize : ∀ n t, ‖J (v n t)‖ ≤ M)
    (hweak : UniformEquicontinuous (fun n t => j (J (v n t)))) :
    ∃ (φ : ℕ → ℕ) (W : Lp E 2 μ), StrictMono φ ∧
      Tendsto (fun n => ((J.comp_memLp' (hv (φ n))).toLp (J ∘ v (φ n)))) atTop (𝓝 W) := by
  classical
  let ε (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹
  have hε (k : ℕ) : 0 < ε k := by dsimp only [ε]; positivity
  have htop : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop := by
    refine tendsto_atTop.2 fun R => ?_
    filter_upwards [(tendsto_atTop.1 (tendsto_natCast_atTop_atTop (R := ℝ))) R] with k hk
    exact hk.trans (le_add_of_nonneg_right zero_le_one)
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_inv_atTop_zero.comp htop
  choose C hC P hP using fun k => finite_weak_probes_of_compact_embedding J j hinj hK (hε k)
  let Index := (k : ℕ) × {p : H // p ∈ P k}
  haveI : Countable Index := by dsimp only [Index]; infer_instance
  let probe (i : Index) : H := i.2.1
  obtain ⟨φ, hφ, w, hUniform⟩ := inner_probes_uniform_subsequence (fun n t => j (J (v n t))) probe
    (fun n t => (j.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hsize n t) (norm_nonneg j))) hweak
  let U (n : ℕ) := (J.comp_memLp' (hv (φ n))).toLp (J ∘ v (φ n))
  have hU (n : ℕ) : ∀ᵐ t ∂μ, U n t = J (v (φ n) t) := (J.comp_memLp' (hv (φ n))).coeFn_toLp
  have hCauchy : CauchySeq U := by
    refine Metric.cauchySeq_iff.mpr fun η hη => ?_
    have hhalf : 0 < η ^ 2 / 2 := div_pos (sq_pos_of_pos hη) (by norm_num)
    have htail : Tendsto (fun k => 8 * ε k ^ 2 * B) atTop (𝓝 0) := by
      simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul] using ((hεlim.pow 2).const_mul 8).mul_const B
    obtain ⟨k, hk⟩ : ∃ k, 8 * ε k ^ 2 * B < η ^ 2 / 2 :=
      (htail.eventually (eventually_lt_nhds hhalf)).exists
    let G := C k * (P k).card
    have hG : 0 ≤ G := mul_nonneg (hC k) (Nat.cast_nonneg _)
    obtain ⟨δ, hδ, hδsmall⟩ := exists_small_positive_for_quadratic (C := 2 * G ^ 2 * μ.real univ) hhalf
    have hnear : ∀ᶠ n in atTop, ∀ (p : P k) (t : X),
        dist (w ⟨k, p⟩ t) ⟪(p : H), j (J (v (φ n) t))⟫_ℝ < δ / 2 := by
      have h := (Finset.eventually_all (Finset.univ : Finset (P k))).mpr fun p _ =>
        Metric.tendstoUniformly_iff.mp (hUniform ⟨k, p⟩) (δ / 2) (half_pos hδ)
      exact h.mono (fun _ hn p => hn p (Finset.mem_univ p))
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hnear
    refine ⟨n₀, fun n hn m hm => ?_⟩
    let x (t : X) := v (φ n) t - v (φ m) t
    have hx : MemLp x 2 μ := (hv (φ n)).sub (hv (φ m))
    have hJx : MemLp (J ∘ x) 2 μ := J.comp_memLp' hx
    have hJL : Integrable (fun t => ‖J (x t)‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm hJx.aestronglyMeasurable).mp hJx
    have hdist : ‖U n - U m‖ ^ 2 = ∫ t, ‖J (x t)‖ ^ 2 ∂μ := by
      rw [← integral_sq_norm_lp_eq]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (U n) (U m), hU n, hU m] with t hsub hn' hm'
      rw [hsub]
      change ‖U n t - U m t‖ ^ 2 = _
      rw [hn', hm']
      simp only [x, map_sub]
    have hcoord (p : H) (hp : p ∈ P k) (t : X) : |⟪p, j (J (x t))⟫_ℝ| ≤ δ := by
      have h₁ := hn₀ n hn ⟨p, hp⟩ t
      have h₂ := hn₀ m hm ⟨p, hp⟩ t
      let i : Index := ⟨k, ⟨p, hp⟩⟩
      change dist (w i t) ⟪p, j (J (v (φ n) t))⟫_ℝ < δ / 2 at h₁
      change dist (w i t) ⟪p, j (J (v (φ m) t))⟫_ℝ < δ / 2 at h₂
      have hd := dist_triangle ⟪p, j (J (v (φ n) t))⟫_ℝ (w i t) ⟪p, j (J (v (φ m) t))⟫_ℝ
      rw [dist_comm _ (w i t)] at hd
      change |⟪p, j (J (v (φ n) t - v (φ m) t))⟫_ℝ| ≤ δ
      rw [map_sub, map_sub, inner_sub_right, ← Real.dist_eq]
      linarith only [hd, h₁, h₂]
    have hpoint (t : X) : ‖J (x t)‖ ^ 2 ≤
        4 * ε k ^ 2 * (‖v (φ n) t‖ ^ 2 + ‖v (φ m) t‖ ^ 2) + 2 * (G * δ) ^ 2 := by
      have hp := (Finset.sum_le_sum fun p hp => hcoord p hp t : (∑ p ∈ P k, |⟪p, j (J (x t))⟫_ℝ|) ≤ ∑ _ ∈ P k, δ)
      rw [Finset.sum_const, nsmul_eq_mul] at hp
      have hsmall : ‖J (x t)‖ ≤ ε k * ‖x t‖ + G * δ := (hP k (x t)).trans
        (add_le_add le_rfl ((mul_le_mul_of_nonneg_left hp (hC k)).trans_eq (by simp only [G, mul_assoc])))
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hsmall 2
      have hx' : ‖x t‖ ^ 2 ≤ 2 * (‖v (φ n) t‖ ^ 2 + ‖v (φ m) t‖ ^ 2) := by
        exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
          (by nlinarith only [sq_nonneg (‖v (φ n) t‖ - ‖v (φ m) t‖)])
      have hscale := mul_le_mul_of_nonneg_left hx' (show 0 ≤ 2 * ε k ^ 2 by positivity)
      nlinarith only [hsq, hscale, sq_nonneg (ε k * ‖x t‖ - G * δ)]
    have hi (l : ℕ) : Integrable (fun t => ‖v (φ l) t‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm (hv (φ l)).aestronglyMeasurable).mp (hv (φ l))
    have hTemplate := ((hi n).add (hi m)).const_mul (4 * ε k ^ 2)
    have hInt := integral_mono hJL (hTemplate.add (integrable_const (2 * (G * δ) ^ 2))) hpoint
    have hsquared : ‖U n - U m‖ ^ 2 < η ^ 2 := by
      rw [hdist]
      refine hInt.trans_lt ?_
      have he := integral_add hTemplate (integrable_const (2 * (G * δ) ^ 2))
      change (∫ t, 4 * ε k ^ 2 * (‖v (φ n) t‖ ^ 2 + ‖v (φ m) t‖ ^ 2) + 2 * (G * δ) ^ 2 ∂μ) =
        (∫ t, 4 * ε k ^ 2 * (‖v (φ n) t‖ ^ 2 + ‖v (φ m) t‖ ^ 2) ∂μ) + ∫ _ : X, 2 * (G * δ) ^ 2 ∂μ at he
      change (∫ t, 4 * ε k ^ 2 * (‖v (φ n) t‖ ^ 2 + ‖v (φ m) t‖ ^ 2) + 2 * (G * δ) ^ 2 ∂μ) < η ^ 2
      rw [he, integral_const_mul, integral_add (hi n) (hi m), integral_const, smul_eq_mul]
      have hbound := mul_le_mul_of_nonneg_left (add_le_add (henergy (φ n)) (henergy (φ m)))
        (show 0 ≤ 4 * ε k ^ 2 by positivity)
      have hbsmall : μ.real univ * (2 * (G * δ) ^ 2) < η ^ 2 / 2 := by
        calc
          _ = (2 * G ^ 2 * μ.real univ) * δ ^ 2 := by ring
          _ < _ := hδsmall
      nlinarith only [hbound, hk, hbsmall]
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hη.le hsquared
  obtain ⟨W, hlim⟩ := cauchySeq_tendsto_of_complete hCauchy
  exact ⟨φ, W, hφ, hlim⟩

/-- Compactness on a root-chart time interval from the integrated weak
    equation and the strong spatial energy bounds. -/
theorem exists_strongL2_subsequence_of_L43_derivative {V E H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {a b : ℝ}
    {μ : Measure (Icc a b)} [IsFiniteMeasure μ]
    (J : V →L[ℝ] E) (j : E →L[ℝ] H) (hinj : Function.Injective j)
    (hK : IsCompact (closure (J '' Metric.closedBall 0 1))) (v : ℕ → ℝ → V)
    (hv : ∀ n, MemLp (fun t : Icc a b => v n t) 2 μ) {B M D : ℝ}
    (henergy : ∀ n, (∫ t : Icc a b, ‖v n t‖ ^ 2 ∂μ) ≤ B)
    (hsize : ∀ n t, t ∈ Icc a b → ‖J (v n t)‖ ≤ M)
    (g : ℕ → ℝ → H) (hD : 0 ≤ D)
    (hgm : ∀ n, AEStronglyMeasurable (g n) (volume.restrict (Ioc a b)))
    (hg : ∀ n, eLpNorm (g n) (4 / 3) (volume.restrict (Ioc a b)) ≤ ENNReal.ofReal D)
    (hincrement : ∀ n s t, s ∈ Icc a b → t ∈ Icc a b → s ≤ t →
      j (J (v n t)) - j (J (v n s)) = ∫ q in s..t, g n q) :
    ∃ (φ : ℕ → ℕ) (W : Lp E 2 μ), StrictMono φ ∧
      Tendsto (fun n => (J.comp_memLp' (hv (φ n))).toLp (fun t : Icc a b => J (v (φ n) t))) atTop (𝓝 W) :=
  exists_strongL2_subsequence_of_compact_spatial_embedding J j hinj hK (fun n (t : Icc a b) => v n t) hv
    henergy (fun n t => hsize n t t.2)
    (uniformEquicontinuous_of_L43_derivative hD (fun n t => j (J (v n t))) g hgm hg hincrement)

/-- A jointly measurable space-time field and its spatial `L²` slices
    have the same `L²` norm. The slices need only represent the field
    almost everywhere. -/
theorem norm_sq_productLp_eq_of_slices {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {u : X × Y → E} (hu : MemLp u 2 (μ.prod ν)) {v : X → Lp E 2 ν} (hv : MemLp v 2 μ)
    (hslice : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, v x y = u (x, y)) :
    ‖hu.toLp u‖ ^ 2 = ‖hv.toLp v‖ ^ 2 := by
  rw [← integral_sq_norm_lp_eq (hu.toLp u), ← integral_sq_norm_lp_eq (hv.toLp v)]
  calc
    _ = ∫ z, ‖u z‖ ^ 2 ∂(μ.prod ν) := integral_congr_ae (hu.coeFn_toLp.mono fun _ hz => by rw [hz])
    _ = ∫ x, ∫ y, ‖u (x, y)‖ ^ 2 ∂ν ∂μ :=
      integral_prod _ ((memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu)
    _ = ∫ x, ‖v x‖ ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [hslice] with x hx
      rw [← integral_sq_norm_lp_eq (v x)]
      exact integral_congr_ae (hx.mono fun _ hy => congrArg (fun z : E => ‖z‖ ^ 2) hy.symm)
    _ = _ := integral_congr_ae (hv.coeFn_toLp.mono fun _ hz => by rw [hz]) |>.symm

private theorem dist_productLp_eq_of_slices {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {u₁ u₂ : X × Y → E} (hu₁ : MemLp u₁ 2 (μ.prod ν)) (hu₂ : MemLp u₂ 2 (μ.prod ν))
    {v₁ v₂ : X → Lp E 2 ν} (hv₁ : MemLp v₁ 2 μ) (hv₂ : MemLp v₂ 2 μ)
    (hslice₁ : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, v₁ x y = u₁ (x, y))
    (hslice₂ : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, v₂ x y = u₂ (x, y)) :
    dist (hu₁.toLp u₁) (hu₂.toLp u₂) = dist (hv₁.toLp v₁) (hv₂.toLp v₂) := by
  have hslice : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, (v₁ - v₂) x y = (u₁ - u₂) (x, y) := by
    filter_upwards [hslice₁, hslice₂] with x h₁ h₂
    filter_upwards [Lp.coeFn_sub (v₁ x) (v₂ x), h₁, h₂] with y hz hz₁ hz₂
    change (v₁ x - v₂ x) y = (u₁ (x, y) - u₂ (x, y))
    change (v₁ x - v₂ x) y = v₁ x y - v₂ x y at hz
    rw [hz, hz₁, hz₂]
  have hsq := norm_sq_productLp_eq_of_slices (hu₁.sub hu₂) (hv₁.sub hv₂) hslice
  rw [MemLp.toLp_sub hu₁ hu₂, MemLp.toLp_sub hv₁ hv₂] at hsq
  rw [dist_eq_norm, dist_eq_norm]
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans ((congrArg Real.sqrt hsq).trans (Real.sqrt_sq (norm_nonneg _)))

set_option maxHeartbeats 650000 in
/-- Compactness of the spatial slices and the weak derivative estimate
    give strong convergence in the product measure of a root cylinder. -/
theorem exists_strongL2_product_subsequence_of_L43_derivative {Y V E H : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {a b : ℝ}
    {μ : Measure (Icc a b)} [IsFiniteMeasure μ] {ν : Measure Y} [SFinite ν]
    (J : V →L[ℝ] Lp E 2 ν) (j : Lp E 2 ν →L[ℝ] H) (hinj : Function.Injective j)
    (hK : IsCompact (closure (J '' Metric.closedBall 0 1))) (v : ℕ → ℝ → V)
    (hv : ∀ n, MemLp (fun t : Icc a b => v n t) 2 μ) {B M D : ℝ}
    (henergy : ∀ n, (∫ t : Icc a b, ‖v n t‖ ^ 2 ∂μ) ≤ B)
    (hsize : ∀ n t, t ∈ Icc a b → ‖J (v n t)‖ ≤ M)
    (g : ℕ → ℝ → H) (hD : 0 ≤ D)
    (hgm : ∀ n, AEStronglyMeasurable (g n) (volume.restrict (Ioc a b)))
    (hg : ∀ n, eLpNorm (g n) (4 / 3) (volume.restrict (Ioc a b)) ≤ ENNReal.ofReal D)
    (hincrement : ∀ n s t, s ∈ Icc a b → t ∈ Icc a b → s ≤ t →
      j (J (v n t)) - j (J (v n s)) = ∫ q in s..t, g n q)
    (u : ℕ → (Icc a b) × Y → E) (hu : ∀ n, MemLp (u n) 2 (μ.prod ν))
    (hslice : ∀ n, ∀ᵐ (t : Icc a b) ∂μ, ∀ᵐ y ∂ν, J (v n t) y = u n (t, y)) :
    ∃ (φ : ℕ → ℕ) (W : Lp E 2 (μ.prod ν)), StrictMono φ ∧
      Tendsto (fun n => (hu (φ n)).toLp (u (φ n))) atTop (𝓝 W) := by
  obtain ⟨φ, Z, hφ, hZ⟩ := exists_strongL2_subsequence_of_L43_derivative J j hinj hK v hv
    henergy hsize g hD hgm hg hincrement
  let U (n : ℕ) := (hu (φ n)).toLp (u (φ n))
  have hCauchy : CauchySeq U := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hZ.cauchySeq ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    change dist ((hu (φ m)).toLp (u (φ m))) ((hu (φ n)).toLp (u (φ n))) < ε
    rw [dist_productLp_eq_of_slices (hu (φ m)) (hu (φ n))
      (J.comp_memLp' (hv (φ m))) (J.comp_memLp' (hv (φ n))) (hslice (φ m)) (hslice (φ n))]
    exact hN m hm n hn
  obtain ⟨W, hW⟩ := cauchySeq_tendsto_of_complete hCauchy
  exact ⟨φ, W, hφ, hW⟩

/-- If compactness on each fixed cylinder survives passage to any
    subsequence, one diagonal subsequence converges on all cylinders. -/
theorem exists_diagonal_subsequence_of_local_limits {E : ℕ → Type*} [∀ k, TopologicalSpace (E k)]
    (U : ℕ → (k : ℕ) → E k)
    (hlocal : ∀ k (s : ℕ → ℕ), StrictMono s → ∃ p : ℕ → ℕ, StrictMono p ∧ ∃ w : E k,
      Tendsto (fun n => U (s (p n)) k) atTop (𝓝 w)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ W : (k : ℕ) → E k,
      ∀ k, Tendsto (fun n => U (φ n) k) atTop (𝓝 (W k)) := by
  classical
  let Subsequence := {s : ℕ → ℕ // StrictMono s}
  have hchoice (k : ℕ) (s : Subsequence) := hlocal k s.1 s.2
  choose step hmono w hlim using hchoice
  let σ : ℕ → Subsequence := Nat.rec ⟨id, strictMono_id⟩
    (fun k s => ⟨s.1 ∘ step k s, s.2.comp (hmono k s)⟩)
  have hσ (k n : ℕ) : (σ (k + 1)).1 n = (σ k).1 (step k (σ k) n) := rfl
  have hpos (s : ℕ → ℕ) (hs : StrictMono s) (n : ℕ) : n ≤ s n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (hs (Nat.lt_succ_self n)))
  let φ (n : ℕ) := (σ (n + 1)).1 n
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun n => by
    change (σ (n + 1)).1 n < (σ (n + 1 + 1)).1 (n + 1)
    rw [hσ]
    exact (σ (n + 1)).2 ((Nat.lt_succ_self n).trans_le (hpos _ (hmono (n + 1) (σ (n + 1))) _))
  have hnest (k d q : ℕ) : ∃ m ≥ q, (σ (k + d)).1 q = (σ k).1 m := by
    induction d generalizing q with
    | zero => exact ⟨q, le_rfl, rfl⟩
    | succ d ih =>
      obtain ⟨m, hm, he⟩ := ih (step (k + d) (σ (k + d)) q)
      refine ⟨m, (hpos _ (hmono (k + d) (σ (k + d))) _).trans hm, ?_⟩
      exact (hσ (k + d) q).trans he
  refine ⟨φ, hφ, (fun k => w k (σ k)), ?_⟩
  intro k
  have hW : Tendsto (fun n => U ((σ (k + 1)).1 n) k) atTop (𝓝 (w k (σ k))) := hlim k (σ k)
  apply tendsto_def.mpr
  intro S hS
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hW.eventually_mem hS)
  refine eventually_atTop.mpr ⟨max N k, fun n hn => ?_⟩
  obtain ⟨m, hm, he⟩ := hnest (k + 1) (n - k) n
  have he' : φ n = (σ (k + 1)).1 m := by
    have hindex : k + 1 + (n - k) = n + 1 := by have hkn := (le_max_right N k).trans hn; omega
    rw [hindex] at he
    exact he
  change U (φ n) k ∈ S
  rw [he']
  exact hN m (((le_max_left N k).trans hn).trans hm)

/-- Restrict an `L²` class along a dominated measure. -/
noncomputable def restrictL2 {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ ν : Measure X} (h : μ ≤ ν) (f : Lp E 2 ν) : Lp E 2 μ :=
  ((Lp.memLp f).mono_measure h).toLp f

theorem restrictL2_ae {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ ν : Measure X} (h : μ ≤ ν) (f : Lp E 2 ν) : ∀ᵐ x ∂μ, restrictL2 h f x = f x :=
  ((Lp.memLp f).mono_measure h).coeFn_toLp

theorem continuous_restrictL2 {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ ν : Measure X} (h : μ ≤ ν) : Continuous (restrictL2 (E := E) h) := by
  apply (LipschitzWith.of_dist_le_mul (K := 1) ?_).continuous
  intro f g
  let H := (Lp.memLp (f - g)).mono_measure h
  have hsub : restrictL2 h f - restrictL2 h g = H.toLp (f - g : Lp E 2 ν) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (restrictL2 h f) (restrictL2 h g), restrictL2_ae h f, restrictL2_ae h g,
      H.coeFn_toLp, ae_mono h (Lp.coeFn_sub f g)] with x hfg hf hg hH hdiff
    change (restrictL2 h f - restrictL2 h g) x = restrictL2 h f x - restrictL2 h g x at hfg
    change (f - g) x = f x - g x at hdiff
    rw [hfg, hf, hg, hH, hdiff]
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, hsub, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_lt_top (f - g)).ne (eLpNorm_mono_measure _ h)

/-- Compatible `L²` classes on an increasing family of measurable sets
    have one strongly measurable representative on all the sets. -/
theorem exists_stronglyMeasurable_of_compatible_L2_exhaustion {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E]
    (μ : Measure X) (A : ℕ → Set X) (hmeas : ∀ k, MeasurableSet (A k))
    (W : ∀ k, Lp E 2 (μ.restrict (A k)))
    (hcompat : ∀ l k, l ≤ k → ∀ᵐ x ∂μ.restrict (A l), W l x = W k x) :
    ∃ U : X → E, StronglyMeasurable U ∧ ∀ k, (W k : X → E) =ᵐ[μ.restrict (A k)] U := by
  classical
  let U (x : X) := if h : ∃ k, x ∈ A k then W (Nat.find h) x else 0
  have hWae (k : ℕ) : ∀ᵐ x ∂μ.restrict (A k), W k x = U x := by
    have hall : ∀ᵐ x ∂μ, ∀ l : ℕ, l ≤ k → x ∈ A l → W l x = W k x := by
      apply ae_all_iff.mpr
      intro l
      by_cases hlk : l ≤ k
      · exact (ae_imp_of_ae_restrict (hcompat l k hlk)).mono fun _ hl _ hxl => hl hxl
      · exact ae_of_all μ fun _ h => (hlk h).elim
    filter_upwards [ae_restrict_mem (hmeas k), ae_restrict_of_ae hall] with x hx he
    have hex : ∃ l, x ∈ A l := ⟨k, hx⟩
    have hfind : Nat.find hex ≤ k := Nat.find_min' hex hx
    rw [show U x = W (Nat.find hex) x by simp only [U, dif_pos hex]]
    exact (he (Nat.find hex) hfind (Nat.find_spec hex)).symm
  have hU : AEStronglyMeasurable U (μ.restrict (⋃ k, A k)) :=
    aestronglyMeasurable_iUnion_iff.mpr fun k => (Lp.aestronglyMeasurable (W k)).congr (hWae k)
  exact ⟨hU.mk U, hU.stronglyMeasurable_mk, fun k => Filter.EventuallyEq.trans (hWae k)
    (ae_mono (Measure.restrict_mono_set _ (subset_iUnion A k)) hU.ae_eq_mk)⟩

set_option maxHeartbeats 800000 in
/-- Strong `L²` limits of a single sequence on nested cylinders agree on
    their overlaps and define one field on the exhaustion. -/
theorem exists_diag_L2_field_on_exhaustion {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) (A : ℕ → Set X) (hA : Monotone A) (hmeas : ∀ k, MeasurableSet (A k))
    (u : ℕ → X → E) (hu : ∀ n k, MemLp (u n) 2 (μ.restrict (A k)))
    (hlocal : ∀ k (s : ℕ → ℕ), StrictMono s →
      ∃ p : ℕ → ℕ, StrictMono p ∧ ∃ W : Lp E 2 (μ.restrict (A k)),
        Tendsto (fun n => (hu (s (p n)) k).toLp (u (s (p n)))) atTop (𝓝 W)) :
    ∃ (φ : ℕ → ℕ) (U : X → E), StrictMono φ ∧
      ∃ hU : ∀ k, MemLp U 2 (μ.restrict (A k)),
        ∀ k, Tendsto (fun n => (hu (φ n) k).toLp (u (φ n))) atTop (𝓝 ((hU k).toLp U)) := by
  classical
  obtain ⟨φ, hφ, W, hW⟩ := exists_diagonal_subsequence_of_local_limits (fun n k => (hu n k).toLp (u n)) hlocal
  have hcompat (l k : ℕ) (hlk : l ≤ k) : ∀ᵐ x ∂μ.restrict (A l), W l x = W k x := by
    have hμ : μ.restrict (A l) ≤ μ.restrict (A k) := Measure.restrict_mono_set _ (hA hlk)
    have hR := ((continuous_restrictL2 hμ).tendsto (W k)).comp (hW k)
    have heq : W l = restrictL2 hμ (W k) := by
      refine tendsto_nhds_unique_of_eventuallyEq (hW l) hR (Eventually.of_forall fun n => ?_)
      apply Lp.ext
      filter_upwards [(hu (φ n) l).coeFn_toLp, restrictL2_ae hμ ((hu (φ n) k).toLp (u (φ n))),
        ae_mono hμ (hu (φ n) k).coeFn_toLp] with x hx hR' hx'
      exact hx.trans (hR'.trans hx').symm
    exact (restrictL2_ae hμ (W k)).mono fun x hx => (congrArg (fun f : Lp E 2 (μ.restrict (A l)) => f x) heq).trans hx
  obtain ⟨U, _, hWae⟩ := exists_stronglyMeasurable_of_compatible_L2_exhaustion μ A hmeas W hcompat
  have hU (k : ℕ) : MemLp U 2 (μ.restrict (A k)) :=
    ⟨(Lp.aestronglyMeasurable (W k)).congr (hWae k), by
      rw [← eLpNorm_congr_ae (hWae k)]
      exact Lp.eLpNorm_lt_top (W k)⟩
  refine ⟨φ, U, hφ, hU, fun k => ?_⟩
  have hEq : (hU k).toLp U = W k := Lp.ext ((hU k).coeFn_toLp.trans (Filter.EventuallyEq.symm (hWae k)))
  rw [hEq]
  exact hW k

/-- A terminal detector with a common time modulus forces a nonzero
    space-time limit. The modulus turns the terminal lower bound into
    a lower bound on an open time neighborhood of positive measure. -/
theorem strongL2_limit_ne_zero_of_terminal_detector {X E : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (u : ℕ → Lp E 2 μ) (U : Lp E 2 μ) (hu : Tendsto u atTop (𝓝 U))
    (detector : E →L[ℝ] ℝ) (d : ℕ → X → ℝ) (hd : ∀ n, ∀ᵐ t ∂μ, d n t = detector (u n t))
    (hmod : UniformEquicontinuous d) (t₀ : X) {c : ℝ} (hc : 0 < c)
    (hHit : ∀ n, c ≤ |d n t₀|) : U ≠ 0 := by
  obtain ⟨r, hr, htime⟩ := Metric.uniformEquicontinuous_iff.mp hmod (c / 2) (half_pos hc)
  let I := Metric.ball t₀ r
  have hI : MeasurableSet I := Metric.isOpen_ball.measurableSet
  have hpos : 0 < μ I := Metric.measure_ball_pos μ t₀ hr
  have hμ : 0 < μ.real I := ENNReal.toReal_pos hpos.ne' (measure_ne_top μ I)
  let C := ‖detector‖ + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  let R := (c / 2) / C
  have hR : 0 < R := div_pos (half_pos hc) hC
  have htest (n : ℕ) (t : X) (ht : t ∈ I) : c / 2 ≤ |d n t| := by
    have hdiff : |d n t₀ - d n t| < c / 2 := by
      have ht' : dist t₀ t < r := by rw [dist_comm]; exact ht
      simpa only [Real.dist_eq] using htime t₀ t ht' n
    have hsum := abs_add_le (d n t₀ - d n t) (d n t)
    rw [sub_add_cancel] at hsum
    linarith only [hHit n, hsum, hdiff]
  have hnorm (n : ℕ) : μ.real I * R ^ 2 ≤ ‖u n‖ ^ 2 := by
    have hconst : Integrable (fun _ : X => R ^ 2) μ := integrable_const _
    have hInt := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (u n))).mp (Lp.memLp (u n))
    have hmono : (∫ t, I.indicator (fun _ => R ^ 2) t ∂μ) ≤ ∫ t, ‖u n t‖ ^ 2 ∂μ := by
      refine integral_mono_ae (hconst.indicator hI) hInt ?_
      filter_upwards [hd n] with t ht
      by_cases hIt : t ∈ I
      · rw [indicator_of_mem hIt]
        apply pow_le_pow_left₀ hR.le
        apply (div_le_iff₀ hC).mpr
        have hb := htest n t hIt
        rw [ht, ← Real.norm_eq_abs] at hb
        calc
          _ ≤ ‖detector (u n t)‖ := hb
          _ ≤ ‖detector‖ * ‖u n t‖ := detector.le_opNorm _
          _ ≤ C * ‖u n t‖ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
          _ = _ := mul_comm _ _
      · rw [indicator_of_notMem hIt]
        exact sq_nonneg _
    rw [integral_indicator hI, setIntegral_const, smul_eq_mul, integral_sq_norm_lp_eq] at hmono
    exact hmono
  intro hzero
  have hlim : Tendsto (fun n => ‖u n‖ ^ 2) atTop (𝓝 (‖U‖ ^ 2)) := hu.norm.pow 2
  have hend : μ.real I * R ^ 2 ≤ ‖U‖ ^ 2 := isClosed_Ici.mem_of_tendsto hlim (Eventually.of_forall hnorm)
  rw [hzero, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hend
  exact (mul_pos hμ (sq_pos_of_pos hR)).not_ge hend

private theorem memLp_product_of_slices {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] {μ : Measure X} {ν : Measure Y} [SFinite ν]
    {U : X × Y → E} (hU : AEStronglyMeasurable U (μ.prod ν))
    {v : X → Lp E 2 ν} (hv : MemLp v 2 μ)
    (hrep : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, v t x = U (t, x)) : MemLp U 2 (μ.prod ν) := by
  let f (z : X × Y) := ‖U z‖ ^ 2
  have hf : AEStronglyMeasurable f (μ.prod ν) := hU.norm.pow 2
  refine (memLp_two_iff_integrable_sq_norm hU).mpr ((integrable_prod_iff hf).mpr ⟨?_, ?_⟩)
  · filter_upwards [hrep] with t ht
    exact ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (v t))).mp (Lp.memLp (v t))).congr
      (ht.mono fun _ hx => congrArg (fun a : E => ‖a‖ ^ 2) hx)
  · refine ((memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv).congr ?_
    filter_upwards [hrep] with t ht
    rw [← integral_sq_norm_lp_eq (v t)]
    apply integral_congr_ae
    filter_upwards [ht] with x hx
    change ‖v t x‖ ^ 2 = ‖‖U (t, x)‖ ^ 2‖
    rw [hx, Real.norm_of_nonneg (sq_nonneg _)]

/-- A jointly measurable field lies in product `L²` when its represented
    spatial slices lie in Bochner `L²` in the first variable. -/
theorem memLp_product_of_represented_slices {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] {μ : Measure X} {ν : Measure Y} [SFinite ν]
    {U : X × Y → E} (hU : AEStronglyMeasurable U (μ.prod ν))
    {v : X → Lp E 2 ν} (hv : MemLp v 2 μ)
    (hrep : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, v t x = U (t, x)) : MemLp U 2 (μ.prod ν) :=
  memLp_product_of_slices hU hv hrep

/-- Uniform convergence of spatial `L²` snapshots on a finite time strip
    gives strong `L²` convergence of their jointly measurable fields. -/
theorem exists_productL2_limit_of_uniform_snapshots {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [SFinite ν]
    {I : Set X} (hI : ∀ᵐ t ∂μ, t ∈ I)
    {v : ℕ → X → Lp E 2 ν} {V : X → Lp E 2 ν} (hv : ∀ n, MemLp (v n) 2 μ) (hV : MemLp V 2 μ)
    {U : ℕ → X × Y → E} {W : X × Y → E}
    (hU : ∀ n, AEStronglyMeasurable (U n) (μ.prod ν)) (hW : AEStronglyMeasurable W (μ.prod ν))
    (hrep : ∀ n, ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, v n t x = U n (t, x))
    (hrepW : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, V t x = W (t, x)) (hconv : TendstoUniformlyOn v V atTop I) :
    ∃ (p : ℕ → Lp E 2 (μ.prod ν)) (q : Lp E 2 (μ.prod ν)),
      (∀ n, (p n : X × Y → E) =ᵐ[μ.prod ν] U n) ∧
      (q : X × Y → E) =ᵐ[μ.prod ν] W ∧ Tendsto p atTop (𝓝 q) := by
  have hp n := memLp_product_of_slices (hU n) (hv n) (hrep n)
  have hq := memLp_product_of_slices hW hV hrepW
  refine ⟨fun n => (hp n).toLp (U n), hq.toLp W, fun n => (hp n).coeFn_toLp, hq.coeFn_toLp, ?_⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hsmall⟩ := exists_small_positive_for_quadratic (C := μ.real univ) (pow_pos hε 2)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hconv δ hδ] with n hn
  rw [dist_productLp_eq_of_slices (hp n) hq (hv n) hV (hrep n) hrepW, dist_eq_norm, ← MemLp.toLp_sub]
  apply lt_of_pow_lt_pow_left₀ 2 hε.le
  rw [← integral_sq_norm_lp_eq]
  have hbound : (∫ t, ‖((hv n).sub hV).toLp (v n - V) t‖ ^ 2 ∂μ) ≤ ∫ _ : X, δ ^ 2 ∂μ := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) (integrable_const _) ?_
    filter_upwards [((hv n).sub hV).coeFn_toLp, hI] with t ht hIt
    rw [ht]
    apply pow_le_pow_left₀ (norm_nonneg _)
    simpa only [Pi.sub_apply, dist_eq_norm, norm_sub_rev] using (hn t hIt).le
  exact hbound.trans_lt (by simpa only [integral_const, smul_eq_mul] using hsmall)

end NavierStokes
