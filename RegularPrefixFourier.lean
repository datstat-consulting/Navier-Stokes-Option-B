import LocalModesFromData
import PeriodicTime

/-!
# Uniform Fourier tails on a regular prefix

Smoothness on a compact spacetime box bounds each spatial derivative uniformly
in time. Integration by parts gives a common summable majorant for the weighted
Fourier coefficients of all the time slices in the box.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NavierStokes

private noncomputable def iteratedSpacePartialBefore (T : ℝ) (i : Fin 3) :
    ℕ → (Spacetime → ℂ) → Spacetime → ℂ
  | 0, f => f
  | n + 1, f => fun z => spacePartial i (iteratedSpacePartialBefore T i n f) z (before T)

private theorem smooth_iteratedSpacePartialBefore {T : ℝ} {f : Spacetime → ℂ}
    (hf : ContDiffOn ℝ ∞ f (before T)) (i : Fin 3) (n : ℕ) :
    ContDiffOn ℝ ∞ (iteratedSpacePartialBefore T i n f) (before T) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact smooth_spacePartial_before ih i

private theorem iteratedSpacePartialBefore_slice {T t : ℝ} {f : Spacetime → ℂ}
    (hf : ContDiffOn ℝ ∞ f (before T)) (ht : t ∈ Ico 0 T) (i : Fin 3) (n : ℕ) :
    (fun x => iteratedSpacePartialBefore T i n f (x, t)) =
      iteratedCoordinateDerivative i n (fun x => f (x, t)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hD := (smooth_iteratedSpacePartialBefore hf i n).differentiableOn (by simp)
    funext x
    change spacePartial i (iteratedSpacePartialBefore T i n f) (x, t) (before T) =
      fderiv ℝ (iteratedCoordinateDerivative i n (fun y => f (y, t))) x (basis i)
    rw [← ih, (space_slice_hasFDerivAt hD ht x).fderiv]
    rfl

private theorem exists_integral_norm_bound_on_prefix {T b : ℝ} {f : Spacetime → ℂ}
    (hf : ContDiffOn ℝ ∞ f (before T)) (hb : b < T) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ Icc 0 b, (∫ x in unitCell, ‖f (x, t)‖) ≤ C := by
  have hreg : Icc (0 : ℝ) b ⊆ Ico 0 T := fun _ ht => ⟨ht.1, ht.2.trans_lt hb⟩
  have hbox : unitCell ×ˢ Icc 0 b ⊆ before T := fun z hz => (mem_before z T).mpr (hreg hz.2)
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hf.continuousOn.mono hbox)
  let C := max K 0
  have hvol : volume.real unitCell = 1 := by
    simp [unitCell, Measure.real, Real.volume_Icc_pi]
  refine ⟨C, le_max_right _ _, fun t ht => ?_⟩
  have hF : IntegrableOn (fun x => ‖f (x, t)‖) unitCell :=
    (smooth_space_slice hf (hreg ht)).continuous.norm.continuousOn.integrableOn_compact isCompact_Icc
  have hC : IntegrableOn (fun _ : Space => C) unitCell :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  have hInt := setIntegral_mono_on hF hC measurableSet_Icc
    (fun x hx => (hK (x, t) ⟨hx, ht⟩).trans (le_max_left _ _))
  simpa only [setIntegral_const, hvol, one_smul] using hInt

theorem uniformFourierDecayOn_of_smooth_periodic_prefix {T b : ℝ} {u : Velocity}
    (hu : ContDiffOn ℝ ∞ u (before T)) (hper : SpatiallyPeriodic u (before T)) (hb : b < T) :
    UniformFourierDecayOn (Icc 0 b) (fun t => velocityFourierCoeff (fun x => u (x, t))) := by
  intro p
  let f (i : Fin 3) (z : Spacetime) := complexifyVelocity (u z) i
  have hf (i : Fin 3) : ContDiffOn ℝ ∞ (f i) (before T) :=
    ((contDiff_apply ℝ ℂ i).comp complexifyVelocity.contDiff).comp_contDiffOn hu
  choose A hA₀ hA using fun i => exists_integral_norm_bound_on_prefix (hf i) hb
  choose D hD₀ hD using fun (i j : Fin 3) =>
    exists_integral_norm_bound_on_prefix (smooth_iteratedSpacePartialBefore (hf i) j p) hb
  let K (i : Fin 3) := (4 : ℝ) ^ p * (A i + (∑ j, D i j) / (2 * Real.pi) ^ p)
  have hK (i : Fin 3) : 0 ≤ K i := by
    have hsum : 0 ≤ ∑ j, D i j := Finset.sum_nonneg fun j _ => hD₀ i j
    dsimp [K]
    exact mul_nonneg (by positivity) (add_nonneg (hA₀ i) (div_nonneg hsum (by positivity)))
  refine ⟨∑ i, K i, Finset.sum_nonneg fun i _ => hK i, fun t ht k => ?_⟩
  have ht' : t ∈ Ico 0 T := ⟨ht.1, ht.2.trans_lt hb⟩
  let c := velocityFourierCoeff (fun x => u (x, t))
  have htp (x : Space) (j : Fin 3) :
      complexifyVelocity (u (x + basis j, t)) = complexifyVelocity (u (x, t)) :=
    congrArg complexifyVelocity (hper (x, t) ((mem_before (x, t) T).mpr ht') j)
  have hcomp (i : Fin 3) : periodicFourierCoeff (fun x => f i (x, t)) k = c k i :=
    periodicFourierCoeff_component
      (complexifyVelocity.continuous.comp (smooth_space_slice hu ht').continuous) htp k i
  have hck (i : Fin 3) : waveWeight p k * ‖c k i‖ ≤ K i := by
    rw [← hcomp i]
    have hbound := periodicFourierCoeff_weight_le (smooth_space_slice (hf i) ht')
      (fun x j => congrFun (htp x j) i) p k
    apply hbound.trans
    have hd (j : Fin 3) : (∫ x in unitCell, ‖iteratedCoordinateDerivative j p (fun y => f i (y, t)) x‖) ≤ D i j := by
      rw [← iteratedSpacePartialBefore_slice (hf i) ht' j p]
      exact hD i j t ht
    exact mul_le_mul_of_nonneg_left (add_le_add (hA i t ht)
      (div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => hd j) (by positivity))) (by positivity)
  have hnorm : ‖c k‖ ≤ ∑ i, ‖c k i‖ :=
    (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg (c k i))).mpr
      (fun i => Finset.single_le_sum (fun j _ => norm_nonneg (c k j)) (Finset.mem_univ i))
  calc
    _ ≤ waveWeight p k * (∑ i, ‖c k i‖) := mul_le_mul_of_nonneg_left hnorm (waveWeight_nonneg p k)
    _ = ∑ i, waveWeight p k * ‖c k i‖ := Finset.mul_sum _ _ _
    _ ≤ ∑ i, K i := Finset.sum_le_sum fun i _ => hck i

theorem SolvesOn.exists_small_weighted_tail_on_prefix {T b ν : ℝ} {u₀ : Space → Space}
    {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p) (hb : b < T)
    (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : Finset WaveVector, ∀ t ∈ Icc 0 b,
      (∑' k : {k // k ∉ Q}, waveWeight m k * ‖velocityFourierCoeff (fun x => u (x, t)) k‖) < ε := by
  obtain ⟨g, hg, _, hdom⟩ :=
    (uniformFourierDecayOn_of_smooth_periodic_prefix hu.velocitySmooth hu.velocityPeriodic hb).summable_majorant m
  let total := ∑' k, g k
  have hsum : Tendsto (fun Q : Finset WaveVector => ∑ k ∈ Q, g k) atTop (𝓝 total) := hg.hasSum
  obtain ⟨Q, hQ⟩ := (hsum.eventually (eventually_gt_nhds (sub_lt_self total hε))).exists
  have hsplit := hg.sum_add_tsum_subtype_compl Q
  have htail : (∑' k : {k // k ∉ Q}, g k) < ε := by
    change total - ε < ∑ k ∈ Q, g k at hQ
    change (∑ k ∈ Q, g k) + (∑' k : {k // k ∉ Q}, g k) = total at hsplit
    linarith
  refine ⟨Q, fun t ht => ?_⟩
  let a (k : {k // k ∉ Q}) := waveWeight m k * ‖velocityFourierCoeff (fun x => u (x, t)) k‖
  have hgm : Summable (fun k : {k // k ∉ Q} => g k.1) := hg.comp_injective Subtype.val_injective
  have hle (k : {k // k ∉ Q}) : a k ≤ g k.1 := hdom t ht k
  have ha : Summable a := hgm.of_nonneg_of_le (fun k => mul_nonneg (waveWeight_nonneg m k) (norm_nonneg _))
    hle
  exact (ha.tsum_le_tsum hle hgm).trans_lt htail

theorem SolvesOn.eventually_small_weighted_waveBox_tail {T b ν : ℝ} {u₀ : Space → Space}
    {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p) (hb : b < T)
    (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ t ∈ Icc 0 b,
      (∑' k : {k // k ∉ waveBox N}, waveWeight m k * ‖velocityFourierCoeff (fun x => u (x, t)) k‖) < ε := by
  obtain ⟨Q, hQ⟩ := hu.exists_small_weighted_tail_on_prefix hb m hε
  obtain ⟨_, _, hsum⟩ :=
    (uniformFourierDecayOn_of_smooth_periodic_prefix hu.velocitySmooth hu.velocityPeriodic hb).uniform_moment m
  have hcover : ∀ᶠ N in atTop, ∀ k ∈ Q, k ∈ waveBox N :=
    (eventually_all_finset Q).mpr fun k _ => eventually_mem_waveBox k
  filter_upwards [hcover] with N hN t ht
  let a := fun k : WaveVector => waveWeight m k * ‖velocityFourierCoeff (fun x => u (x, t)) k‖
  have ha : Summable a := (hsum t ht).1
  let e (k : {k // k ∉ waveBox N}) : {k // k ∉ Q} := ⟨k, fun hk => k.2 (hN k hk)⟩
  have he : Function.Injective e := fun _ _ heq =>
    Subtype.ext (congrArg (fun k : {k // k ∉ Q} => k.1) heq)
  have hle : (∑' k : {k // k ∉ waveBox N}, a k.1) ≤ ∑' k : {k // k ∉ Q}, a k.1 :=
    Summable.tsum_le_tsum_of_inj e he (fun k _ => mul_nonneg (waveWeight_nonneg m k) (norm_nonneg _))
      (fun _ => le_rfl) (ha.comp_injective Subtype.val_injective) (ha.comp_injective Subtype.val_injective)
  exact hle.trans_lt (hQ t ht)

/-- A fixed positive weighted-tail threshold cannot be crossed at sufficiently high
    frequencies on any compact regular time interval. -/
theorem SolvesOn.finite_event_prefix_of_tail_floor {V : Type*} {T b ν floor : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hb : b < T) (hfloor : 0 < floor) (m : ℕ) (time : V → ℝ) (frequency : V → ℕ)
    (htime : ∀ v, 0 ≤ time v) (hfinite : ∀ N, {v | frequency v ≤ N}.Finite)
    (hfloorHit : ∀ v, floor ≤ ∑' k : {k // k ∉ waveBox (frequency v)},
      waveWeight m k * ‖velocityFourierCoeff (fun x => u (x, time v)) k‖) :
    {v | time v ≤ b}.Finite := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually_small_weighted_waveBox_tail hb m hfloor)
  refine (hfinite N).subset ?_
  intro v hv
  change time v ≤ b at hv
  change frequency v ≤ N
  by_contra! hfreq
  exact (not_lt_of_ge (hfloorHit v)) (hN _ hfreq.le _ ⟨htime v, hv⟩)

end NavierStokes
