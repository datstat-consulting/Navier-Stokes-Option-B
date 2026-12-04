import RootPacketRealProjection
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

private theorem exists_measurable_pointwiseLimit
    (f : ℕ → V × ℝ → C³) (hf : ∀ n, Measurable (f n)) :
    ∃ F : V × ℝ → C³, Measurable F ∧
      ∀ z, (∃ l, Tendsto (fun n => f n z) atTop (𝓝 l)) →
        Tendsto (fun n => f n z) atTop (𝓝 (F z)) := by
  classical
  let good := {z : V × ℝ | ∃ l, Tendsto (fun n => f n z) atTop (𝓝 l)}
  have hgood : MeasurableSet good := measurableSet_exists_tendsto hf
  let F (z : V × ℝ) : C³ :=
    if h : ∃ l, Tendsto (fun n => f n z) atTop (𝓝 l) then h.choose else 0
  have hLim (z : V × ℝ) (hz : z ∈ good) : Tendsto (fun n => f n z) atTop (𝓝 (F z)) := by
    have h : ∃ l, Tendsto (fun n => f n z) atTop (𝓝 l) := hz
    dsimp only [F]
    rw [dif_pos h]
    exact h.choose_spec
  refine ⟨F, ?_, hLim⟩
  apply measurable_of_tendsto_metrizable (f := fun n => good.piecewise (f n) (fun _ => 0))
    (fun n => (hf n).piecewise hgood measurable_const)
  apply tendsto_pi_nhds.mpr
  intro z
  by_cases hz : z ∈ good
  · simpa only [piecewise_eq_of_mem _ _ _ hz] using hLim z hz
  · have hzero : F z = 0 := dif_neg hz
    simpa only [piecewise_eq_of_notMem _ _ _ hz, hzero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : C³)) atTop (𝓝 0))

set_option maxHeartbeats 3200000 in
/-- One measurable physical velocity represents the real ancient limit
    on every time slice. Uniform convergence on expanding strips allows
    one accelerated sequence to work at each fixed time. -/
theorem exists_measurable_ancientVelocity_of_uniform_snapshots
    (snapshots : ℕ → ℝ → Packet) (u : ℝ → Packet) (w : ℕ → Velocity)
    (hw : ∀ n, Measurable (w n))
    (hconv : ∀ k : ℕ, TendstoUniformlyOn snapshots u atTop (Icc (-(k : ℝ)) 0))
    (hrep : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ t ∈ Icc (-(k : ℝ)) 0, ∀ᵐ x ∂vol,
      snapshots n t x = complexAffineVelocity (w n (chart x, t)))
    (hreal : ∀ t ≤ 0, rootPacketRealProjection (u t) = u t) :
    ∃ W : Velocity, Measurable W ∧
      ∀ t ≤ 0, ∀ᵐ x ∂vol, u t x = complexAffineVelocity (W (chart x, t)) := by
  classical
  let d (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n
  have hd (n : ℕ) : 0 < d n := pow_pos (by norm_num) _
  have hAnti : Antitone d := by
    intro n m hnm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    dsimp only [d]
    rw [pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have hFast (k : ℕ) : ∃ n,
      (∀ t ∈ Icc (-(k : ℝ)) 0, dist (snapshots n t) (u t) < d k) ∧
      (∀ t ∈ Icc (-(k : ℝ)) 0, ∀ᵐ x ∂vol, snapshots n t x = complexAffineVelocity (w n (chart x, t))) := by
    obtain ⟨n, hDist, hRep⟩ :=
      ((Metric.tendstoUniformlyOn_iff.mp (hconv k) (d k) (hd k)).and (hrep k)).exists
    exact ⟨n, fun t ht => by rw [dist_comm]; exact hDist t ht, hRep⟩
  choose N hN using hFast
  let f (n : ℕ) (z : V × ℝ) := complexAffineVelocity (w (N n) (chart z.1, z.2))
  have hf (n : ℕ) : Measurable (f n) :=
    complexAffineVelocityCLM.continuous.measurable.comp
      ((hw (N n)).comp ((chart.continuous.measurable.comp measurable_fst).prodMk measurable_snd))
  obtain ⟨F, hF, hLim⟩ := exists_measurable_pointwiseLimit f hf
  let W : Velocity := fun z => complexPacketRealVelocity (F (chart.symm z.1, z.2))
  have hW : Measurable W := complexPacketRealVelocity.continuous.measurable.comp
    (hF.comp ((chart.symm.continuous.measurable.comp measurable_fst).prodMk measurable_snd))
  refine ⟨W, hW, ?_⟩
  intro t ht
  obtain ⟨k, hk⟩ := exists_nat_ge (-t)
  let idx (n : ℕ) := max k n
  have hidx : Tendsto idx atTop atTop := tendsto_atTop_atTop.mpr fun j =>
    ⟨j, fun n hn => hn.trans (le_max_right k n)⟩
  have hwindow (n : ℕ) : t ∈ Icc (-(idx n : ℝ)) 0 := by
    refine ⟨neg_le.mp (hk.trans ?_), ht⟩
    exact_mod_cast le_max_left k n
  let v (n : ℕ) := snapshots (N (idx n)) t
  let g (n : ℕ) (x : V) := f (idx n) (x, t)
  have hg (n : ℕ) : AEStronglyMeasurable (g n) vol :=
    ((hf (idx n)).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hv (n : ℕ) : (g n : V → C³) =ᵐ[vol] (v n : V → C³) :=
    ((hN (idx n)).2 t (hwindow n)).mono fun _ hx => hx.symm
  have herr (n : ℕ) : ‖v n - u t‖ < d n := by
    have h := (hN (idx n)).1 t (hwindow n)
    rw [dist_eq_norm] at h
    exact h.trans_le (hAnti (le_max_right k n))
  let B (n : ℕ) := ENNReal.ofReal (2 * d n)
  have hB : ∑' n, B n ≠ ∞ := by
    have hsum : Summable (fun n => 2 * d n) :=
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left 2
    rw [show (∑' n, B n) = ENNReal.ofReal (∑' n, 2 * d n) from
      (ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum).symm]
    exact ENNReal.ofReal_ne_top
  have hCauchy (j n m : ℕ) (hn : j ≤ n) (hm : j ≤ m) :
      eLpNorm (g n - g m) 2 vol < B j := by
    have hEq : (g n - g m : V → C³) =ᵐ[vol] (v n - v m : Packet) := by
      filter_upwards [hv n, hv m, Lp.coeFn_sub (v n) (v m)] with x hnx hmx hsub
      change g n x - g m x = (v n - v m) x
      rw [hnx, hmx, hsub]
      rfl
    rw [eLpNorm_congr_ae hEq, ← Lp.enorm_def, ← ofReal_norm]
    have htri := norm_sub_le (v n - u t) (v m - u t)
    rw [sub_sub_sub_cancel_right] at htri
    have hsmall := add_lt_add ((herr n).trans_le (hAnti hn)) ((herr m).trans_le (hAnti hm))
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
      (htri.trans_lt (by simpa only [two_mul] using hsmall))
  have hae := Lp.ae_tendsto_of_cauchy_eLpNorm hg (by norm_num : (1 : ℝ≥0∞) ≤ 2) hB hCauchy
  have hdLim : Tendsto d atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hvLim : Tendsto v atTop (𝓝 (u t)) := by
    apply Metric.tendsto_atTop.2
    intro ε hε
    obtain ⟨j, hj⟩ := eventually_atTop.mp (hdLim.eventually (eventually_lt_nhds hε))
    exact ⟨j, fun n hn => by rw [dist_eq_norm]; exact (herr n).trans (hj n hn)⟩
  obtain ⟨q, hq, hqLim⟩ := (tendstoInMeasure_of_tendsto_Lp hvLim).exists_seq_tendsto_ae
  have hFrep : ∀ᵐ x ∂vol, u t x = F (x, t) := by
    filter_upwards [hae, hqLim, ae_all_iff.mpr hv] with x hx hqx hxRep
    obtain ⟨l, hl⟩ := hx
    have hExists : ∃ l, Tendsto (fun n => f n (x, t)) atTop (𝓝 l) := by
      refine ⟨l, hl.congr' ?_⟩
      exact (eventually_ge_atTop k).mono fun n hn => by simp [g, idx, max_eq_right hn]
    have hChosen := (hLim (x, t) hExists).comp (hidx.comp hq.tendsto_atTop)
    have hSlice : Tendsto (fun n => g (q n) x) atTop (𝓝 (u t x)) :=
      hqx.congr fun n => (hxRep (q n)).symm
    exact tendsto_nhds_unique hSlice hChosen
  filter_upwards [hFrep, coeFn_rootPacketRealProjection (u t)] with x hx hxReal
  rw [hreal t ht] at hxReal
  change u t x = complexAffineVelocity (complexPacketRealVelocity (F (chart.symm (chart x), t)))
  rw [chart.symm_apply_apply, ← hx]
  exact hxReal

end NavierStokes
