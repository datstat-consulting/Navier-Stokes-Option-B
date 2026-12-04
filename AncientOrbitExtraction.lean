import TerminalPolarization

/-!
# Global compactness of the ancient orbit

The approximants are defined on backward windows whose lengths tend to
infinity. A common compact snapshot set and derivative bounds on each
fixed window give a single ancient limit with compact orbit closure.
-/

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform Topology

namespace NavierStokes

private abbrev backwardWindow (k : ℕ) : Set ℝ := Icc (-(k : ℝ)) 0

set_option maxHeartbeats 1200000 in
/-- The local uniform limits agree on their overlaps and take values in the
    same compact snapshot set on the entire ancient interval. -/
theorem exists_compact_ancient_orbit_of_uniformEquicontinuous
    {E : Type*} [MetricSpace E] {K : Set E} (hK : IsCompact K)
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (u : ℕ → ℝ → E) (hu : ∀ n t, t ∈ Icc (-(L n)) 0 → u n t ∈ K)
    (htime : ∀ k : ℕ, UniformEquicontinuous
      (fun (n : {n : ℕ // (k : ℝ) ≤ L n}) (t : Icc (-(k : ℝ)) 0) => u n t)) :
    ∃ (φ : ℕ → ℕ) (W : C(ℝ, E)), StrictMono φ ∧ IsCompact (closure (W '' Iic 0)) ∧
      ∀ k : ℕ, TendstoUniformlyOn (fun n => u (φ n)) W atTop (Icc (-(k : ℝ)) 0) := by
  classical
  have hmem (k n : ℕ) (hk : (k : ℝ) ≤ L n) (t : ℝ) (ht : t ∈ backwardWindow k) : u n t ∈ K :=
    hu n t ⟨(neg_le_neg hk).trans ht.1, ht.2⟩
  have hcont (k n : ℕ) (hk : (k : ℝ) ≤ L n) : Continuous (fun t : backwardWindow k => u n t) :=
    ((htime k).uniformContinuous ⟨n, hk⟩).continuous
  let U (n k : ℕ) : BoundedContinuousFunction (backwardWindow k) E :=
    if hk : (k : ℝ) ≤ L n then
      BoundedContinuousFunction.mkOfCompact ⟨fun t => u n t, hcont k n hk⟩
    else BoundedContinuousFunction.const _ (u n 0)
  have hU (n k : ℕ) (hk : (k : ℝ) ≤ L n) : (⇑(U n k)) = fun t : backwardWindow k => u n t := by
    funext t
    simp only [U, dif_pos hk, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk]
  have hlocal (k : ℕ) (s : ℕ → ℕ) (hs : StrictMono s) :
      ∃ p : ℕ → ℕ, StrictMono p ∧ ∃ w : BoundedContinuousFunction (backwardWindow k) E,
        Tendsto (fun n => U (s (p n)) k) atTop (𝓝 w) := by
    have htail := (tendsto_atTop.mp (hL.comp hs.tendsto_atTop)) (k : ℝ)
    obtain ⟨N, hN⟩ := eventually_atTop.mp htail
    let q (n : ℕ) := n + N
    have hq : StrictMono q := by intro m n h; exact Nat.add_lt_add_right h N
    have hvalid (n : ℕ) : (k : ℝ) ≤ L (s (q n)) := hN (q n) (Nat.le_add_left N n)
    have ht : UniformEquicontinuous (fun n (t : backwardWindow k) => u (s (q n)) t) :=
      (htime k).comp (fun n => ⟨s (q n), hvalid n⟩)
    obtain ⟨p, hp, w, hw, _⟩ := compact_snapshots_uniform_subsequence_of_uniformEquicontinuous
      (X := backwardWindow k) hK (fun n t => hmem k (s (q n)) (hvalid n) t t.property) ht
    refine ⟨q ∘ p, hq.comp hp, BoundedContinuousFunction.mkOfCompact w,
      BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mpr ?_⟩
    have heq : (fun n => (⇑(U (s ((q ∘ p) n)) k))) =ᶠ[atTop] (fun n t => u (s (q (p n))) t) :=
      Eventually.of_forall fun n => hU _ _ (hvalid (p n))
    exact (tendstoUniformly_congr heq).mpr hw
  obtain ⟨φ, hφ, w, hw⟩ := exists_diagonal_subsequence_of_local_limits U hlocal
  have hvalid (k : ℕ) : ∀ᶠ n in atTop, (k : ℝ) ≤ L (φ n) :=
    (tendsto_atTop.mp (hL.comp hφ.tendsto_atTop)) (k : ℝ)
  have hwin (k : ℕ) : TendstoUniformly (fun n (t : backwardWindow k) => u (φ n) t) (w k) atTop := by
    refine (tendstoUniformly_congr ((hvalid k).mono fun n hn => hU (φ n) k hn)).mp ?_
    exact BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp (hw k)
  have hcompat (t : ℝ) (k l : ℕ) (htk : t ∈ backwardWindow k) (htl : t ∈ backwardWindow l) :
      w k ⟨t, htk⟩ = w l ⟨t, htl⟩ :=
    tendsto_nhds_unique ((hwin k).tendsto_at ⟨t, htk⟩) ((hwin l).tendsto_at ⟨t, htl⟩)
  let kOf (t : Iic (0 : ℝ)) := Nat.ceil (-(t : ℝ))
  have hcover (t : Iic (0 : ℝ)) : (t : ℝ) ∈ backwardWindow (kOf t) :=
    ⟨by simpa only [neg_neg] using neg_le_neg (Nat.le_ceil (-(t : ℝ))), t.property⟩
  let ancient (t : Iic (0 : ℝ)) := w (kOf t) ⟨t, hcover t⟩
  have hagree (k : ℕ) (t : Iic (0 : ℝ)) (ht : (t : ℝ) ∈ backwardWindow k) :
      ancient t = w k ⟨t, ht⟩ :=
    hcompat t (kOf t) k (hcover t) ht
  have hancient : Continuous ancient := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    obtain ⟨k, hk⟩ := exists_nat_gt (-(t : ℝ))
    have ht : -(k : ℝ) < (t : ℝ) := by linarith
    let clip (r : Iic (0 : ℝ)) : backwardWindow k :=
      ⟨max (-(k : ℝ)) (r : ℝ), le_max_left _ _, max_le (neg_nonpos.mpr (Nat.cast_nonneg k)) r.property⟩
    have hclip : Continuous clip := (continuous_const.max continuous_subtype_val).subtype_mk _
    apply ((w k).continuous.comp hclip).continuousAt.congr
    have hopen : IsOpen {r : Iic (0 : ℝ) | -(k : ℝ) < (r : ℝ)} :=
      isOpen_lt continuous_const continuous_subtype_val
    filter_upwards [hopen.mem_nhds ht] with r hr
    have hr' : -(k : ℝ) < (r : ℝ) := hr
    have hEq : clip r = ⟨r, hr'.le, r.property⟩ := Subtype.ext (max_eq_right hr'.le)
    change w k (clip r) = ancient r
    rw [hEq]
    exact (hagree k r ⟨hr'.le, r.property⟩).symm
  let cap (t : ℝ) : Iic (0 : ℝ) := ⟨min t 0, show min t 0 ≤ 0 from min_le_right t 0⟩
  have hcap : Continuous cap := (continuous_id.min continuous_const).subtype_mk _
  let W : C(ℝ, E) := ⟨ancient ∘ cap, hancient.comp hcap⟩
  have hrestrict (k : ℕ) (t : backwardWindow k) : W t = w k t := by
    let a : Iic (0 : ℝ) := ⟨t, t.property.2⟩
    have ha : cap t = a := Subtype.ext (min_eq_left t.property.2)
    change ancient (cap t) = w k t
    rw [ha]
    exact hagree k a t.property
  have hconv (k : ℕ) : TendstoUniformlyOn (fun n => u (φ n)) W atTop (backwardWindow k) := by
    apply tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr
    have heq : (fun t : backwardWindow k => W t) = w k := funext (hrestrict k)
    change TendstoUniformly (fun n (t : backwardWindow k) => u (φ n) t) (fun t => W t) atTop
    rw [heq]
    exact hwin k
  refine ⟨φ, W, hφ, hK.closure_of_subset ?_, hconv⟩
  rintro _ ⟨t, ht, rfl⟩
  let a : Iic (0 : ℝ) := ⟨t, ht⟩
  let k := kOf a
  have htk : t ∈ backwardWindow k := hcover a
  exact hK.isClosed.mem_of_tendsto ((hconv k).tendsto_at htk)
    ((hvalid k).mono fun n hn => hmem k (φ n) hn t htk)

theorem exists_compact_ancient_orbit_of_L43_derivative
    {E H : Type*} [MetricSpace E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {K : Set E} (hK : IsCompact K) {j : E → H} (hj : Continuous j) (hinj : Function.Injective j)
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (u : ℕ → ℝ → E) (hu : ∀ n t, t ∈ Icc (-(L n)) 0 → u n t ∈ K)
    {D : ℕ → ℝ} (hD : ∀ k, 0 ≤ D k) (g : ℕ → ℝ → H)
    (hgm : ∀ k n : ℕ, (k : ℝ) ≤ L n → AEStronglyMeasurable (g n) (volume.restrict (Ioc (-(k : ℝ)) 0)))
    (hg : ∀ k n : ℕ, (k : ℝ) ≤ L n → eLpNorm (g n) (4 / 3) (volume.restrict (Ioc (-(k : ℝ)) 0)) ≤
      ENNReal.ofReal (D k))
    (hincrement : ∀ k n : ℕ, (k : ℝ) ≤ L n → ∀ s t, s ∈ Icc (-(k : ℝ)) 0 → t ∈ Icc (-(k : ℝ)) 0 →
      s ≤ t → j (u n t) - j (u n s) = ∫ r in s..t, g n r) :
    ∃ (φ : ℕ → ℕ) (W : C(ℝ, E)), StrictMono φ ∧ IsCompact (closure (W '' Iic 0)) ∧
      ∀ k : ℕ, TendstoUniformlyOn (fun n => u (φ n)) W atTop (Icc (-(k : ℝ)) 0) := by
  refine exists_compact_ancient_orbit_of_uniformEquicontinuous hK hL u hu fun k => ?_
  refine uniformEquicontinuous_of_compact_injection hK hj hinj
    (fun n t => hu n t ⟨(neg_le_neg n.property).trans t.property.1, t.property.2⟩) ?_
  exact uniformEquicontinuous_of_L43_derivative_family (hD k)
    (fun (n : {n : ℕ // (k : ℝ) ≤ L n}) t => j (u n t)) (fun n => g n)
    (fun n => hgm k n n.property) (fun n => hg k n n.property)
    (fun n => hincrement k n n.property)

local notation "V" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 700000 in
/-- Uniform bounds on the full backward lifespans give a compact ancient
    vector orbit and retain the point-core and transverse polarization
    bounds at time zero. -/
theorem exists_compact_polarized_ancient_orbit_of_phaseSpace_tight
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {j : AffinePacketVectorL2 → H} (hj : Continuous j) (hinj : Function.Injective j)
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (u : ℕ → ℝ → AffinePacketVectorL2) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ n t, t ∈ Icc (-(L n)) 0 → ‖u n t‖ ≤ M)
    (hspace : ∀ ε > (0 : ℝ), ∃ K : Set V, IsCompact K ∧ ∀ n t, t ∈ Icc (-(L n)) 0 →
      ∀ k, (∫ x in Kᶜ, ‖affinePacketVectorEquiv.symm (u n t) k x‖ ^ 2) ≤ ε ^ 2)
    (hfreq : ∀ ε > (0 : ℝ), ∃ K : Set V, IsCompact K ∧ ∀ n t, t ∈ Icc (-(L n)) 0 →
      ∀ k, (∫ x in Kᶜ, ‖(𝓕 (affinePacketVectorEquiv.symm (u n t) k)) x‖ ^ 2) ≤ ε ^ 2)
    {D : ℕ → ℝ} (hD : ∀ k, 0 ≤ D k) (g : ℕ → ℝ → H)
    (hgm : ∀ k n : ℕ, (k : ℝ) ≤ L n → AEStronglyMeasurable (g n) (volume.restrict (Ioc (-(k : ℝ)) 0)))
    (hg : ∀ k n : ℕ, (k : ℝ) ≤ L n → eLpNorm (g n) (4 / 3) (volume.restrict (Ioc (-(k : ℝ)) 0)) ≤
      ENNReal.ofReal (D k))
    (hincrement : ∀ k n : ℕ, (k : ℝ) ≤ L n → ∀ s t, s ∈ Icc (-(k : ℝ)) 0 → t ∈ Icc (-(k : ℝ)) 0 →
      s ≤ t → j (u n t) - j (u n s) = ∫ r in s..t, g n r)
    (B : ℕ → V ≃ₗᵢ[ℝ] V) {e δ lower : ℝ} (he : 0 < e) (hlower : 0 < lower)
    (hmass : ∀ n, e ≤ ‖u n 0‖)
    (henergy : ∀ n, lower ≤ transverseEnergy (affineTransverseGram (B n) (affinePacketVectorEquiv.symm (u n 0))))
    (hdet : ∀ n, δ ≤ transverseDet (normalizedTransverseCovariance
      (affineTransverseGram (B n) (affinePacketVectorEquiv.symm (u n 0))))) :
    ∃ (φ : ℕ → ℕ) (W : C(ℝ, AffinePacketVectorL2)) (Blim : V ≃ₗᵢ[ℝ] V),
      StrictMono φ ∧ IsCompact (closure (W '' Iic 0)) ∧
      (∀ k : ℕ, TendstoUniformlyOn (fun n => u (φ n)) W atTop (Icc (-(k : ℝ)) 0)) ∧
      e ≤ ‖W 0‖ ∧ W 0 ≠ 0 ∧
      lower ≤ transverseEnergy (affineTransverseGram Blim (affinePacketVectorEquiv.symm (W 0))) ∧
      δ ≤ transverseDet (normalizedTransverseCovariance
        (affineTransverseGram Blim (affinePacketVectorEquiv.symm (W 0)))) := by
  let E := affinePacketVectorEquiv
  let I := {p : ℕ × ℝ // p.2 ∈ Icc (-(L p.1)) 0}
  let snapshots (p : I) := E.symm (u p.val.1 p.val.2)
  have hnorm (p : I) : Real.sqrt (∑ k, ‖snapshots p k‖ ^ 2) = ‖u p.val.1 p.val.2‖ :=
    (norm_affinePacketVectorEquiv (snapshots p)).symm.trans (congrArg norm (E.apply_symm_apply _))
  have hcompact : IsCompact (closure (range snapshots)) := by
    refine isCompact_closure_affinePacketComponents_of_phaseSpace_tight (u := snapshots) hM ?_ ?_ ?_
    · intro p k
      refine le_trans ?_ ((hnorm p).trans_le (hbound p.val.1 p.val.2 p.property))
      exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (fun i _ => sq_nonneg ‖snapshots p i‖) (Finset.mem_univ k))
    · intro ε hε
      obtain ⟨S, hS, ht⟩ := hspace ε hε
      exact ⟨S, hS, fun p k => ht p.val.1 p.val.2 p.property k⟩
    · intro ε hε
      obtain ⟨S, hS, ht⟩ := hfreq ε hε
      exact ⟨S, hS, fun p k => ht p.val.1 p.val.2 p.property k⟩
  let K := E '' closure (range snapshots)
  have hK : IsCompact K := hcompact.image E.continuous
  have hmem (n : ℕ) (t : ℝ) (ht : t ∈ Icc (-(L n)) 0) : u n t ∈ K := by
    let i : I := ⟨(n, t), ht⟩
    exact ⟨snapshots i, subset_closure (mem_range_self i), E.apply_symm_apply _⟩
  obtain ⟨φ, W, hφ, hW, hconv⟩ :=
    exists_compact_ancient_orbit_of_L43_derivative hK hj hinj hL u hmem hD g hgm hg hincrement
  have htrace : Tendsto (fun n => u (φ n) 0) atTop (𝓝 (W 0)) :=
    (hconv 0).tendsto_at (by simp)
  have hmasslim := ge_of_tendsto htrace.norm (Eventually.of_forall (fun n => hmass (φ n)))
  have hne : W 0 ≠ 0 := fun h => he.not_ge (by simpa [h] using hmasslim)
  have hcoord : Tendsto (fun n => E.symm (u (φ n) 0)) atTop (𝓝 (E.symm (W 0))) :=
    (E.symm.continuous.tendsto (W 0)).comp htrace
  obtain ⟨Blim, hE, hpol⟩ := exists_affineTransverseGram_floors_of_tendsto hcoord (B ∘ φ) hlower
    (fun n => henergy (φ n)) (fun n => hdet (φ n))
  exact ⟨φ, W, Blim, hφ, hW, hconv, hmasslim, hne, hE, hpol⟩

end NavierStokes
