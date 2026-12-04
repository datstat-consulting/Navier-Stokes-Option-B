import AffineFramePayment
import AffineMetricEnergy

/-!
# Continuation of the affine chart on a regular window

A finite subdivision extends the center and frame across the window. At a
join, the new frame acts on the left of the previous frame so that both
one-sided derivatives satisfy the same equation.
-/

open MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

local notation "EndSpace" => (Space →L[ℝ] Space)

/-- The two chart equations on a time set, with the clock slope included. -/
def SolvesAffineChartOn (U : ℝ → Space → Space) (σ : ℝ) (c : ℝ → Space)
    (F : ℝ → Space ≃L[ℝ] Space) (J : Set ℝ) : Prop :=
  ∀ t ∈ J,
    HasDerivWithinAt c (σ • U t (c t)) J t ∧
    HasDerivWithinAt (fun q => (F q).toContinuousLinearMap)
      (σ • (fderiv ℝ (U t) (c t)).comp (F t).toContinuousLinearMap) J t

theorem SolvesAffineChartOn.mono {U : ℝ → Space → Space} {σ : ℝ} {c : ℝ → Space}
    {F : ℝ → Space ≃L[ℝ] Space} {I J : Set ℝ} (h : SolvesAffineChartOn U σ c F J) (hIJ : I ⊆ J) :
    SolvesAffineChartOn U σ c F I := fun t ht =>
  ⟨(h t (hIJ ht)).1.mono hIJ, (h t (hIJ ht)).2.mono hIJ⟩

/-- Changing the reference frame on the right preserves the chart equations. -/
theorem SolvesAffineChartOn.rebase {U : ℝ → Space → Space} {σ : ℝ} {c : ℝ → Space}
    {F : ℝ → Space ≃L[ℝ] Space} {I : Set ℝ} (h : SolvesAffineChartOn U σ c F I) (G : Space ≃L[ℝ] Space) :
    SolvesAffineChartOn U σ c (fun t => G.trans (F t)) I := by
  intro t ht
  let R := (ContinuousLinearMap.compL ℝ Space Space Space).flip G.toContinuousLinearMap
  have hframe := R.hasFDerivAt.comp_hasDerivWithinAt t (h t ht).2
  change HasDerivWithinAt (fun q => (G.trans (F q)).toContinuousLinearMap)
    ((σ • (fderiv ℝ (U t) (c t)).comp (F t).toContinuousLinearMap).comp G.toContinuousLinearMap) I t at hframe
  exact ⟨(h t ht).1, by simpa only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_assoc] using hframe⟩

/-- An affine clock rescales both chart equations by its time derivative. -/
theorem SolvesAffineChartOn.comp_time {U : ℝ → Space → Space} {σ slope : ℝ} {clock : ℝ → ℝ}
    {center : ℝ → Space} {F : ℝ → Space ≃L[ℝ] Space} {I J : Set ℝ}
    (h : SolvesAffineChartOn U σ center F I) (hmap : MapsTo clock J I)
    (hclock : ∀ t ∈ J, HasDerivWithinAt clock slope J t) :
    SolvesAffineChartOn (U ∘ clock) (slope * σ) (center ∘ clock) (F ∘ clock) J := by
  intro t ht
  have heq := h (clock t) (hmap ht)
  refine ⟨?_, ?_⟩
  · simpa only [Function.comp_def, smul_smul] using heq.1.scomp t (hclock t ht) hmap
  · simpa only [Function.comp_def, smul_smul, ContinuousLinearMap.smul_comp] using heq.2.scomp t (hclock t ht) hmap

/-- A restart uses the same center and the frame relative to its left endpoint.
    It has identity initial frame, determinant one, and the exact equation in
    the normalized clock on the whole subinterval. -/
theorem SolvesOn.restarted_periodicLowFrequencyChart_on_window {T ν M a b : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T) (scale : ℝˣ)
    (center : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space)
    (hchart : SolvesAffineChartOn (fun t => periodicLowFrequencyVelocity M (fun x => u (x, t))) 1 center F (Icc a b))
    (hdet : ∀ t ∈ Icc a b, (spatialFrameMatrix (F t).toContinuousLinearMap).det = 1) :
    let clock := physicalTime scale a
    let duration := (scale : ℝ) ^ 2 * (b - a)
    let U (t : ℝ) := periodicLowFrequencyVelocity M (fun x => u (x, clock t))
    let c := center ∘ clock
    let G (t : ℝ) := (F a).symm.trans (F (clock t))
    MapsTo clock (Icc 0 duration) (Icc a b) ∧ G 0 = ContinuousLinearEquiv.refl ℝ Space ∧
    SolvesAffineChartOn U ((scale : ℝ)⁻¹ ^ 2) c G (Icc 0 duration) ∧
    ∀ t ∈ Icc 0 duration, (spatialFrameMatrix (G t).toContinuousLinearMap).det = 1 ∧
      ∀ y : Space, HasDerivWithinAt
        (fun q => affineOneForm clock c (parabolicFrame (fun _ => scale) G) u (y, q))
        (periodicLowFrequencyChartMomentum ν M a scale c G u p (y, t)) (Icc 0 duration) t := by
  intro clock duration U c G
  have hσ : 0 ≤ (scale : ℝ)⁻¹ ^ 2 := sq_nonneg _
  have hclock0 : clock 0 = a := by simp [clock, physicalTime]
  have hclockEnd : clock duration = b := by
    dsimp only [clock, duration, physicalTime]
    field_simp [scale.ne_zero]
    ring
  have hmap : MapsTo clock (Icc 0 duration) (Icc a b) := by
    intro t ht
    rw [← hclock0, ← hclockEnd]
    exact ⟨add_le_add (mul_le_mul_of_nonneg_left ht.1 hσ) le_rfl,
      add_le_add (mul_le_mul_of_nonneg_left ht.2 hσ) le_rfl⟩
  have hmap' : MapsTo clock (Icc 0 duration) (Ico 0 T) :=
    fun _ ht => ⟨ha.trans (hmap ht).1, (hmap ht).2.trans_lt hb⟩
  have hsol : SolvesAffineChartOn U ((scale : ℝ)⁻¹ ^ 2) c G (Icc 0 duration) := by
    simpa only [mul_one] using (hchart.rebase (F a).symm).comp_time hmap
      (fun t _ => (physicalTime_hasDerivAt scale a t).hasDerivWithinAt)
  refine ⟨hmap, ?_, hsol, fun t ht => ⟨?_, fun y => ?_⟩⟩
  · change (F a).symm.trans (F (clock 0)) = _
    rw [hclock0]
    ext x
    simp
  · have hcomp : (G t).toContinuousLinearMap.comp (F a).toContinuousLinearMap = (F (clock t)).toContinuousLinearMap := by
      ext x
      simp [G]
    have h := congrArg (fun L : Space →L[ℝ] Space => (spatialFrameMatrix L).det) hcomp
    dsimp only at h
    rwa [spatialFrameMatrix_comp, Matrix.det_mul, hdet a ⟨le_rfl, hab⟩, mul_one, hdet (clock t) (hmap ht)] at h
  · exact hu.parabolicOneForm_fixedScale_lowFrequency_transport scale G c ht hmap' (hsol t ht).1 (hsol t ht).2 y

/-- An ellipticity hit on a short restarted window owns a physical interval
    with the root-independent affine payment. -/
theorem SolvesOn.restarted_periodicLowFrequencyChart_elliptic_or_paid {T ν M a b E W : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T) (hM : 1 ≤ M) (hE : 1 < E) (hW : 0 < W)
    (scale : ℝˣ) (hscale : 1 ≤ (scale : ℝ)) (hcut : M ^ 3 ≤ (scale : ℝ) ^ 2)
    (hshort : (scale : ℝ) ^ 2 * (b - a) ≤ W) (x₀ : Space)
    (center : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space)
    (hchart : SolvesAffineChartOn (fun t => periodicLowFrequencyVelocity M (fun x => u (x, t))) 1 center F (Icc a b))
    (hdet : ∀ t ∈ Icc a b, (spatialFrameMatrix (F t).toContinuousLinearMap).det = 1) :
    let G (t : ℝ) := (F a).symm.trans (F t)
    let μ := dissipationMeasure T ν x₀ u
    (∀ t ∈ Icc a b, affineFrameEllipticity (G t) < E) ∨
      ∃ q ∈ Ioc a b, ∃ w : PaidStoppingInterval μ T (affineFramePayment ν E W),
        w.left = a ∧ w.right = q ∧ w.scale = (scale : ℝ) ∧
        affineFrameEllipticity (G q) = E ∧ (∀ t ∈ Ico a q, affineFrameEllipticity (G t) < E) ∧
        affineFramePayment ν E W ≤ (μ (Ioc w.left w.right)).toReal := by
  intro G μ
  by_cases hell : ∀ t ∈ Icc a b, affineFrameEllipticity (G t) < E
  · exact Or.inl hell
  obtain ⟨stop, hbad⟩ := not_forall.mp hell
  obtain ⟨hstop, hlarge⟩ := Classical.not_imp.mp hbad
  let clock := physicalTime scale a
  let back (t : ℝ) := (scale : ℝ) ^ 2 * (t - a)
  let c := center ∘ clock
  let G' := G ∘ clock
  have hback (t : ℝ) : clock (back t) = t := by
    dsimp only [clock, back, physicalTime]
    field_simp [scale.ne_zero]
    ring
  have hclockBack (t : ℝ) : back (clock t) = t := by
    dsimp only [clock, back, physicalTime]
    field_simp [scale.ne_zero]
    ring
  have hinc : StrictMono back := fun _ _ h => mul_lt_mul_of_pos_left (sub_lt_sub_right h _) (sq_pos_of_ne_zero scale.ne_zero)
  have hstop' : back stop ∈ Icc 0 (back b) :=
    ⟨mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hstop.1), hinc.monotone hstop.2⟩
  obtain ⟨hmap, hG₀, hsol, _⟩ := hu.restarted_periodicLowFrequencyChart_on_window ha hab hb scale center F hchart hdet
  have hsub : Icc 0 (back stop) ⊆ Icc 0 (back b) := Icc_subset_Icc_right hstop'.2
  have hmap' : MapsTo clock (Icc 0 (back stop)) (Ico 0 T) := fun _ ht =>
    ⟨ha.trans (hmap (hsub ht)).1, (hmap (hsub ht)).2.trans_lt hb⟩
  have hpart : SolvesAffineChartOn (fun t => periodicLowFrequencyVelocity M (fun x => u (x, clock t)))
      ((scale : ℝ)⁻¹ ^ 2) c G' (Icc 0 (back stop)) := hsol.mono hsub
  have hlarge' : E ≤ affineFrameEllipticity (G' (back stop)) := by
    change E ≤ affineFrameEllipticity (G (clock (back stop)))
    rw [hback]
    exact le_of_not_gt hlarge
  obtain ⟨q, hq, w, hleft, hright, hroot, hhit, hfirst, hpay⟩ :=
    hu.exists_paid_affineFrame_interval_of_short_window hν hM hstop'.1 hE hW scale x₀ hscale hcut
      ((sub_zero (back stop)).trans_le (hstop'.2.trans hshort)) c G' hmap'
      (fun t ht => (hpart t ht).1.continuousWithinAt) hG₀ (fun t ht => (hpart t ht).2) hlarge'
  have ha' : w.left = a := by simpa only [clock, physicalTime, mul_zero, zero_add] using hleft
  have hq' : clock q ∈ Ioc a b :=
    ⟨by simpa only [ha', hright] using w.leftLtRight, (hmap (hsub ⟨hq.1.le, hq.2⟩)).2⟩
  refine Or.inr ⟨clock q, hq', w, ha', hright, hroot, hhit, ?_, hpay⟩
  intro t ht
  have ht' : back t ∈ Ico 0 q := by
    rw [← hclockBack q]
    exact ⟨mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ht.1), hinc ht.2⟩
  simpa only [G', Function.comp_def, hback] using hfirst (back t) ht'

/-- One low-frequency chart on a regular block, rebased at the start of
    every short subinterval. -/
def ShortLowFrequencyCharts (ν r s M E W : ℝ) (scale : ℝˣ) (u : Velocity) (p : Pressure)
    (x₀ : Space) : Prop :=
  ∃ (center : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space), center r = x₀ ∧
    F r = ContinuousLinearEquiv.refl ℝ Space ∧
    SolvesAffineChartOn (fun t => periodicLowFrequencyVelocity M (fun x => u (x, t))) 1 center F (Icc r s) ∧
    ∀ {a b : ℝ}, r ≤ a → a ≤ b → b ≤ s → (scale : ℝ) ^ 2 * (b - a) ≤ W →
      let clock := physicalTime scale a
      let duration := (scale : ℝ) ^ 2 * (b - a)
      let c := center ∘ clock
      let G (t : ℝ) := (F a).symm.trans (F (clock t))
      MapsTo clock (Icc 0 duration) (Icc a b) ∧ G 0 = ContinuousLinearEquiv.refl ℝ Space ∧
      SolvesAffineChartOn (fun t => periodicLowFrequencyVelocity M (fun x => u (x, clock t)))
        ((scale : ℝ)⁻¹ ^ 2) c G (Icc 0 duration) ∧
      ∀ t ∈ Icc 0 duration, (spatialFrameMatrix (G t).toContinuousLinearMap).det = 1 ∧
        affineFrameEllipticity (G t) < E ∧
        ∀ y : Space, HasDerivWithinAt
          (fun q => affineOneForm clock c (parabolicFrame (fun _ => scale) G) u (y, q))
          (periodicLowFrequencyChartMomentum ν M a scale c G u p (y, t)) (Icc 0 duration) t

private theorem hasDerivWithinAt_Icc_of_pieces {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {r m s : ℝ} {f g : ℝ → V} (hrm : r ≤ m) (hms : m ≤ s)
    (hleft : ∀ t ∈ Icc r m, HasDerivWithinAt f (g t) (Icc r m) t)
    (hright : ∀ t ∈ Icc m s, HasDerivWithinAt f (g t) (Icc m s) t)
    (t : ℝ) : HasDerivWithinAt f (g t) (Icc r s) t := by
  rw [← Icc_union_Icc_eq_Icc hrm hms]
  apply HasDerivWithinAt.union
  · by_cases ht : t ∈ Icc r m
    · exact hleft t ht
    · exact HasFDerivWithinAt.of_notMem_closure (by rwa [isClosed_Icc.closure_eq])
  · by_cases ht : t ∈ Icc m s
    · exact hright t ht
    · exact HasFDerivWithinAt.of_notMem_closure (by rwa [isClosed_Icc.closure_eq])

private theorem solvesAffineChartOn_join {U : ℝ → Space → Space} {σ r m s : ℝ}
    {c₁ c₂ : ℝ → Space} {F₁ F₂ : ℝ → Space ≃L[ℝ] Space} (hrm : r ≤ m) (hms : m ≤ s)
    (hc : c₁ m = c₂ m) (hF : F₁ m = F₂ m)
    (h₁ : SolvesAffineChartOn U σ c₁ F₁ (Icc r m)) (h₂ : SolvesAffineChartOn U σ c₂ F₂ (Icc m s)) :
    SolvesAffineChartOn U σ (fun t => if t ≤ m then c₁ t else c₂ t)
      (fun t => if t ≤ m then F₁ t else F₂ t) (Icc r s) := by
  let c (t : ℝ) := if t ≤ m then c₁ t else c₂ t
  let F (t : ℝ) := if t ≤ m then F₁ t else F₂ t
  have hc₁ (t : ℝ) (ht : t ∈ Icc r m) : c t = c₁ t := if_pos ht.2
  have hF₁ (t : ℝ) (ht : t ∈ Icc r m) : F t = F₁ t := if_pos ht.2
  have hc₂ (t : ℝ) (ht : t ∈ Icc m s) : c t = c₂ t := by
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst t
      exact (if_pos le_rfl).trans hc
    · exact if_neg h.not_ge
  have hF₂ (t : ℝ) (ht : t ∈ Icc m s) : F t = F₂ t := by
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst t
      exact (if_pos le_rfl).trans hF
    · exact if_neg h.not_ge
  have hleft : SolvesAffineChartOn U σ c F (Icc r m) := by
    intro t ht
    rw [hc₁ t ht, hF₁ t ht]
    exact ⟨(h₁ t ht).1.congr_of_mem hc₁ ht, (h₁ t ht).2.congr_of_mem
      (fun q hq => congrArg ContinuousLinearEquiv.toContinuousLinearMap (hF₁ q hq)) ht⟩
  have hright : SolvesAffineChartOn U σ c F (Icc m s) := by
    intro t ht
    rw [hc₂ t ht, hF₂ t ht]
    exact ⟨(h₂ t ht).1.congr_of_mem hc₂ ht, (h₂ t ht).2.congr_of_mem
      (fun q hq => congrArg ContinuousLinearEquiv.toContinuousLinearMap (hF₂ q hq)) ht⟩
  intro t _
  exact ⟨hasDerivWithinAt_Icc_of_pieces hrm hms (fun q hq => (hleft q hq).1) (fun q hq => (hright q hq).1) t,
    hasDerivWithinAt_Icc_of_pieces hrm hms (fun q hq => (hleft q hq).2) (fun q hq => (hright q hq).2) t⟩

set_option maxHeartbeats 1100000 in
/-- A determinant-one chart with the exact transformed momentum equation
    exists on the entire regular clock window. This construction continues
    the accumulated frame across the subdivision points. -/
theorem SolvesOn.exists_periodicLowFrequency_affineChart_on_window {T ν origin M r s : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (hM : 1 ≤ M) (hrs : r ≤ s) (scale : ℝˣ)
    (hclock : MapsTo (physicalTime scale origin) (Icc r s) (Ico 0 T)) (x₀ : Space) :
    let clock := physicalTime scale origin
    let U (t : ℝ) := periodicLowFrequencyVelocity M (fun x => u (x, clock t))
    let σ := (scale : ℝ)⁻¹ ^ 2
    ∃ (center : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space), center r = x₀ ∧
      F r = ContinuousLinearEquiv.refl ℝ Space ∧ SolvesAffineChartOn U σ center F (Icc r s) ∧
      ∀ τ ∈ Icc r s, (spatialFrameMatrix (F τ).toContinuousLinearMap).det = 1 ∧
        ∀ y : Space, HasDerivWithinAt
          (fun q => affineOneForm clock center (parabolicFrame (fun _ => scale) F) u (y, q))
          (periodicLowFrequencyChartMomentum ν M origin scale center F u p (y, τ)) (Icc r s) τ := by
  classical
  intro clock U σ
  have hσ : 0 ≤ σ := sq_nonneg _
  have hstop : clock s ∈ Ico 0 T := hclock (right_mem_Icc.mpr hrs)
  obtain ⟨δ, hδ, hlocal⟩ := hu.exists_periodicLowFrequency_affineChart hν hstop.2 hM scale
  have hpatch (a b : ℝ) (ha : a ∈ Icc r s) (hab : a ≤ b) (hbδ : b ≤ a + δ)
      (xc : Space) (Fc : Space ≃L[ℝ] Space) :
      ∃ (c : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space), c a = xc ∧ F a = Fc ∧
        SolvesAffineChartOn U σ c F (Icc a b) := by
    have hreset : clock a ∈ Icc 0 (clock s) :=
      ⟨(hclock ha).1, add_le_add (mul_le_mul_of_nonneg_left ha.2 hσ) le_rfl⟩
    obtain ⟨_, hsolve⟩ := hlocal (clock a) hreset
    obtain ⟨c, F, hc₀, hF₀, hsol⟩ := hsolve xc
    let shift (t : ℝ) := t - a
    let c' (t : ℝ) := c (shift t)
    let F' (t : ℝ) := Fc.trans (F (shift t))
    have hshift : MapsTo shift (Icc a b) (Icc 0 δ) := fun t ht =>
      ⟨sub_nonneg.mpr ht.1, sub_le_iff_le_add.mpr (by linarith [ht.2])⟩
    have hclockShift (t : ℝ) : physicalTime scale (clock a) (shift t) = clock t := by
      dsimp only [physicalTime, clock, shift]
      ring
    have hc'₀ : c' a = xc := by simpa only [c', shift, sub_self] using hc₀
    have hF'₀ : F' a = Fc := by
      dsimp only [F', shift]
      rw [sub_self, hF₀]
      apply ContinuousLinearEquiv.ext
      rfl
    refine ⟨c', F', hc'₀, hF'₀, ?_⟩
    intro t ht
    have hdshift : HasDerivWithinAt shift 1 (Icc a b) t := ((hasDerivAt_id t).sub_const a).hasDerivWithinAt
    have hval := hsol (shift t) (hshift ht)
    have hshiftC := hval.1.scomp t hdshift hshift
    have hshiftF := hval.2.1.scomp t hdshift hshift
    let R := (ContinuousLinearMap.compL ℝ Space Space Space).flip Fc.toContinuousLinearMap
    have htrans : HasDerivWithinAt (fun q => R ((F (shift q)).toContinuousLinearMap))
        (R ((1 : ℝ) • ((scale : ℝ)⁻¹ ^ 2 • (fderiv ℝ (periodicLowFrequencyVelocity M
          (fun x => u (x, physicalTime scale (clock a) (shift t)))) (c (shift t))).comp
            (F (shift t)).toContinuousLinearMap))) (Icc a b) t :=
      R.hasFDerivAt.comp_hasDerivWithinAt t hshiftF
    refine ⟨?_, ?_⟩
    · simpa only [one_smul, Function.comp_def, hclockShift, c', U, σ] using hshiftC
    · have hfunc : (fun q => R ((F (shift q)).toContinuousLinearMap)) = fun q => (F' q).toContinuousLinearMap := rfl
      rw [hfunc, one_smul, hclockShift] at htrans
      change HasDerivWithinAt (fun q => (F' q).toContinuousLinearMap)
        ((σ • (fderiv ℝ (U t) (c' t)).comp (F (shift t)).toContinuousLinearMap).comp
          Fc.toContinuousLinearMap) (Icc a b) t at htrans
      simpa only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_assoc] using htrans
  let time (n : ℕ) := min s (r + (n : ℝ) * δ)
  have htime (n : ℕ) : time n ∈ Icc r s :=
    ⟨le_min hrs (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hδ.le)), min_le_left _ _⟩
  have hstep (n : ℕ) : time n ≤ time (n + 1) := by
    apply min_le_min le_rfl
    have hn : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hn hδ.le)
  have hstepδ (n : ℕ) : time (n + 1) ≤ time n + δ := by
    by_cases hn : r + (n : ℝ) * δ ≤ s
    · dsimp only [time]
      rw [min_eq_right hn]
      refine (min_le_right _ _).trans_eq ?_
      push_cast
      ring
    · change time (n + 1) ≤ min s (r + (n : ℝ) * δ) + δ
      rw [min_eq_left (le_of_not_ge hn)]
      exact (htime (n + 1)).2.trans (le_add_of_nonneg_right hδ.le)
  have htime₀ : time 0 = r := by simp [time, min_eq_right hrs]
  have hfinite (n : ℕ) : ∃ (c : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space), c r = x₀ ∧
      F r = ContinuousLinearEquiv.refl ℝ Space ∧ SolvesAffineChartOn U σ c F (Icc r (time n)) := by
    induction n with
    | zero =>
      rw [htime₀]
      exact hpatch r r (left_mem_Icc.mpr hrs) le_rfl (le_add_of_nonneg_right hδ.le) x₀
        (ContinuousLinearEquiv.refl ℝ Space)
    | succ n ih =>
      obtain ⟨c₁, F₁, hc₁, hF₁, h₁⟩ := ih
      obtain ⟨c₂, F₂, hc₂, hF₂, h₂⟩ := hpatch (time n) (time (n + 1)) (htime n) (hstep n)
        (hstepδ n) (c₁ (time n)) (F₁ (time n))
      refine ⟨fun t => if t ≤ time n then c₁ t else c₂ t, fun t => if t ≤ time n then F₁ t else F₂ t,
        (if_pos (htime n).1).trans hc₁, (if_pos (htime n).1).trans hF₁, ?_⟩
      exact solvesAffineChartOn_join (htime n).1 (hstep n) hc₂.symm hF₂.symm h₁ h₂
  let N : ℕ := ⌈(s - r) / δ⌉₊
  have hN : time N = s := by
    apply min_eq_left
    have hn : (s - r) / δ ≤ (N : ℝ) := Nat.le_ceil _
    have := (div_le_iff₀ hδ).mp hn
    linarith
  obtain ⟨center, F, hc₀, hF₀, hsol⟩ := hfinite N
  rw [hN] at hsol
  have hTrace (t : ℝ) (ht : t ∈ Icc r s) : (spatialFrameMatrix (fderiv ℝ (U t) (center t))).trace = 0 := by
    have hUcont : ContDiff ℝ 1 (U t) := contDiff_pi.mpr fun j => Complex.reCLM.contDiff.comp
      ((smooth_scalarPolynomial (annularCutoffModes M) (fun k => velocityFourierCoeff (fun y => u (y, clock t)) k j)).of_le (by simp))
    exact (trace_spatialFrameMatrix_fderiv (hUcont.differentiable one_ne_zero) _).trans
      (hu.periodicLowFrequencyVelocity_divergence_zero (hclock ht) _)
  have hFmap₀ : (F r).toContinuousLinearMap = 1 := congrArg ContinuousLinearEquiv.toContinuousLinearMap hF₀
  have hdet := spatialFrameMatrix_det_eq_one_of_trace_zero hFmap₀ (fun t ht => (hsol t ht).2) hTrace
  refine ⟨center, F, hc₀, hF₀, hsol, fun τ hτ => ⟨hdet τ hτ, fun y => ?_⟩⟩
  exact hu.parabolicOneForm_fixedScale_lowFrequency_transport scale F center hτ hclock
    (hsol τ hτ).1 (hsol τ hτ).2 y

set_option maxHeartbeats 650000 in
/-- The constructed chart carries the exact metric-cell energy balance on
    every subinterval of the regular clock window. -/
theorem SolvesOn.exists_affineChart_with_metricCell_energy_balance {T ν origin M r s : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hM : 1 ≤ M) (hrs : r ≤ s) (scale : ℝˣ) (hscale : (0 : ℝ) < scale)
    (hclock : MapsTo (physicalTime scale origin) (Icc r s) (Ico 0 T)) (a x₀ : Space) :
    let clock := physicalTime scale origin
    let U (t : ℝ) := periodicLowFrequencyVelocity M (fun x => u (x, clock t))
    let σ := (scale : ℝ)⁻¹ ^ 2
    ∃ (center : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space), center r = x₀ ∧
      F r = ContinuousLinearEquiv.refl ℝ Space ∧ SolvesAffineChartOn U σ center F (Icc r s) ∧
      (∀ t ∈ Icc r s, LinearMap.det (F t).toLinearEquiv.toLinearMap = 1) ∧
      ∀ l b : ℝ, r ≤ l → l ≤ b → b ≤ s →
        parabolicMetricCellEnergy scale origin center F a u b +
            ν * (∫ τ in Ioc l b, parabolicMetricCellDissipation scale origin center F a u τ) =
          parabolicMetricCellEnergy scale origin center F a u l := by
  intro clock U σ
  obtain ⟨center, F, hc, hF, hsol, hpde⟩ := hu.exists_periodicLowFrequency_affineChart_on_window hν.le hM hrs scale hclock x₀
  have hdet (t : ℝ) (ht : t ∈ Icc r s) : LinearMap.det (F t).toLinearEquiv.toLinearMap = 1 := by
    change LinearMap.det (F t).toContinuousLinearMap.toLinearMap = 1
    rw [← spatialFrameMatrix_det_eq_linearMap_det]
    exact (hpde t ht).1
  refine ⟨center, F, hc, hF, hsol, hdet, ?_⟩
  intro l b hrl hlb hbs
  have hclock_l := hclock (show l ∈ Icc r s from ⟨hrl, hlb.trans hbs⟩)
  have hclock_b := hclock (show b ∈ Icc r s from ⟨hrl.trans hlb, hbs⟩)
  have hclock_mono : clock l ≤ clock b := physicalTime_monotone scale origin hlb
  have hback (t : ℝ) : normalizedTime scale origin (clock t) = t := by
    dsimp only [clock, normalizedTime, physicalTime]
    rw [add_sub_cancel_right]
    field_simp [scale.ne_zero]
  have hdet' (t : ℝ) (ht : t ∈ Icc (normalizedTime scale origin (clock l))
      (normalizedTime scale origin (clock b))) : LinearMap.det (F t).toLinearEquiv.toLinearMap = 1 := by
    simp only [hback] at ht
    exact hdet t ⟨hrl.trans ht.1, ht.2.trans hbs⟩
  simpa only [hback] using hu.parabolicMetricCellEnergy_balance (r := clock l) (s := clock b)
    hν scale hscale hclock_l.1 hclock_mono hclock_b.2 a center F hdet'

set_option maxHeartbeats 700000 in
/-- On an entire regular window the accumulated frame either stays within
    its ellipticity frontier or has a first hit with a physical dissipation
    bound on the interval owned up to that hit. -/
theorem SolvesOn.exists_affineChart_elliptic_or_crossing_payment {T ν origin M r s E : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hM : 1 ≤ M) (hrs : r ≤ s) (hE : 1 < E) (scale : ℝˣ) (a x₀ : Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc r s) (Ico 0 T)) :
    let clock := physicalTime scale origin
    let U (t : ℝ) := periodicLowFrequencyVelocity M (fun x => u (x, clock t))
    let σ := (scale : ℝ)⁻¹ ^ 2
    ∃ (center : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space), center r = x₀ ∧
      F r = ContinuousLinearEquiv.refl ℝ Space ∧ SolvesAffineChartOn U σ center F (Icc r s) ∧
      (∀ t ∈ Icc r s, (spatialFrameMatrix (F t).toContinuousLinearMap).det = 1) ∧
      ((∀ t ∈ Icc r s, affineFrameEllipticity (F t) < E) ∨
        ∃ q ∈ Ioc r s, affineFrameEllipticity (F q) = E ∧
          (∀ t ∈ Ico r q, affineFrameEllipticity (F t) < E) ∧
          ν * (1 - E⁻¹) ^ 2 ≤ 9 * ((annularCutoffModes M).card : ℝ) * E ^ 2 *
            (clock q - clock r) * (dissipationMeasure T ν a u (Ioc (clock r) (clock q))).toReal) := by
  intro clock U σ
  obtain ⟨center, F, hc, hF, hsol, hpde⟩ := hu.exists_periodicLowFrequency_affineChart_on_window hν.le hM hrs scale hclock x₀
  refine ⟨center, F, hc, hF, hsol, fun t ht => (hpde t ht).1, ?_⟩
  by_cases hs : ∀ t ∈ Icc r s, affineFrameEllipticity (F t) < E
  · exact Or.inl hs
  · obtain ⟨t, ht⟩ := not_forall.mp hs
    obtain ⟨ht, htE⟩ := Classical.not_imp.mp ht
    have hsub : Icc r t ⊆ Icc r s := Icc_subset_Icc_right ht.2
    have hd := hsol.mono hsub
    have hc' : ContinuousOn center (Icc r t) := fun q hq => (hd q hq).1.continuousWithinAt
    obtain ⟨q, hq, hqE, hbefore, hpay⟩ := hu.exists_first_periodicLowFrequency_affineFrame_payment
      hν hM ht.1 hE scale a center F (fun _ h => hclock (hsub h)) hc' hF (fun q hq => (hd q hq).2) (le_of_not_gt htE)
    exact Or.inr ⟨q, ⟨hq.1, hq.2.trans ht.2⟩, hqE, hbefore, hpay⟩

set_option maxHeartbeats 850000 in
/-- The whole block can use the same physical center even when the
    normalized frame needs to be restarted on short windows. -/
theorem SolvesOn.shortLowFrequencyCharts_of_small_tail {T ν M r s E W : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (hM : 1 ≤ M) (hE : 1 < E) (hW : 0 < W)
    (scale : ℝˣ) (hscale : 1 ≤ (scale : ℝ)) (hcut : M ^ 3 ≤ (scale : ℝ) ^ 2)
    (htail : (dissipationMeasure T ν 0 u (Ioo r T)).toReal < affineFramePayment ν E W) (x₀ : Space) :
    ShortLowFrequencyCharts ν r s M E W scale u p x₀ := by
  have hclock : MapsTo (physicalTime (1 : ℝˣ) 0) (Icc r s) (Ico 0 T) := by
    intro t ht
    simpa [physicalTime] using (show t ∈ Ico 0 T from ⟨hr.trans ht.1, ht.2.trans_lt hs⟩)
  obtain ⟨center, F, hc, hF, hchart, hderiv⟩ :=
    hu.exists_periodicLowFrequency_affineChart_on_window hν.le hM hrs (1 : ℝˣ) hclock x₀
  have hchart' : SolvesAffineChartOn (fun t => periodicLowFrequencyVelocity M (fun x => u (x, t)))
      1 center F (Icc r s) := by simpa [physicalTime] using hchart
  refine ⟨center, F, hc, hF, hchart', ?_⟩
  intro a b ha hab hb hshort clock duration c G
  have hsub : Icc a b ⊆ Icc r s := Icc_subset_Icc ha hb
  have hdet (t : ℝ) (ht : t ∈ Icc a b) := (hderiv t (hsub ht)).1
  rcases hu.restarted_periodicLowFrequencyChart_elliptic_or_paid hν (hr.trans ha) hab (hb.trans_lt hs)
    hM hE hW scale hscale hcut hshort 0 center F (hchart'.mono hsub) hdet with hell | hpaid
  · obtain ⟨hmap, hzero, hflow, hmomentum⟩ := hu.restarted_periodicLowFrequencyChart_on_window
      (hr.trans ha) hab (hb.trans_lt hs) scale center F (hchart'.mono hsub) hdet
    exact ⟨hmap, hzero, hflow, fun t ht => ⟨(hmomentum t ht).1, hell (clock t) (hmap ht), (hmomentum t ht).2⟩⟩
  · obtain ⟨_, _, w, hleft, _, _, _, _, hpay⟩ := hpaid
    let μ := dissipationMeasure T ν 0 u
    letI : IsFiniteMeasure μ := dissipationMeasure_finite hu hν.le 0
    have howned : Ioc w.left w.right ⊆ Ioo r T := fun _ ht =>
      ⟨(ha.trans_eq hleft.symm).trans_lt ht.1, ht.2.trans_lt w.rightLtTerminal⟩
    exact False.elim (((ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono howned)).trans_lt htail).not_ge hpay)

set_option maxHeartbeats 650000 in
/-- Every late short ownership window admits an elliptic chart on the
    whole window. The late reset is selected before the window and its
    initial center. -/
theorem SolvesOn.exists_lateShort_periodicLowFrequency_ellipticChart {T ν E W θ : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hT : 0 < T) (hν : 0 < ν) (hE : 1 < E) (hW : 0 < W)
    (hθ₀ : 0 ≤ θ) (hθ : θ ≤ 2 / 3) (a : Space) :
    ∃ t₀ ∈ Ico 0 T, ∀ (scale : ℝˣ), 1 ≤ (scale : ℝ) → ∀ (origin r s : ℝ), r ≤ s → s - r ≤ W →
      let clock := physicalTime scale origin
      let M := (scale : ℝ) ^ θ
      let U (t : ℝ) := periodicLowFrequencyVelocity M (fun x => u (x, clock t))
      let σ := (scale : ℝ)⁻¹ ^ 2
      t₀ ≤ clock r → MapsTo clock (Icc r s) (Ico 0 T) →
      ∀ x₀ : Space, ∃ (center : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space), center r = x₀ ∧
        F r = ContinuousLinearEquiv.refl ℝ Space ∧ SolvesAffineChartOn U σ center F (Icc r s) ∧
        ∀ τ ∈ Icc r s, (spatialFrameMatrix (F τ).toContinuousLinearMap).det = 1 ∧
          affineFrameEllipticity (F τ) < E ∧
          ∀ y : Space, HasDerivWithinAt
            (fun q => affineOneForm clock center (parabolicFrame (fun _ => scale) F) u (y, q))
            (periodicLowFrequencyChartMomentum ν M origin scale center F u p (y, τ)) (Icc r s) τ := by
  obtain ⟨t₀, ht₀, hsafe⟩ := hu.exists_lateShort_periodicLowFrequency_affineFrame_safe hT hν hE hW hθ₀ hθ a
  refine ⟨t₀, ht₀, ?_⟩
  intro scale hscale origin r s hrs hshort clock M U σ hreset hclock x₀
  have hM : 1 ≤ M := Real.one_le_rpow hscale hθ₀
  obtain ⟨center, F, hc, hF, hsol, heq⟩ := hu.exists_periodicLowFrequency_affineChart_on_window
    hν.le hM hrs scale hclock x₀
  have hc' : ContinuousOn center (Icc r s) := fun τ hτ => (hsol τ hτ).1.continuousWithinAt
  have hbound := hsafe scale hscale origin r s hrs hshort hreset hclock center F hc' hF
    (fun τ hτ => (hsol τ hτ).2)
  exact ⟨center, F, hc, hF, hsol, fun τ hτ => ⟨(heq τ hτ).1, hbound τ hτ, (heq τ hτ).2⟩⟩

set_option maxHeartbeats 1000000 in
/-- The short elliptic chart and the small signed low work can be obtained
    at the same late reset and the same recurrent cutoff. -/
theorem SolvesOn.exists_lateShort_affineChart_lowWork {T ν E W θ R ε : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hT : 0 < T) (hν : 0 < ν) (hE : 1 < E) (hW : 0 < W)
    (hθ₁ : (1 / 2 : ℝ) < θ) (hθ₂ : θ ≤ 2 / 3) (hε : 0 < ε) (a : Space) :
    ∃ t₀ ∈ Ico 0 T, ∃ Λ ≥ (1 : ℝ), ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) →
      let M := (scale : ℝ) ^ θ
      (scale : ℝ) * highVelocityEnergy (fun y => u (y, t₀)) M ≤ ε ∧
      ∀ (origin r s : ℝ), r ≤ s → s - r ≤ W →
        let clock := physicalTime scale origin
        let U (t : ℝ) := periodicLowFrequencyVelocity M (fun x => u (x, clock t))
        let σ := (scale : ℝ)⁻¹ ^ 2
        t₀ ≤ clock r → MapsTo clock (Icc r s) (Ico 0 T) →
        ∀ x₀ : Space, ∃ (center : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space), center r = x₀ ∧
          F r = ContinuousLinearEquiv.refl ℝ Space ∧ SolvesAffineChartOn U σ center F (Icc r s) ∧
          ∀ τ ∈ Icc r s, (spatialFrameMatrix (F τ).toContinuousLinearMap).det = 1 ∧
            affineFrameEllipticity (F τ) < E ∧
            let V := affineOneForm clock center (parabolicFrame (fun _ => scale) F) u
            (∀ y : Space, HasDerivWithinAt (fun q => V (y, q))
              (periodicLowFrequencyChartMomentum ν M origin scale center F u p (y, τ)) (Icc r s) τ) ∧
            ∀ Ψ : Space → Space, ContDiff ℝ 1 Ψ → HasCompactSupport Ψ →
              (∀ y ∈ tsupport Ψ, ‖F τ y‖ ≤ R) →
              let D := fderiv ℝ (U τ) (center τ)
              let rem (y : Space) := spatialAffineRemainder (U τ) (center τ) ((scale : ℝ)⁻¹ • F τ y)
              |∫ y, dotVelocity (Ψ y) (parabolicAffineLowSource scale (F τ) D (rem y) V (y, τ))| ≤
                (3 * ε * ‖(F τ).symm.toContinuousLinearMap‖) * ∫ y, ‖V (y, τ)‖ *
                  (‖(F τ).toContinuousLinearMap‖ * ‖Ψ y‖ + ‖fderiv ℝ Ψ y‖) := by
  have hθ₀ : 0 ≤ θ := by linarith
  have hθ₃ : θ < 4 / 5 := by linarith
  obtain ⟨t₀, ht₀, hcharts⟩ := hu.exists_lateShort_periodicLowFrequency_ellipticChart hT hν hE hW hθ₀ hθ₂ a
  obtain ⟨Λ, hΛ, hwork⟩ := hu.exists_recurrent_affineLowWork_bound (R := R) hν.le ht₀ hθ₁ hθ₃ hε
  refine ⟨t₀, ht₀, Λ, hΛ, ?_⟩
  intro scale hscale M
  obtain ⟨hreset, hpair⟩ := hwork scale hscale
  refine ⟨hreset, ?_⟩
  intro origin r s hrs hshort clock U σ htime hclock x₀
  obtain ⟨center, F, hc, hF, hsol, he⟩ := hcharts scale (hΛ.trans hscale) origin r s hrs hshort htime hclock x₀
  refine ⟨center, F, hc, hF, hsol, ?_⟩
  intro τ hτ
  obtain ⟨hdet, hEll, hpde⟩ := he τ hτ
  refine ⟨hdet, hEll, ?_⟩
  intro V
  refine ⟨hpde, ?_⟩
  intro Ψ hΨ hcomp hcore D rem
  let V₀ : Velocity := fun z => spatialTranspose ((scale : ℝ)⁻¹ • (F τ).toContinuousLinearMap)
    (u ((scale : ℝ)⁻¹ • F τ z.1 + center τ, clock τ))
  have hslice : (fun y => V (y, τ)) = fun y => V₀ (y, 0) := by
    funext y
    dsimp only [V, V₀, affineOneForm, affineSpacetime]
    rw [parabolicFrame_toCLM, parabolicFrame_apply]
  have hsource (y : Space) : parabolicAffineLowSource scale (F τ) D (rem y) V (y, τ) =
      parabolicAffineLowSource scale (F τ) D (rem y) V₀ (y, 0) := by
    unfold parabolicAffineLowSource spatialFDeriv
    rw [hslice, congrFun hslice y]
  simp_rw [hsource, congrFun hslice]
  exact hpair (clock τ) (hclock hτ) (F τ) (center τ) Ψ hΨ hcomp hcore

/-- Small strain and Taylor remainder on the physical core of a low chart. -/
def LowFrequencyTaylorBounds (u : Velocity) (T M scale radius ε : ℝ) : Prop :=
  ∀ t ∈ Ico 0 T, ∀ x : Space,
    let U := periodicLowFrequencyVelocity M (fun y => u (y, t))
    let A := fderiv ℝ U x
    spatialDivergence U x = 0 ∧ ‖A‖ ≤ ε * scale ^ 2 ∧
      ∀ y : Space, ‖y - x‖ ≤ radius / scale → ‖U y - U x - A (y - x)‖ ≤ ε * scale

/-- Apply the physical Taylor estimate to the low source of the exact
    pulled-back momentum equation on a restarted chart. -/
theorem SolvesOn.lowFrequencyChart_sourceWork_le {T ν M origin radius ε τ : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (scale : ℝˣ) (hscale : 0 < (scale : ℝ)) (center : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space)
    (hτ : physicalTime scale origin τ ∈ Ico 0 T) (hbound : LowFrequencyTaylorBounds u T M scale radius ε)
    (Ψ : Space → Space) (hΨ : ContDiff ℝ 1 Ψ) (hcompact : HasCompactSupport Ψ)
    (hcore : ∀ y ∈ tsupport Ψ, ‖F τ y‖ ≤ radius) :
    let clock := physicalTime scale origin
    let U := periodicLowFrequencyVelocity M (fun x => u (x, clock τ))
    let V := affineOneForm clock center (parabolicFrame (fun _ => scale) F) u
    |∫ y, dotVelocity (Ψ y) (parabolicAffineLowSource scale (F τ) (fderiv ℝ U (center τ))
      (spatialAffineRemainder U (center τ) ((scale : ℝ)⁻¹ • F τ y)) V (y, τ))| ≤
      (3 * ε * ‖(F τ).symm.toContinuousLinearMap‖) * ∫ y, ‖V (y, τ)‖ *
        (‖(F τ).toContinuousLinearMap‖ * ‖Ψ y‖ + ‖fderiv ℝ Ψ y‖) := by
  intro clock U V
  have hU : ContDiff ℝ 1 U := (smooth_periodicLowFrequencyVelocity M _).of_le (by simp)
  have hslice : (fun y => V (y, τ)) = fun y => spatialTranspose ((scale : ℝ)⁻¹ • (F τ).toContinuousLinearMap)
      (u ((scale : ℝ)⁻¹ • F τ y + center τ, clock τ)) := by
    funext y
    dsimp only [V, affineOneForm, affineSpacetime]
    rw [parabolicFrame_toCLM, parabolicFrame_apply]
  have hV : ContDiff ℝ 1 (fun y => V (y, τ)) := by
    rw [hslice]
    exact (spatialTranspose ((scale : ℝ)⁻¹ • (F τ).toContinuousLinearMap)).contDiff.comp
      (((smooth_space_slice hu.velocitySmooth hτ).of_le (by simp)).comp
        (((F τ).contDiff.const_smul (scale : ℝ)⁻¹).add contDiff_const))
  obtain ⟨_, hA, hrem⟩ := hbound (clock τ) hτ (center τ)
  apply abs_integral_parabolicAffineLowSource_le scale (F τ) hscale hU
    (fun x => (hbound (clock τ) hτ x).1) hΨ hcompact (center τ) V τ hV hA
  intro y hy
  have hy' : ‖(center τ + (scale : ℝ)⁻¹ • F τ y) - center τ‖ ≤ radius / (scale : ℝ) := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hscale.le), div_eq_mul_inv, mul_comm radius]
    exact mul_le_mul_of_nonneg_left (hcore y hy) (inv_nonneg.mpr hscale.le)
  simpa only [spatialAffineRemainder, add_sub_cancel_left] using hrem _ hy'

end NavierStokes
