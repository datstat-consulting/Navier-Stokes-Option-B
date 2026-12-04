import PeriodicTime
import VelocityUniqueness

/-!
# Restarting a regular periodic solution

Time translation preserves the momentum equation, including the derivatives at the
left endpoint of a restarted interval. Uniqueness and pressure normalization let
a restarted solution extend the original one whenever it lasts longer.
-/

open Filter Set
open scoped ContDiff Topology

namespace NavierStokes

private def timeWindow (r T : ℝ) : Set Spacetime := univ ×ˢ Ico r T

private theorem mem_timeWindow (z : Spacetime) (r T : ℝ) :
    z ∈ timeWindow r T ↔ r ≤ z.2 ∧ z.2 < T := by
  simp [timeWindow]

private theorem uniqueDiffOn_timeWindow (r T : ℝ) : UniqueDiffOn ℝ (timeWindow r T) :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Ico r T)

private def timeTranslate (r : ℝ) (z : Spacetime) : Spacetime := z + (0, r)

private theorem timeTranslate_apply (r : ℝ) (z : Spacetime) : timeTranslate r z = (z.1, z.2 + r) := by
  rcases z with ⟨x, t⟩
  simp [timeTranslate]

private theorem fderivWithin_timeTranslate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Spacetime → F} {s t : Set Spacetime} {z : Spacetime} {r : ℝ}
    (hf : DifferentiableOn ℝ f s) (hm : MapsTo (timeTranslate r) t s)
    (ht : UniqueDiffOn ℝ t) (hz : z ∈ t) :
    fderivWithin ℝ (f ∘ timeTranslate r) t z = fderivWithin ℝ f s (timeTranslate r z) := by
  have hshift : HasFDerivAt (timeTranslate r) (ContinuousLinearMap.id ℝ Spacetime) z :=
    (ContinuousLinearMap.id ℝ Spacetime).hasFDerivAt.add_const (0, r)
  have hf' := (hf _ (hm hz)).hasFDerivWithinAt.comp z hshift.hasFDerivWithinAt hm
  simpa only [ContinuousLinearMap.comp_id] using hf'.fderivWithin (ht z hz)

private theorem SolvesOn.translate_time {s t : Set Spacetime} {r ν : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (h : SolvesOn s ν u₀ u p)
    (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t) (hm : MapsTo (timeTranslate r) t s) :
    SolvesOn t ν (fun x => u (x, r)) (u ∘ timeTranslate r) (p ∘ timeTranslate r) := by
  have hshift : ContDiff ℝ ∞ (timeTranslate r) := contDiff_id.add contDiff_const
  have hdu := h.velocitySmooth.differentiableOn (by simp)
  have hdp := h.pressureSmooth.differentiableOn (by simp)
  have hspace (i : Fin 3) : EqOn (fun y => spacePartial i (u ∘ timeTranslate r) y t)
      ((fun y => spacePartial i u y s) ∘ timeTranslate r) t := by
    intro z hz
    simp only [spacePartial, Function.comp_apply, fderivWithin_timeTranslate hdu hm ht hz]
  refine ⟨h.velocitySmooth.comp hshift.contDiffOn hm, h.pressureSmooth.comp hshift.contDiffOn hm,
    fun z hz i => ?_, fun z hz i => ?_, fun x => ?_, ?_, ?_⟩
  · simpa [timeTranslate, add_assoc] using h.velocityPeriodic (timeTranslate r z) (hm hz) i
  · simpa [timeTranslate, add_assoc] using h.pressurePeriodic (timeTranslate r z) (hm hz) i
  · simp [timeTranslate]
  · intro z hz
    simpa only [divergence, spacePartial, fderivWithin_timeTranslate hdu hm ht hz]
      using h.solenoidal (timeTranslate r z) (hm hz)
  · intro z hz
    have hg : gradient (p ∘ timeTranslate r) z t = gradient p (timeTranslate r z) s := by
      funext i
      exact congrArg (fun L : Spacetime →L[ℝ] ℝ => L (basis i, 0))
        (fderivWithin_timeTranslate hdp hm ht hz)
    have hl : laplacian (u ∘ timeTranslate r) z t = laplacian u (timeTranslate r z) s := by
      unfold laplacian
      apply Finset.sum_congr rfl
      intro i _
      have hC : ContDiffOn ℝ ∞ (fderivWithin ℝ u s) s := h.velocitySmooth.fderivWithin hs (by simp)
      have hD : DifferentiableOn ℝ (fun y => spacePartial i u y s) s := (hC.clm_apply
        (contDiffOn_const (c := ((basis i, 0) : Spacetime)))).differentiableOn (by simp)
      exact congrArg (fun L : Spacetime →L[ℝ] Space => L (basis i, 0))
        ((fderivWithin_congr' (hspace i) hz).trans (fderivWithin_timeTranslate hD hm ht hz))
    simpa only [timePartial, advection, Function.comp_apply, hg, hl,
      fderivWithin_timeTranslate hdu hm ht hz] using h.momentum (timeTranslate r z) (hm hz)

theorem SolvesOn.restart {T r ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (h : SolvesOn (before T) ν u₀ u p) (hr : 0 ≤ r) :
    SolvesOn (before (T - r)) ν (fun x => u (x, r))
      (fun z => u (z.1, z.2 + r)) (fun z => p (z.1, z.2 + r)) := by
  have hm : MapsTo (timeTranslate r) (before (T - r)) (before T) := by
    intro z hz
    obtain ⟨h₀, hT⟩ := (mem_before z (T - r)).mp hz
    exact (mem_before _ T).mpr ⟨add_nonneg h₀ hr, lt_sub_iff_add_lt.mp hT⟩
  simpa only [Function.comp_def, timeTranslate_apply] using
    h.translate_time (uniqueDiffOn_before T) (uniqueDiffOn_before (T - r)) hm

theorem SolvesOn.smoothPeriodicSolenoidal_slice {T r ν : ℝ} {u₀ : Space → Space}
    {u : Velocity} {p : Pressure} (h : SolvesOn (before T) ν u₀ u p) (hr : r ∈ Ico 0 T) :
    SmoothPeriodicSolenoidal (fun x => u (x, r)) := by
  refine ⟨smooth_space_slice h.velocitySmooth hr,
    fun x i => h.velocityPeriodic (x, r) ((mem_before (x, r) T).mpr hr) i, ?_⟩
  intro x
  have hderiv := (space_slice_hasFDerivAt (h.velocitySmooth.differentiableOn (by simp)) hr x).fderiv
  change (∑ i, fderiv ℝ (fun y => u (y, r)) x (basis i) i) = 0
  rw [hderiv]
  exact h.solenoidal (x, r) ((mem_before (x, r) T).mpr hr)

/-- A restart at `r` that lasts past `T` extends the original solution up to `r + L`. -/
theorem SolvesOn.extend_of_restart {T r L ν : ℝ} {u₀ : Space → Space}
    {u : Velocity} {p : Pressure} (h : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν)
    (hr : r ∈ Ico 0 T) (hTL : T < r + L)
    (hnew : HasSolutionBefore ν (fun x => u (x, r)) L) : HasSolutionBefore ν u₀ (r + L) := by
  obtain ⟨v, q, hv⟩ := hnew
  let p₁ : Pressure := fun z => p z - p (0, z.2)
  let q₁ : Pressure := fun z => q z - q (0, z.2)
  have hp₁ : SolvesOn (before T) ν u₀ u p₁ := h.normalize_pressure.1
  have hq₁ : SolvesOn (before L) ν (fun x => u (x, r)) v q₁ := hv.normalize_pressure.1
  have hrestart := hp₁.restart hr.1
  have hp₁norm : PressureNormalizedOn (before (T - r)) (fun z => p₁ (z.1, z.2 + r)) :=
    fun _ _ => sub_self _
  have huv := periodic_velocity_uniqueness hν hrestart hq₁
  have hpq := normalized_pressure_agrees_of_velocity hrestart hq₁ hp₁norm hv.normalize_pressure.2 huv
  let U : Velocity := fun z => if r ≤ z.2 then v (timeTranslate (-r) z) else u z
  let P : Pressure := fun z => if r ≤ z.2 then q₁ (timeTranslate (-r) z) else p₁ z
  have hmatch (z : Spacetime) (hz : z ∈ before T) (hzr : r ≤ z.2) :
      u z = v (timeTranslate (-r) z) ∧ p₁ z = q₁ (timeTranslate (-r) z) := by
    have hzt := (mem_before z T).mp hz
    have h' : (z.1, z.2 - r) ∈ before (T - r) ∩ before L :=
      ⟨(mem_before _ _).mpr ⟨sub_nonneg.mpr hzr, sub_lt_sub_right hzt.2 r⟩,
        (mem_before _ _).mpr ⟨sub_nonneg.mpr hzr, by linarith [hzt.2]⟩⟩
    simpa [timeTranslate_apply, sub_eq_add_neg] using And.intro (huv h') (hpq h')
  have hUleft : EqOn U u (before T) := by
    intro z hz
    by_cases hzr : r ≤ z.2
    · simpa [U, hzr] using (hmatch z hz hzr).1.symm
    · simp [U, hzr]
  have hPleft : EqOn P p₁ (before T) := by
    intro z hz
    by_cases hzr : r ≤ z.2
    · simpa [P, hzr] using (hmatch z hz hzr).2.symm
    · simp [P, hzr]
  have hm : MapsTo (timeTranslate (-r)) (timeWindow r (r + L)) (before L) := by
    intro z hz
    obtain ⟨hzl, hzr⟩ := (mem_timeWindow z r (r + L)).mp hz
    rw [timeTranslate_apply, mem_before]
    constructor <;> dsimp <;> linarith
  have hright := hq₁.translate_time (uniqueDiffOn_before L) (uniqueDiffOn_timeWindow r (r + L)) hm
  have hT : 0 < T := hr.1.trans_lt hr.2
  refine ⟨U, P, solvesOn_of_local_cover (fun x => (hUleft ((mem_before (x, 0) T).mpr ⟨le_rfl, hT⟩)).trans
    (h.initial x)) ?_⟩
  intro z hz
  by_cases hzt : z.2 < T
  · have hleft : z ∈ before T := (mem_before z T).mpr ⟨((mem_before z (r + L)).mp hz).1, hzt⟩
    exact ⟨before T, u, p₁, u₀, hleft,
      before_eventually_eq (before_mono hTL.le) (before_subset_forward (r + L)) hleft,
      fun _ => hleft, hp₁, hUleft, hPleft⟩
  · have hzr := hr.2.trans_le (le_of_not_gt hzt)
    have hwin : z ∈ timeWindow r (r + L) :=
      (mem_timeWindow z r (r + L)).mpr ⟨hzr.le, ((mem_before z (r + L)).mp hz).2⟩
    have hdom : timeWindow r (r + L) =ᶠ[𝓝 z] before (r + L) := by
      have ho : IsOpen {y : Spacetime | r < y.2} := isOpen_lt continuous_const continuous_snd
      filter_upwards [ho.mem_nhds hzr] with y hy
      change (y ∈ timeWindow r (r + L)) = (y ∈ before (r + L))
      rw [mem_timeWindow, mem_before]
      exact propext ⟨fun h' => ⟨hr.1.trans h'.1, h'.2⟩, fun h' => ⟨hy.le, h'.2⟩⟩
    refine ⟨timeWindow r (r + L), _, _, _, hwin, hdom, fun _ => hwin, hright, ?_, ?_⟩
    · intro y hy
      simp [U, ((mem_timeWindow y r (r + L)).mp hy).1]
    · intro y hy
      simp [P, ((mem_timeWindow y r (r + L)).mp hy).1]

theorem FiniteTerminalTime.restart_lifespan_le {T r L ν : ℝ} {u₀ : Space → Space}
    {u : Velocity} {p : Pressure} (hT : FiniteTerminalTime ν u₀ T)
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hr : r ∈ Ico 0 T)
    (hnew : HasSolutionBefore ν (fun x => u (x, r)) L) : L ≤ T - r := by
  by_contra! hL
  have hTL : T < r + L := by linarith
  exact hT.2.2 _ hTL (hu.extend_of_restart hν hr hTL hnew)

end NavierStokes
