import OptionB

/-!
# Gluing periodic Navier–Stokes solutions

The maximal lifespan follows from local existence and compatibility of the
pressure-normalized solutions on overlapping time intervals.
-/

open Filter Set
open scoped ContDiff Topology

namespace NavierStokes

theorem mem_before (z : Spacetime) (T : ℝ) : z ∈ before T ↔ 0 ≤ z.2 ∧ z.2 < T := by
  simp [before]

theorem before_mono {T S : ℝ} (h : T ≤ S) : before T ⊆ before S := by
  intro z hz
  obtain ⟨h₀, hT⟩ := (mem_before z T).mp hz
  exact (mem_before z S).mpr ⟨h₀, hT.trans_le h⟩

theorem before_subset_forward (T : ℝ) : before T ⊆ forward := by
  intro z hz
  exact (mem_forward z).mpr ((mem_before z T).mp hz).1

theorem before_eventually_eq {T : ℝ} {domain : Set Spacetime}
    (hsmall : before T ⊆ domain) (hlarge : domain ⊆ forward)
    {z : Spacetime} (hz : z ∈ before T) : before T =ᶠ[𝓝 z] domain := by
  have hOpen : IsOpen {y : Spacetime | y.2 < T} := isOpen_lt continuous_snd continuous_const
  filter_upwards [hOpen.mem_nhds ((mem_before z T).mp hz).2] with y hy
  exact propext ⟨fun hb => hsmall hb,
    fun hd => (mem_before y T).mpr ⟨(mem_forward y).mp (hlarge hd), hy⟩⟩

private theorem fderiv_eq_on_overlap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Spacetime → F} {s t : Set Spacetime} {z : Spacetime}
    (hz : z ∈ s) (hdom : s =ᶠ[𝓝 z] t) (h : f =ᶠ[𝓝[s] z] g) :
    fderivWithin ℝ f s z = fderivWithin ℝ g t z :=
  (h.fderivWithin_eq_of_mem hz).trans (fderivWithin_congr_set hdom)

private theorem laplacian_eq_on_overlap {u v : Velocity} {s t : Set Spacetime} {z : Spacetime}
    (hz : z ∈ s) (hdom : s =ᶠ[𝓝 z] t) (h : u =ᶠ[𝓝[s] z] v) :
    laplacian u z s = laplacian v z t := by
  have heq : fderivWithin ℝ u s =ᶠ[𝓝[s] z] fderivWithin ℝ v t :=
    h.fderivWithin.trans ((fderivWithin_eventually_congr_set hdom).filter_mono nhdsWithin_le_nhds)
  unfold laplacian
  apply Finset.sum_congr rfl
  intro i _
  have hpartial : (fun y => spacePartial i u y s) =ᶠ[𝓝[s] z]
      (fun y => spacePartial i v y t) :=
    heq.mono fun _ hy => congrArg (fun A : Spacetime →L[ℝ] Space => A (basis i, 0)) hy
  exact congrArg (fun A : Spacetime →L[ℝ] Space => A (basis i, 0))
    (fderiv_eq_on_overlap hz hdom hpartial)

private theorem local_smoothness {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Spacetime → F} {s t : Set Spacetime} {z : Spacetime}
    (hz : z ∈ s) (hdom : s =ᶠ[𝓝 z] t) (hEq : EqOn f g s)
    (hg : ContDiffWithinAt ℝ ∞ g s z) : ContDiffWithinAt ℝ ∞ f t z := by
  have hs : s ∈ 𝓝[t] z := by
    filter_upwards [hdom.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hyt
    exact hy.mpr hyt
  exact (hg.congr_of_mem hEq hz).mono_of_mem_nhdsWithin hs

/-- Restricting the upper endpoint does not change any derivative at a point
    of the smaller prefix. -/
theorem SolvesOn.restrict_before {T S ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (h : SolvesOn (before S) ν u₀ u p) (hTS : T ≤ S) : SolvesOn (before T) ν u₀ u p := by
  have hsub := before_mono hTS
  refine ⟨h.velocitySmooth.mono hsub, h.pressureSmooth.mono hsub,
    fun z hz => h.velocityPeriodic z (hsub hz), fun z hz => h.pressurePeriodic z (hsub hz),
    h.initial, ?_, ?_⟩
  · intro z hz
    have hd : fderivWithin ℝ u (before T) z = fderivWithin ℝ u (before S) z :=
      fderivWithin_congr_set (before_eventually_eq hsub (before_subset_forward S) hz)
    simpa only [divergence, spacePartial, hd] using h.solenoidal z (hsub hz)
  · intro z hz
    have heq := before_eventually_eq hsub (before_subset_forward S) hz
    have hd : fderivWithin ℝ u (before T) z = fderivWithin ℝ u (before S) z := fderivWithin_congr_set heq
    have hg : gradient p z (before T) = gradient p z (before S) := by
      funext i
      exact congrArg (fun L : Spacetime →L[ℝ] ℝ => L (basis i, 0)) (fderivWithin_congr_set heq)
    have hl : laplacian u z (before T) = laplacian u z (before S) :=
      laplacian_eq_on_overlap hz heq EventuallyEq.rfl
    simpa only [timePartial, advection, hd, hg, hl] using h.momentum z (hsub hz)

/-- The equations and smoothness can be checked on solution windows agreeing with the fields
    near each spacetime point. Each window also contains the spatial period shifts of that point. -/
theorem solvesOn_of_local_cover {domain : Set Spacetime} {ν : ℝ} {u₀ : Space → Space}
    {u : Velocity} {p : Pressure} (initial : ∀ x, u (x, 0) = u₀ x)
    (cover : ∀ z ∈ domain, ∃ (s : Set Spacetime) (v : Velocity) (q : Pressure) (v₀ : Space → Space),
      z ∈ s ∧ (s =ᶠ[𝓝 z] domain) ∧
      (∀ i, (z.1 + basis i, z.2) ∈ s) ∧ SolvesOn s ν v₀ v q ∧ EqOn u v s ∧ EqOn p q s) :
    SolvesOn domain ν u₀ u p := by
  constructor
  · intro z hz
    obtain ⟨s, v, q, v₀, hzs, hdom, _, hsol, huv, _⟩ := cover z hz
    exact local_smoothness hzs hdom huv (hsol.velocitySmooth z hzs)
  · intro z hz
    obtain ⟨s, v, q, v₀, hzs, hdom, _, hsol, _, hpq⟩ := cover z hz
    exact local_smoothness hzs hdom hpq (hsol.pressureSmooth z hzs)
  · intro z hz i
    obtain ⟨s, v, q, v₀, hzs, _, hshift, hsol, huv, _⟩ := cover z hz
    rw [huv (hshift i), huv hzs]
    exact hsol.velocityPeriodic z hzs i
  · intro z hz i
    obtain ⟨s, v, q, v₀, hzs, _, hshift, hsol, _, hpq⟩ := cover z hz
    rw [hpq (hshift i), hpq hzs]
    exact hsol.pressurePeriodic z hzs i
  · exact initial
  · intro z hz
    obtain ⟨s, v, q, v₀, hzs, hdom, _, hsol, huv, _⟩ := cover z hz
    have hdu : fderivWithin ℝ v s z = fderivWithin ℝ u domain z :=
      fderiv_eq_on_overlap hzs hdom huv.symm.eventuallyEq_nhdsWithin
    simpa only [divergence, spacePartial, hdu] using hsol.solenoidal z hzs
  · intro z hz
    obtain ⟨s, v, q, v₀, hzs, hdom, _, hsol, huv, hpq⟩ := cover z hz
    have hdu : fderivWithin ℝ v s z = fderivWithin ℝ u domain z :=
      fderiv_eq_on_overlap hzs hdom huv.symm.eventuallyEq_nhdsWithin
    have hdp : fderivWithin ℝ q s z = fderivWithin ℝ p domain z :=
      fderiv_eq_on_overlap hzs hdom hpq.symm.eventuallyEq_nhdsWithin
    have hgrad : gradient q z s = gradient p z domain := by
      funext i
      exact congrArg (fun A : Spacetime →L[ℝ] ℝ => A (basis i, 0)) hdp
    have hd₂ : laplacian v z s = laplacian u z domain :=
      laplacian_eq_on_overlap hzs hdom huv.symm.eventuallyEq_nhdsWithin
    simpa only [timePartial, advection, hdu, hgrad, hd₂, huv hzs]
      using hsol.momentum z hzs

/-- Local solution pairs that agree on overlaps glue across the union of their regular prefixes. -/
theorem solvesOn_of_prefix_cover {domain : Set Spacetime} {ν : ℝ} {u₀ : Space → Space}
    {u : Velocity} {p : Pressure} (hforward : domain ⊆ forward)
    (hzero : ∀ x : Space, (x, 0) ∈ domain)
    (cover : ∀ z ∈ domain, ∃ T v q, z ∈ before T ∧ before T ⊆ domain ∧
      SolvesOn (before T) ν u₀ v q ∧ EqOn u v (before T) ∧ EqOn p q (before T)) :
    SolvesOn domain ν u₀ u p := by
  refine solvesOn_of_local_cover (fun x => ?_) (fun z hz => ?_)
  · obtain ⟨T, v, _, hzT, _, hsol, huv, _⟩ := cover (x, 0) (hzero x)
    exact (huv hzT).trans (hsol.initial x)
  · obtain ⟨T, v, q, hzT, hsub, hsol, huv, hpq⟩ := cover z hz
    exact ⟨before T, v, q, u₀, hzT, before_eventually_eq hsub hforward hzT,
      fun _ => hzT, hsol, huv, hpq⟩

/-- A compatible family of prefix solutions has a solution on its entire covered domain. -/
theorem exists_solution_on_prefix_union {ι : Type*} {ν : ℝ} {u₀ : Space → Space}
    {domain : Set Spacetime} (hforward : domain ⊆ forward) (hzero : ∀ x : Space, (x, 0) ∈ domain)
    (T : ι → ℝ) (v : ι → Velocity) (q : ι → Pressure)
    (hsub : ∀ i, before (T i) ⊆ domain)
    (hsol : ∀ i, SolvesOn (before (T i)) ν u₀ (v i) (q i))
    (hu : ∀ i j, EqOn (v i) (v j) (before (T i) ∩ before (T j)))
    (hp : ∀ i j, EqOn (q i) (q j) (before (T i) ∩ before (T j)))
    (hcover : ∀ z ∈ domain, ∃ i, z ∈ before (T i)) :
    ∃ u p, SolvesOn domain ν u₀ u p := by
  classical
  choose pick hpick using hcover
  let u : Velocity := fun z => if h : z ∈ domain then v (pick z h) z else 0
  let p : Pressure := fun z => if h : z ∈ domain then q (pick z h) z else 0
  have hu' (i : ι) : EqOn u (v i) (before (T i)) := by
    intro z hz
    simp only [u, dif_pos (hsub i hz)]
    exact hu (pick z (hsub i hz)) i ⟨hpick z (hsub i hz), hz⟩
  have hp' (i : ι) : EqOn p (q i) (before (T i)) := by
    intro z hz
    simp only [p, dif_pos (hsub i hz)]
    exact hp (pick z (hsub i hz)) i ⟨hpick z (hsub i hz), hz⟩
  refine ⟨u, p, solvesOn_of_prefix_cover hforward hzero ?_⟩
  intro z hz
  let i := pick z hz
  exact ⟨T i, v i, q i, hpick z hz, hsub i, hsol i, hu' i, hp' i⟩

def PressureNormalizedOn (domain : Set Spacetime) (p : Pressure) : Prop :=
  ∀ t, ((0 : Space), t) ∈ domain → p (0, t) = 0

/-- Pressure may be normalized at the spatial origin independently at each time. -/
theorem SolvesOn.normalize_pressure {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (h : SolvesOn (before T) ν u₀ u p) :
    SolvesOn (before T) ν u₀ u (fun z => p z - p (0, z.2)) ∧
      PressureNormalizedOn (before T) (fun z => p z - p (0, z.2)) := by
  let reset : Spacetime →L[ℝ] Spacetime :=
    (0 : Spacetime →L[ℝ] Space).prod (ContinuousLinearMap.snd ℝ Space ℝ)
  have hreset : MapsTo reset (before T) (before T) := fun _ hz => hz
  have hsmooth : ContDiffOn ℝ ∞ (p ∘ reset) (before T) :=
    h.pressureSmooth.comp reset.contDiff.contDiffOn hreset
  refine ⟨⟨h.velocitySmooth, h.pressureSmooth.sub hsmooth, h.velocityPeriodic, ?_,
    h.initial, h.solenoidal, ?_⟩, fun _ _ => sub_self _⟩
  · intro z hz i
    exact congrArg (· - p (0, z.2)) (h.pressurePeriodic z hz i)
  · intro z hz
    have hdiff : UniqueDiffWithinAt ℝ (before T) z :=
      (uniqueDiffOn_univ.prod (uniqueDiffOn_Ico 0 T)) _ hz
    have hdp := h.pressureSmooth.differentiableOn (by simp)
    have hchain := ((hdp _ (hreset hz)).hasFDerivWithinAt.comp z
      reset.hasFDerivAt.hasFDerivWithinAt hreset)
    have hderiv := ((hdp z hz).hasFDerivWithinAt.sub hchain).fderivWithin hdiff
    have hgrad : gradient (fun y => p y - p (0, y.2)) z (before T) = gradient p z (before T) := by
      ext i
      change fderivWithin ℝ (p - p ∘ reset) (before T) z (basis i, 0) = _
      rw [hderiv]
      simp [gradient, spacePartial, reset, show ((0 : Space), (0 : ℝ)) = 0 from rfl]
    rw [hgrad]
    exact h.momentum z hz

private theorem slice_hasFDerivAt {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (h : SolvesOn (before T) ν u₀ u p) {t : ℝ} (ht : ((0 : Space), t) ∈ before T) (x : Space) :
    HasFDerivAt (fun y => p (y, t))
      ((fderivWithin ℝ p (before T) (x, t)).comp
        ((ContinuousLinearMap.id ℝ Space).prod (0 : Space →L[ℝ] ℝ))) x := by
  let L : Space →L[ℝ] Spacetime := (ContinuousLinearMap.id ℝ Space).prod 0
  have hL : HasFDerivAt (fun y : Space => (y, t)) L x := by
    simpa [L] using (L.hasFDerivAt (x := x)).add_const ((0 : Space), t)
  have hdiff := h.pressureSmooth.differentiableOn (by simp)
  exact (hdiff (x, t) (show (x, t) ∈ before T from ht)).hasFDerivWithinAt.comp_hasFDerivAt
    x hL (Eventually.of_forall fun y => show (y, t) ∈ before T from ht)

/-- The momentum equation and velocity agreement determine the pressure on
    each overlapping time slice, up to the chosen normalization. -/
theorem normalized_pressure_agrees_of_velocity {T S ν : ℝ} {u₀ : Space → Space}
    {u v : Velocity} {p q : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hv : SolvesOn (before S) ν u₀ v q)
    (hp : PressureNormalizedOn (before T) p) (hq : PressureNormalizedOn (before S) q)
    (hvel : EqOn u v (before T ∩ before S)) : EqOn p q (before T ∩ before S) := by
  intro z hz
  let R := min T S
  have hRT : before R ⊆ before T := before_mono (min_le_left ..)
  have hRS : before R ⊆ before S := before_mono (min_le_right ..)
  have hzR : z ∈ before R := (mem_before z R).mpr
    ⟨((mem_before z T).mp hz.1).1, lt_min ((mem_before z T).mp hz.1).2 ((mem_before z S).mp hz.2).2⟩
  have hR : EqOn u v (before R) := fun _ hw => hvel ⟨hRT hw, hRS hw⟩
  have hgrad (x : Space) : gradient p (x, z.2) (before T) = gradient q (x, z.2) (before S) := by
    let w : Spacetime := (x, z.2)
    have hwR : w ∈ before R := hzR
    have hdT := before_eventually_eq hRT (before_subset_forward T) hwR
    have hdS := before_eventually_eq hRS (before_subset_forward S) hwR
    have hD : fderivWithin ℝ u (before T) w = fderivWithin ℝ v (before S) w :=
      (fderivWithin_congr_set hdT).symm.trans
        (fderiv_eq_on_overlap hwR hdS hR.eventuallyEq_nhdsWithin)
    have hLap : laplacian u w (before T) = laplacian v w (before S) :=
      (laplacian_eq_on_overlap (u := u) (v := u) hwR hdT EventuallyEq.rfl).symm.trans
        (laplacian_eq_on_overlap hwR hdS hR.eventuallyEq_nhdsWithin)
    have htime : timePartial u w (before T) = timePartial v w (before S) :=
      congrArg (fun A : Spacetime →L[ℝ] Space => A (0, 1)) hD
    have hadv : advection u w (before T) = advection v w (before S) := by
      simp only [advection, hD, hR hwR]
    have heq := hu.momentum w (hRT hwR)
    rw [htime, hadv, hLap, hv.momentum w (hRS hwR)] at heq
    exact sub_right_injective heq.symm
  have hpd (x : Space) := slice_hasFDerivAt hu
    (show ((0 : Space), z.2) ∈ before T from hz.1) x
  have hqd (x : Space) := slice_hasFDerivAt hv
    (show ((0 : Space), z.2) ∈ before S from hz.2) x
  have hderiv (x : Space) : fderiv ℝ (fun y => p (y, z.2)) x =
      fderiv ℝ (fun y => q (y, z.2)) x := by
    rw [(hpd x).fderiv, (hqd x).fderiv]
    ext1 y
    have hy : y = ∑ i : Fin 3, y i • basis i := by
      ext j
      simp [Finset.sum_apply, basis, Pi.single_apply]
    conv_lhs => rw [hy]
    conv_rhs => rw [hy]
    simp only [map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun a : ℝ => y i • a) (congrFun (hgrad x) i)
  have horigin : p (0, z.2) = q (0, z.2) := (hp z.2 hz.1).trans (hq z.2 hz.2).symm
  exact congrFun (eq_of_fderiv_eq (fun x => (hpd x).differentiableAt)
    (fun x => (hqd x).differentiableAt) hderiv 0 horigin) z.1

/-- The maximal lifespan argument uses a nonempty set of regular prefixes and
    uniqueness of pressure-normalized solutions on overlaps. -/
theorem maximal_solution_of_local {ν : ℝ} {u₀ : Space → Space}
    (initialExistence : ∃ T > 0, HasSolutionBefore ν u₀ T)
    (overlapUniqueness : ∀ {T S u v p q}, SolvesOn (before T) ν u₀ u p →
      SolvesOn (before S) ν u₀ v q → PressureNormalizedOn (before T) p →
      PressureNormalizedOn (before S) q →
      EqOn u v (before T ∩ before S) ∧ EqOn p q (before T ∩ before S)) :
    (∃ u p, IsSolution ν u₀ u p) ∨ ∃ T, FiniteTerminalTime ν u₀ T := by
  let lifespans := {T : ℝ | 0 < T ∧ HasSolutionBefore ν u₀ T}
  have hnonempty : lifespans.Nonempty := initialExistence
  have hfamily (T : lifespans) : ∃ u p, SolvesOn (before T.val) ν u₀ u p ∧
      PressureNormalizedOn (before T.val) p := by
    obtain ⟨u, p, h⟩ := T.property.2
    exact ⟨u, _, h.normalize_pressure⟩
  choose v q hsol hnorm using hfamily
  have hu (i j : lifespans) := (overlapUniqueness (hsol i) (hsol j) (hnorm i) (hnorm j)).1
  have hp (i j : lifespans) := (overlapUniqueness (hsol i) (hsol j) (hnorm i) (hnorm j)).2
  by_cases hb : BddAbove lifespans
  · let T := sSup lifespans
    have hT : 0 < T := by
      obtain ⟨S, hS⟩ := hnonempty
      exact hS.1.trans_le (le_csSup hb hS)
    have hcover (z : Spacetime) (hz : z ∈ before T) : ∃ i : lifespans, z ∈ before i.val := by
      have hzT := (mem_before z T).mp hz
      obtain ⟨i, hi, hzi⟩ := exists_lt_of_lt_csSup hnonempty hzT.2
      exact ⟨⟨i, hi⟩, (mem_before z i).mpr ⟨hzT.1, hzi⟩⟩
    have hAtT : HasSolutionBefore ν u₀ T := exists_solution_on_prefix_union
      (before_subset_forward T) (fun x => (mem_before (x, 0) T).mpr ⟨le_rfl, hT⟩)
      Subtype.val v q (fun i => before_mono (le_csSup hb i.property)) hsol hu hp hcover
    refine Or.inr ⟨T, hT, hAtT, fun S' hTS' hS' => ?_⟩
    exact hTS'.not_ge (le_csSup hb (show S' ∈ lifespans from ⟨hT.trans hTS', hS'⟩))
  · refine Or.inl (exists_solution_on_prefix_union (Subset.refl _) ?_ Subtype.val v q
      (fun i => before_subset_forward i.val) hsol hu hp ?_)
    · intro x
      exact (mem_forward (x, 0)).mpr le_rfl
    · intro z hz
      obtain ⟨S, hS, hzS⟩ := not_bddAbove_iff.mp hb z.2
      exact ⟨⟨S, hS⟩, (mem_before z S).mpr ⟨(mem_forward z).mp hz, hzS⟩⟩

def MeanZeroLocalExistence : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ u₀ : Space → Space, SmoothPeriodicSolenoidal u₀ →
    spatialMean u₀ = 0 → ∃ T > 0, HasSolutionBefore ν u₀ T

def PeriodicVelocityUniqueness : Prop :=
  ∀ {T S ν : ℝ}, 0 < ν → ∀ {u₀ : Space → Space} {u v p q},
    SolvesOn (before T) ν u₀ u p → SolvesOn (before S) ν u₀ v q →
    EqOn u v (before T ∩ before S)

theorem maximal_solution_dichotomy_of_local (localExistence : MeanZeroLocalExistence)
    (velocityUniqueness : PeriodicVelocityUniqueness) : MaximalSolutionDichotomy := by
  intro ν hν u₀ hu hmean
  apply maximal_solution_of_local (localExistence ν hν u₀ hu hmean)
  intro T S u v p q h1 h2 hp hq
  have huv := velocityUniqueness hν h1 h2
  exact ⟨huv, normalized_pressure_agrees_of_velocity h1 h2 hp hq huv⟩

end NavierStokes
