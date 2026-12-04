import DissipationScaling
import Mathlib.Analysis.SpecialFunctions.Log.RpowTendsto
import Mathlib.Tactic

/-!
# Invariant bounds for diffuse-bundle regeneration

The whole-bundle estimate produces a square-root lower bound for the next
charge and a logarithmic upper bound for the next detecting window. The
same positive charge floor and finite window bound can be used at every step.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace NavierStokes

/-- A square-root lower bound and logarithmic upper bound preserve one
    charge floor and one detecting window, with a factor of two in charge. -/
theorem exists_diffuse_regeneration_bounds {decay frontier gain dInitial SInitial : ℝ}
    (hdecay : 0 < decay) (hfrontier : 0 < frontier) (hgain : 0 < gain)
    (hdInitial : 0 < dInitial) (hSInitial : 0 ≤ SInitial) :
    ∃ dMin ∈ Ioc 0 dInitial, ∃ SMax, 0 < SMax ∧ SInitial ≤ SMax ∧
      ∀ d S, dMin ≤ d → 0 < S → S ≤ SMax →
        2 * dMin ≤ gain * Real.sqrt (d / S) ∧
        max 0 (Real.log (frontier * Real.sqrt (S / d))) / decay ≤ SMax := by
  let K := 1 + 2 * max 0 (Real.log frontier) + |Real.log decay|
  let window (x : ℝ) := SInitial + K / decay + x / decay
  have hK : 0 < K := by dsimp only [K]; positivity
  have hExp := Real.tendsto_exp_neg_atTop_nhds_zero
  have hX : Tendsto (fun x : ℝ => x * Real.exp (-x)) atTop (𝓝 0) := by
    simpa only [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hProduct : Tendsto (fun x : ℝ => Real.exp (-x) * window x) atTop (𝓝 0) := by
    have h := (hExp.mul_const (SInitial + K / decay)).add (hX.div_const decay)
    simp only [zero_mul, zero_div, add_zero] at h
    convert h using 1
    ext x
    dsimp only [window]
    ring
  obtain ⟨x, hx, hdsmall, hprod⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (((tendsto_order.mp hExp).2 _ hdInitial).and
      ((tendsto_order.mp hProduct).2 _ (show 0 < gain ^ 2 / 4 by positivity)))).exists
  let dMin := Real.exp (-x)
  let SMax := window x
  have hdMin : 0 < dMin := Real.exp_pos _
  have hSMax : 0 < SMax := by dsimp only [SMax, window]; positivity
  have hSle : SInitial ≤ SMax := by
    dsimp only [SMax, window]
    linarith only [div_nonneg hK.le hdecay.le, div_nonneg hx hdecay.le]
  have hCharge : 2 * dMin ≤ gain * Real.sqrt (dMin / SMax) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow gain, Real.sq_sqrt (div_nonneg hdMin.le hSMax.le), ← mul_div_assoc]
    apply (le_div_iff₀ hSMax).mpr
    have hprod' : dMin * SMax < gain ^ 2 / 4 := hprod
    calc
      _ = (4 * (dMin * SMax)) * dMin := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hprod']) hdMin.le
  have hWindow : max 0 (Real.log (frontier * Real.sqrt (SMax / dMin))) / decay ≤ SMax := by
    apply (div_le_iff₀ hdecay).mpr
    have hlog := Real.log_le_sub_one_of_pos (mul_pos hdecay hSMax)
    rw [Real.log_mul hdecay.ne' hSMax.ne'] at hlog
    have hSx : K + x ≤ SMax * decay := by
      dsimp only [SMax, window]
      rw [add_mul, add_mul, div_mul_cancel₀ _ hdecay.ne', div_mul_cancel₀ _ hdecay.ne']
      linarith only [mul_nonneg hSInitial hdecay.le]
    have hSdx : 0 < SMax / dMin := div_pos hSMax hdMin
    refine max_le (mul_nonneg hSMax.le hdecay.le) ?_
    rw [Real.log_mul hfrontier.ne' (Real.sqrt_pos.mpr hSdx).ne', Real.log_sqrt hSdx.le,
      Real.log_div hSMax.ne' hdMin.ne']
    change Real.log frontier + (Real.log SMax - Real.log (Real.exp (-x))) / 2 ≤ SMax * decay
    rw [Real.log_exp]
    rw [mul_comm decay SMax] at hlog
    dsimp only [K] at hSx
    linarith only [hlog, hSx, neg_abs_le (Real.log decay), le_max_right 0 (Real.log frontier)]
  refine ⟨dMin, ⟨hdMin, hdsmall.le⟩, SMax, hSMax, hSle, ?_⟩
  intro d S hd hS hSS
  have hdpos := hdMin.trans_le hd
  refine ⟨?_, ?_⟩
  · exact hCharge.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (div_le_div₀ hdpos.le hd hS hSS)) hgain.le)
  · have hratio : S / d ≤ SMax / dMin := div_le_div₀ hSMax.le hSS hdMin hd
    have hlog := Real.strictMonoOn_log.monotoneOn
      (show frontier * Real.sqrt (S / d) ∈ Ioi 0 from mul_pos hfrontier (Real.sqrt_pos.mpr (div_pos hS hdpos)))
      (show frontier * Real.sqrt (SMax / dMin) ∈ Ioi 0 from
        mul_pos hfrontier (Real.sqrt_pos.mpr (div_pos hSMax hdMin)))
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hratio) hfrontier.le)
    exact (div_le_div_of_nonneg_right (max_le_max le_rfl hlog) hdecay.le).trans hWindow

/-- The parent-size bound in the diffuse-bundle argument gives a common
    lower bound for the next raw charge and a common upper bound for its
    first-crossing window. -/
theorem exists_diffuse_parent_regeneration_bounds {Cstar decay frontier dInitial SInitial : ℝ}
    (hCstar : 0 < Cstar) (hdecay : 0 < decay) (hfrontier : 0 < frontier)
    (hdInitial : 0 < dInitial) (hSInitial : 0 ≤ SInitial) :
    ∃ dMin ∈ Ioc 0 dInitial, ∃ SMax, 0 < SMax ∧ SInitial ≤ SMax ∧
      ∀ d S A, dMin ≤ d → 0 < S → S ≤ SMax → Real.sqrt (d / (4 * Cstar * S)) ≤ A →
        0 < A ∧ 2 * dMin ≤ A / 8 ∧ max 0 (Real.log (frontier / A)) / decay ≤ SMax := by
  obtain ⟨dMin, hdMin, SMax, hSMax, hSle, hbound⟩ := exists_diffuse_regeneration_bounds
    (decay := decay) (frontier := 2 * frontier * Real.sqrt Cstar) (gain := 1 / (16 * Real.sqrt Cstar))
    hdecay (by positivity) (by positivity) hdInitial hSInitial
  refine ⟨dMin, hdMin, SMax, hSMax, hSle, fun d S A hd hS hSS hA => ?_⟩
  obtain ⟨hcharge, hwindow⟩ := hbound d S hd hS hSS
  have hdpos := hdMin.1.trans_le hd
  have hApos : 0 < A := (Real.sqrt_pos.mpr (div_pos hdpos (by positivity))).trans_le hA
  have hParent : Real.sqrt (d / (4 * Cstar * S)) = Real.sqrt (d / S) / (2 * Real.sqrt Cstar) := by
    rw [show d / (4 * Cstar * S) = (d / S) / (4 * Cstar) by field_simp [hCstar.ne', hS.ne'],
      Real.sqrt_div (div_nonneg hdpos.le hS.le),
      Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ)), show Real.sqrt 4 = 2 by norm_num]
  have hParentInv : frontier / Real.sqrt (d / (4 * Cstar * S)) =
      2 * frontier * Real.sqrt Cstar * Real.sqrt (S / d) := by
    rw [hParent, Real.sqrt_div hS.le, Real.sqrt_div hdpos.le]
    field_simp [(Real.sqrt_pos.mpr hdpos).ne', (Real.sqrt_pos.mpr hS).ne', (Real.sqrt_pos.mpr hCstar).ne']
  refine ⟨hApos, ?_, ?_⟩
  · refine hcharge.trans ?_
    calc
      _ = Real.sqrt (d / (4 * Cstar * S)) / 8 := by
        rw [hParent]
        field_simp [(Real.sqrt_pos.mpr hCstar).ne']
        ring
      _ ≤ _ := div_le_div_of_nonneg_right hA (by norm_num)
  · have hratio : frontier / A ≤ frontier / Real.sqrt (d / (4 * Cstar * S)) :=
      div_le_div_of_nonneg_left hfrontier.le (by positivity) hA
    rw [hParentInv] at hratio
    have hlog := Real.strictMonoOn_log.monotoneOn (show frontier / A ∈ Ioi 0 from div_pos hfrontier hApos)
      (show 2 * frontier * Real.sqrt Cstar * Real.sqrt (S / d) ∈ Ioi 0 from by
        exact mul_pos (by positivity) (Real.sqrt_pos.mpr (div_pos hS hdpos))) hratio
    exact (div_le_div_of_nonneg_right (max_le_max le_rfl hlog) hdecay.le).trans hwindow

/-- A finite sequence of backwards regenerations either finds an exit or
    records paid parent times whose forward residence intervals fit inside
    the original lifespan and are separated by at least their width.
    The bundle type can already incorporate the invariant charge and window. -/
theorem exists_diffuse_regeneration_depth {Bundle : Type*} {Exit : Prop}
    {terminal : Bundle → ℝ} {paid : ℝ → Prop} {reset span gap width : ℝ}
    (hspan : 0 < span) (hwidth : 0 ≤ width) (hwidthGap : width ≤ gap)
    (advance : ∀ b, reset + span + 2 * span ≤ terminal b →
      Exit ∨ ∃ b', gap ≤ terminal b - terminal b' ∧ terminal b - terminal b' ≤ 2 * span ∧ paid (terminal b'))
    {N : ℕ} {b : Bundle} (hlife : reset + span + (N : ℝ) * (2 * span) ≤ terminal b) :
    Exit ∨ ∃ times : List ℝ, times.length = N ∧ times.Pairwise (fun t s => s + width ≤ t) ∧
      ∀ t ∈ times, t ∈ Icc reset (terminal b - width) ∧ paid t := by
  induction N generalizing b with
  | zero => exact Or.inr ⟨[], rfl, List.Pairwise.nil, by simp⟩
  | succ N ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at hlife
    have hstep : reset + span + 2 * span ≤ terminal b := by
      linarith only [hlife, (show 0 ≤ (N : ℝ) * (2 * span) by positivity)]
    rcases advance b hstep with hexit | ⟨b', hgap, hcost, hpaid⟩
    · exact Or.inl hexit
    have hremain : reset + span + (N : ℝ) * (2 * span) ≤ terminal b' := by linarith only [hlife, hcost]
    rcases ih hremain with hexit | ⟨times, hlength, hsep, htimes⟩
    · exact Or.inl hexit
    have hb' : terminal b' ≤ terminal b - width := by linarith only [hgap, hwidthGap]
    have hb'le : terminal b' ≤ terminal b := hb'.trans (sub_le_self _ hwidth)
    have hreset : reset ≤ terminal b' := by
      linarith only [hremain, hspan, (show 0 ≤ (N : ℝ) * (2 * span) by positivity)]
    refine Or.inr ⟨terminal b' :: times, by simp [hlength], .cons (fun t ht => ?_) hsep, ?_⟩
    · linarith only [(htimes t ht).1.2]
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨⟨hreset, hb'⟩, hpaid⟩
      · obtain ⟨htime, hp⟩ := htimes t ht
        exact ⟨⟨htime.1, htime.2.trans (sub_le_sub_right hb'le _)⟩, hp⟩

/-- The number of available paid generations is the truncated floor of the
    remaining lifespan divided by twice the invariant window. -/
theorem exists_diffuse_regeneration_floor_depth {Bundle : Type*} {Exit : Prop}
    {terminal : Bundle → ℝ} {paid : ℝ → Prop} {reset span gap width : ℝ}
    (hspan : 0 < span) (hwidth : 0 ≤ width) (hwidthGap : width ≤ gap)
    (advance : ∀ b, reset + span + 2 * span ≤ terminal b →
      Exit ∨ ∃ b', gap ≤ terminal b - terminal b' ∧ terminal b - terminal b' ≤ 2 * span ∧ paid (terminal b'))
    (b : Bundle) :
    Exit ∨ ∃ times : List ℝ, times.length = ⌊(terminal b - reset - span) / (2 * span)⌋₊ ∧
      times.Pairwise (fun t s => s + width ≤ t) ∧
      ∀ t ∈ times, t ∈ Icc reset (terminal b - width) ∧ paid t := by
  by_cases h : 0 ≤ terminal b - reset - span
  · refine exists_diffuse_regeneration_depth hspan hwidth hwidthGap advance ?_
    have hfloor := Nat.floor_le (div_nonneg h (by positivity : 0 ≤ 2 * span))
    have htime := (le_div_iff₀ (by positivity : 0 < 2 * span)).mp hfloor
    linarith only [htime]
  · refine Or.inr ⟨[], ?_, List.Pairwise.nil, by simp⟩
    rw [Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (by positivity))]
    rfl

private theorem residence_payments_le_measure (μ : Measure ℝ) [IsFiniteMeasure μ]
    {toPhysical : ℝ → ℝ} (hphysical : Monotone toPhysical) {width floor r s : ℝ} (hwidth : 0 ≤ width)
    {times : List ℝ} (hsep : times.Pairwise (fun t q => q + width ≤ t))
    (hfit : ∀ t ∈ times, t ∈ Icc r (s - width))
    (hpaid : ∀ t ∈ times, floor ≤ (μ (Ioc (toPhysical t) (toPhysical (t + width)))).toReal) :
    (times.length : ℝ) * floor ≤ (μ (Ioc (toPhysical r) (toPhysical s))).toReal := by
  induction times generalizing s with
  | nil => simpa only [List.length_nil, Nat.cast_zero, zero_mul] using ENNReal.toReal_nonneg
  | cons t times ih =>
    obtain ⟨hbefore, hsep⟩ := List.pairwise_cons.mp hsep
    have ht := hfit t List.mem_cons_self
    have hts : t + width ≤ s := by linarith only [ht.2]
    have hrest := ih (s := t) hsep
      (fun q hq => ⟨(hfit q (List.mem_cons_of_mem _ hq)).1, by linarith only [hbefore q hq]⟩)
      (fun q hq => hpaid q (List.mem_cons_of_mem _ hq))
    have hfirst := (hpaid t List.mem_cons_self).trans
      (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Ioc_subset_Ioc_right (hphysical hts))))
    have hrsplit :
        (μ (Ioc (toPhysical r) (toPhysical t))).toReal + (μ (Ioc (toPhysical t) (toPhysical s))).toReal =
          (μ (Ioc (toPhysical r) (toPhysical s))).toReal := by
      have hdisjoint : Disjoint (Ioc (toPhysical r) (toPhysical t)) (Ioc (toPhysical t) (toPhysical s)) :=
        disjoint_left.mpr fun _ hq hq' => hq'.1.not_ge hq.2
      rw [← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _),
        ← measure_union hdisjoint measurableSet_Ioc,
        Ioc_union_Ioc_eq_Ioc (hphysical ht.1) (hphysical ((le_add_of_nonneg_right hwidth).trans hts))]
    simpa only [List.length_cons, Nat.cast_succ, add_mul, one_mul, hrsplit] using add_le_add hrest hfirst

/-- As long as each regeneration has either an exit or the stated local
    residence payment, the floor depth forces a payment against the physical
    dissipation on the entire reset interval. -/
theorem SolvesOn.diffuse_regeneration_floor_payment {Bundle : Type*} {Exit : Prop}
    {T ν scale origin span gap width charge r s : ℝ} {terminal : Bundle → ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (hscale : 0 < scale) (hspan : 0 < span) (hwidth : 0 ≤ width) (hwidthGap : width ≤ gap)
    (a : Space) (b : Bundle) (hterminal : terminal b = normalizedTime scale origin s)
    (advance : ∀ current, normalizedTime scale origin r + span + 2 * span ≤ terminal current →
      Exit ∨ ∃ next, gap ≤ terminal current - terminal next ∧ terminal current - terminal next ≤ 2 * span ∧
        charge / scale ≤ (dissipationMeasure T ν a u
          (Ioc (physicalTime scale origin (terminal next)) (physicalTime scale origin (terminal next + width)))).toReal) :
    Exit ∨ (⌊(scale ^ 2 * (s - r) - span) / (2 * span)⌋₊ : ℝ) * (charge / scale) ≤
      (dissipationMeasure T ν a u (Ioc r s)).toReal := by
  let μ := dissipationMeasure T ν a u
  letI : IsFiniteMeasure μ := dissipationMeasure_finite hu hν a
  rcases exists_diffuse_regeneration_floor_depth (terminal := terminal) (reset := normalizedTime scale origin r)
    (paid := fun t => charge / scale ≤ (μ (Ioc (physicalTime scale origin t)
      (physicalTime scale origin (t + width)))).toReal) hspan hwidth hwidthGap advance b with
    hexit | ⟨times, hlength, hsep, htimes⟩
  · exact Or.inl hexit
  have hpay := residence_payments_le_measure μ (physicalTime_monotone scale origin) hwidth hsep
    (fun t ht => (htimes t ht).1) (fun t ht => (htimes t ht).2)
  have hlife : terminal b - normalizedTime scale origin r = scale ^ 2 * (s - r) := by
    rw [hterminal]
    unfold normalizedTime
    ring
  rw [hlength, hlife, hterminal] at hpay
  simp only [physicalTime_normalizedTime hscale.ne'] at hpay
  exact Or.inr hpay

/-- The number of available generations grows quadratically in the scale
    for a fixed positive physical lifespan. Their total payment therefore
    exceeds the budget at an explicit scale, even with reciprocal-scale
    payment per generation. -/
theorem diffuse_regeneration_budget_lt_floor_payment {budget charge scale span lifespan : ℝ}
    (hcharge : 0 < charge) (hscale : 1 ≤ scale) (hspan : 0 < span)
    (hlarge : 2 * span * budget / charge + 3 * span < lifespan * scale) :
    budget < (⌊(scale ^ 2 * lifespan - span) / (2 * span)⌋₊ : ℝ) * (charge / scale) := by
  have hs := zero_lt_one.trans_le hscale
  have hspan' : 0 < 2 * span := by positivity
  have hscaled := mul_lt_mul_of_pos_right hlarge hs
  have hconstant : 3 * span ≤ 3 * span * scale := le_mul_of_one_le_right (by positivity) hscale
  have hLife : budget / (charge / scale) + 1 < (scale ^ 2 * lifespan - span) / (2 * span) := by
    apply (lt_div_iff₀ hspan').mpr
    rw [div_div_eq_mul_div]
    calc
      _ = (2 * span * budget / charge) * scale + 2 * span := by ring
      _ < _ := by linarith only [hscaled, hconstant]
  have hfloor := hLife.trans (Nat.lt_floor_add_one ((scale ^ 2 * lifespan - span) / (2 * span)))
  exact (div_lt_iff₀ (div_pos hcharge hs)).mp (lt_of_add_lt_add_right hfloor)

/-- After a fixed regular reset, normalized lifespans of roots with
    diverging scale and terminal times approaching `T` eventually force an
    exit whenever the local regeneration alternative is available. The
    competing paid chain would exceed the physical Leray budget. -/
theorem SolvesOn.diffuse_regeneration_eventually_exit {Bundle : ℕ → Type*} {Exit : ℕ → Prop}
    {T ν r span gap width charge : ℝ} {scale origin time : ℕ → ℝ}
    {terminal : ∀ n, Bundle n → ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hrT : r < T)
    (hspan : 0 < span) (hwidth : 0 ≤ width) (hwidthGap : width ≤ gap) (hcharge : 0 < charge)
    (hscale : Tendsto scale atTop atTop) (htime : Tendsto time atTop (𝓝 T))
    (a : Space) (root : ∀ n, Bundle n) (hroot : ∀ n, terminal n (root n) = normalizedTime (scale n) (origin n) (time n))
    (advance : ∀ᶠ n in atTop, ∀ current,
      normalizedTime (scale n) (origin n) r + span + 2 * span ≤ terminal n current →
        Exit n ∨ ∃ next, gap ≤ terminal n current - terminal n next ∧ terminal n current - terminal n next ≤ 2 * span ∧
          charge / scale n ≤ (dissipationMeasure T ν a u
            (Ioc (physicalTime (scale n) (origin n) (terminal n next))
              (physicalTime (scale n) (origin n) (terminal n next + width)))).toReal) :
    ∀ᶠ n in atTop, Exit n := by
  let budget := cellEnergy a u₀ / 2
  have hbudget : 0 ≤ budget := div_nonneg (cellEnergy_nonneg _ _) (by norm_num)
  let δ := (T - r) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith only [hrT]
  have hrδ : r + δ < T := by dsimp only [δ]; linarith only [hrT]
  let need := 2 * span * budget / charge + 3 * span
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hscale (max 1 (need / δ + 1))
  filter_upwards [(eventually_ge_atTop N).mono hN, (tendsto_order.mp htime).1 _ hrδ, advance] with n hn htn ha
  have hsn : 1 ≤ scale n := (le_max_left _ _).trans hn
  have hsn' := zero_lt_one.trans_le hsn
  have hneed : need / δ < scale n :=
    (lt_add_one _).trans_le ((le_max_right _ _).trans hn)
  have hlarge : need < (time n - r) * scale n := by
    refine ((div_lt_iff₀ hδ).mp hneed).trans_le ?_
    rw [mul_comm (scale n) δ]
    exact mul_le_mul_of_nonneg_right (by linarith only [htn]) hsn'.le
  have hlimit : (dissipationMeasure T ν a u (Ioc r (time n))).toReal ≤ budget := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((measure_mono (subset_univ (Ioc r (time n)))).trans (dissipationMeasure_univ_le hu hν a))
    exact h.trans_eq (ENNReal.toReal_ofReal hbudget)
  rcases hu.diffuse_regeneration_floor_payment hν hsn' hspan hwidth hwidthGap a (root n) (hroot n) ha with he | hp
  · exact he
  · exact ((diffuse_regeneration_budget_lt_floor_payment hcharge hsn hspan hlarge).not_ge (hp.trans hlimit)).elim

end NavierStokes
