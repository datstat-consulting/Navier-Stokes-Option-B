import OptionB
import BranchLedger
import MaximalSolutions
import VelocityUniqueness
import LocalExistence
import SourcePayment

/-!
# Continuation theorem with the analytic inputs exposed

Local smooth existence and velocity uniqueness give the maximal solution
dichotomy. The remaining hypothesis concerns the charged chain and its two
shell alternatives.
-/

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NavierStokes

structure ChargedScaleChain where
  scale : ℕ → ℝ
  payment : ℕ → ℝ
  shellRatio : ℝ
  rootCharge : ℝ
  budget : ℝ
  scaleTendsToInfinity : Tendsto scale atTop atTop
  scalePositive : ∀ j, 0 < scale j
  shellRatioGtOne : 1 < shellRatio
  rootChargePositive : 0 < rootCharge
  rootPayment : ∀ j, rootCharge * (scale j)⁻¹ ≤ payment j
  prefixBudget : ∀ N, ∑ j ∈ Finset.range N, payment j ≤ budget

/-- A family of paid stopping intervals gives the quantitative chain ledger. -/
noncomputable def chargedScaleChain_of_dissipation_payments {T ν : ℝ} {u₀ : Space → Space}
    {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν)
    (a : Space) (owned : ℕ → Set ℝ) (hmeas : ∀ j, MeasurableSet (owned j)) (M : ℕ)
    (hoverlap : ∀ N t, {j | j < N ∧ t ∈ owned j}.ncard ≤ M)
    (scale : ℕ → ℝ) (hscale : Tendsto scale atTop atTop) (hpos : ∀ j, 0 < scale j)
    {R charge : ℝ} (hR : 1 < R) (hcharge : 0 < charge)
    (hpay : ∀ j, charge * (scale j)⁻¹ ≤ (dissipationMeasure T ν a u (owned j)).toReal) :
    ChargedScaleChain where
  scale := scale
  payment j := (dissipationMeasure T ν a u (owned j)).toReal
  shellRatio := R
  rootCharge := charge
  budget := (M : ℝ) * (cellEnergy a u₀ / 2)
  scaleTendsToInfinity := hscale
  scalePositive := hpos
  shellRatioGtOne := hR
  rootChargePositive := hcharge
  rootPayment := hpay
  prefixBudget N := dissipation_ownership_prefix_le hu hν a owned hmeas N M (hoverlap N)

structure PaidStoppingInterval (μ : Measure ℝ) (T charge : ℝ) where
  left : ℝ
  right : ℝ
  scale : ℝ
  leftNonneg : 0 ≤ left
  leftLtRight : left < right
  rightLtTerminal : right < T
  scalePositive : 0 < scale
  payment : charge * scale⁻¹ ≤ (μ (Ioc left right)).toReal

noncomputable def PaidStoppingInterval.of_periodic_source_charge {T ν scale origin r s K d : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hscale : 0 < scale)
    (hr : 0 ≤ r) (hrs : r < s) (hs : s < T) (a : Space) (hK : 0 < K)
    (G : ℝ → Lp ℂ 2 ((normalizedFrequencyMeasure scale).prod (normalizedFrequencyMeasure scale))) :
    let I := Ioc (normalizedTime scale origin r) (normalizedTime scale origin s)
    let F := normalizedFourierSourceAt hu hscale origin
    IntegrableOn (fun t => ⟪F t, G t⟫_ℂ) I →
    (∀ᵐ t ∂volume.restrict I, ‖G t‖ ≤ K) → d ≤ ‖∫ t in I, ⟪F t, G t⟫_ℂ‖ →
    PaidStoppingInterval (dissipationMeasure T ν a u) T (ν * d / K) := by
  intro I F hpair hG hcharge
  exact ⟨r, s, scale, hr, hrs, hs, hscale,
    root_payment_of_periodic_source_charge hu hν hscale hr hrs.le hs a hK G hpair hG hcharge⟩

/-- Restarting past the previous interval preserves ownership and sends the selected times to
    the terminal time. Each restart can impose a condition for its index
    and a freely chosen lower scale bound. -/
theorem exists_chronological_paid_intervals_with_index {μ : Measure ℝ} {T charge : ℝ} (hT : 0 < T)
    (P : ℕ → PaidStoppingInterval μ T charge → Prop)
    (restart : ∀ n : ℕ, ∀ r ∈ Ico 0 T, ∀ q : ℝ, ∃ w : PaidStoppingInterval μ T charge,
      P n w ∧ r < w.left ∧ q ≤ w.scale) :
    ∃ w : ℕ → PaidStoppingInterval μ T charge,
      (∀ n, P n (w n)) ∧
      (∀ n, (w n).right < (w (n + 1)).left) ∧
      Tendsto (fun n => (w n).scale) atTop atTop ∧
      Tendsto (fun n => (w n).left) atTop (𝓝 T) := by
  have hnext (n : ℕ) (prev : PaidStoppingInterval μ T charge) :
      ∃ w : PaidStoppingInterval μ T charge,
        P (n + 1) w ∧ max prev.right (T - 1 / ((n : ℝ) + 1)) < w.left ∧ (n : ℝ) + 1 ≤ w.scale := by
    apply restart (n + 1)
    exact ⟨prev.leftNonneg.trans (prev.leftLtRight.le.trans (le_max_left _ _)),
      max_lt prev.rightLtTerminal (sub_lt_self _ (by positivity))⟩
  choose next hnext using hnext
  obtain ⟨first, hfirst, _, _⟩ := restart 0 0 ⟨le_rfl, hT⟩ 0
  let w : ℕ → PaidStoppingInterval μ T charge := Nat.rec first next
  have hwP (n : ℕ) : P n (w n) := by
    cases n with
    | zero => exact hfirst
    | succ n => exact (hnext n (w n)).1
  have hstep (n : ℕ) := (hnext n (w n)).2
  have hchrono (n : ℕ) : (w n).right < (w (n + 1)).left :=
    (le_max_left _ _).trans_lt (hstep n).1
  have hmono : StrictMono (fun n => (w n).left) :=
    strictMono_nat_of_lt_succ fun n => (w n).leftLtRight.trans (hchrono n)
  have hscale (n : ℕ) : (n : ℝ) ≤ (w n).scale := by
    cases n with
    | zero => simpa using first.scalePositive.le
    | succ n => simpa only [Nat.cast_succ] using (hstep n).2
  refine ⟨w, hwP, hchrono, ?_, ?_⟩
  · exact tendsto_atTop.2 fun b => (tendsto_atTop.1 tendsto_natCast_atTop_atTop b).mono
      fun n hn => hn.trans (hscale n)
  · apply tendsto_order.2
    constructor
    · intro b hb
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hb)
      have hleft : b < (w (n + 1)).left :=
        (by linarith : b < T - 1 / ((n : ℝ) + 1)).trans
          ((le_max_right _ _).trans_lt (hstep n).1)
      filter_upwards [eventually_ge_atTop (n + 1)] with m hm
      exact hleft.trans_le (hmono.monotone hm)
    · intro b hb
      exact Filter.Eventually.of_forall fun n =>
        (w n).leftLtRight.trans ((w n).rightLtTerminal.trans hb)

theorem exists_chronological_paid_intervals_with {μ : Measure ℝ} {T charge : ℝ} (hT : 0 < T)
    (P : PaidStoppingInterval μ T charge → Prop)
    (restart : ∀ r ∈ Ico 0 T, ∀ q : ℝ, ∃ w : PaidStoppingInterval μ T charge,
      P w ∧ r < w.left ∧ q ≤ w.scale) :
    ∃ w : ℕ → PaidStoppingInterval μ T charge,
      (∀ n, P (w n)) ∧
      (∀ n, (w n).right < (w (n + 1)).left) ∧
      Tendsto (fun n => (w n).scale) atTop atTop ∧
      Tendsto (fun n => (w n).left) atTop (𝓝 T) :=
  exists_chronological_paid_intervals_with_index hT (fun _ => P) (fun _ => restart)

theorem exists_chronological_paid_intervals {μ : Measure ℝ} {T charge : ℝ} (hT : 0 < T)
    (restart : ∀ r ∈ Ico 0 T, ∀ q : ℝ, ∃ w : PaidStoppingInterval μ T charge,
      r < w.left ∧ q ≤ w.scale) :
    ∃ w : ℕ → PaidStoppingInterval μ T charge,
      (∀ n, (w n).right < (w (n + 1)).left) ∧
      Tendsto (fun n => (w n).scale) atTop atTop ∧
      Tendsto (fun n => (w n).left) atTop (𝓝 T) := by
  obtain ⟨w, _, hw⟩ := exists_chronological_paid_intervals_with hT (fun _ => True) fun r hr q => by
    obtain ⟨w, hw⟩ := restart r hr q
    exact ⟨w, trivial, hw⟩
  exact ⟨w, hw⟩

noncomputable def chargedScaleChain_of_chronological_intervals {T ν : ℝ} {u₀ : Space → Space}
    {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν)
    (a : Space) {R charge : ℝ} (hR : 1 < R) (hcharge : 0 < charge)
    (w : ℕ → PaidStoppingInterval (dissipationMeasure T ν a u) T charge)
    (hchrono : ∀ n, (w n).right < (w (n + 1)).left)
    (hscale : Tendsto (fun n => (w n).scale) atTop atTop) : ChargedScaleChain := by
  let owned (j : ℕ) := Ioc (w j).left (w j).right
  have hmono : StrictMono (fun n => (w n).left) :=
    strictMono_nat_of_lt_succ fun n => (w n).leftLtRight.trans (hchrono n)
  have hoverlap (N : ℕ) (t : ℝ) : {j | j < N ∧ t ∈ owned j}.ncard ≤ 1 := by
    have hfin : {j | j < N ∧ t ∈ owned j}.Finite := (finite_Iio N).subset fun _ hj => hj.1
    apply (ncard_le_one hfin).mpr
    intro j hj k hk
    have hnot {i l : ℕ} (hil : i < l) (hi : t ∈ owned i) (hl : t ∈ owned l) : False :=
      (not_lt_of_ge hi.2) (((hchrono i).trans_le (hmono.monotone (Nat.succ_le_of_lt hil))).trans hl.1)
    exact le_antisymm (le_of_not_gt (fun h => hnot h hk.2 hj.2))
      (le_of_not_gt (fun h => hnot h hj.2 hk.2))
  exact chargedScaleChain_of_dissipation_payments hu hν a owned (fun _ => measurableSet_Ioc)
    1 hoverlap (fun n => (w n).scale) hscale (fun n => (w n).scalePositive) hR hcharge
    (fun n => (w n).payment)

/-- The bounded-occupation branch must be excluded by the lacunary
    root-chart and phase-space closure arguments in the manuscript. -/
def LacunaryClosure (c : ChargedScaleChain) : Prop :=
  ∀ roots : ℕ → ℕ, StrictMono roots → (∀ k, FutureMinimum c.scale (roots k)) →
    Summable (fun j => (c.scale j)⁻¹) →
    (∃ M : ℕ, ∀ k m, shellOccupation c.scale c.shellRatio (roots k) m ≤ M) → False

/-- The recurrent-shell argument must give one uniform floor for fresh
    payments on every finite prefix, against the same physical budget. -/
def RecurrentClosure (c : ChargedScaleChain) : Prop :=
  ∀ roots : ℕ → ℕ, StrictMono roots → (∀ k, FutureMinimum c.scale (roots k)) →
    (∃ m : ℕ → ℕ,
      Tendsto (fun k => shellOccupation c.scale c.shellRatio (roots k) (m k)) atTop atTop) →
    ∃ floor : ℝ, 0 < floor ∧ ∀ N : ℕ, (N : ℝ) * floor ≤ c.budget

def StoppingTreeClosure : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ u₀ : Space → Space, SmoothPeriodicSolenoidal u₀ →
    spatialMean u₀ = 0 → ∀ T, FiniteTerminalTime ν u₀ T →
    ∃ c : ChargedScaleChain, LacunaryClosure c ∧ RecurrentClosure c

theorem optionB_of_stopping_tree (maximal : MaximalSolutionDichotomy)
    (stoppingTree : StoppingTreeClosure) : OptionB := by
  apply optionB_of_excludes_finite_terminal maximal
  intro ν hν u₀ hu hmean T hT
  obtain ⟨c, hlac, hrec⟩ := stoppingTree ν hν u₀ hu hmean T hT
  exact no_surviving_scale_chain c.scaleTendsToInfinity c.shellRatioGtOne c.scalePositive
    c.rootChargePositive c.rootPayment c.prefixBudget hlac hrec

theorem optionB_of_local_and_stopping_tree (localExistence : MeanZeroLocalExistence)
    (velocityUniqueness : PeriodicVelocityUniqueness) (stoppingTree : StoppingTreeClosure) :
    OptionB := optionB_of_stopping_tree
      (maximal_solution_dichotomy_of_local localExistence velocityUniqueness) stoppingTree

theorem optionB_of_local_existence_and_stopping_tree (localExistence : MeanZeroLocalExistence)
    (stoppingTree : StoppingTreeClosure) : OptionB :=
  optionB_of_local_and_stopping_tree localExistence periodic_velocity_uniqueness stoppingTree

theorem periodic_maximal_solution_dichotomy : MaximalSolutionDichotomy :=
  maximal_solution_dichotomy_of_local meanZeroLocalExistence periodic_velocity_uniqueness

theorem optionB_of_stopping_tree_closure (stoppingTree : StoppingTreeClosure) : OptionB :=
  optionB_of_stopping_tree periodic_maximal_solution_dichotomy stoppingTree

end NavierStokes
