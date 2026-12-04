import PeriodicRecurrentRawAffineParent

open MeasureTheory Set

namespace NavierStokes.RecurrentBlockBandExit.RegeneratedRetest

local notation "Register" => Finset FloorTaylorEvent
local notation "CellLabel" => Bool × (WaveVector × WaveVector × WaveVector)

/-- Subdivide a physical interval into windows of uniformly bounded
    duration in the normalized time. -/
theorem exists_shortAffine_interval_partition {r q scale window : ℝ}
    (hrq : r < q) (hwindow : 0 < window) :
    ∃ count > (0 : ℕ), ∃ time : ℕ → ℝ, time 0 = r ∧ time count = q ∧
      (∀ t ∈ Icc r q, ∃ j < count, t ∈ Icc (time j) (time (j + 1))) ∧
      ∀ j < count, r ≤ time j ∧ time j < time (j + 1) ∧ time (j + 1) ≤ q ∧
        scale ^ 2 * (time (j + 1) - time j) ≤ window := by
  let length := scale ^ 2 * (q - r)
  let count := max 1 ⌈length / window⌉₊
  have hcount : 0 < count := Nat.zero_lt_one.trans_le (le_max_left _ _)
  have hcount' : 0 < (count : ℝ) := by exact_mod_cast hcount
  have hlarge : length / window ≤ (count : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈length / window⌉₊)
  let width := (q - r) / (count : ℝ)
  have hwidth : 0 < width := div_pos (sub_pos.mpr hrq) hcount'
  have hwidth' : scale ^ 2 * width ≤ window := by
    change scale ^ 2 * ((q - r) / (count : ℝ)) ≤ window
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hcount').mpr (((div_le_iff₀ hwindow).mp hlarge).trans_eq (mul_comm _ _))
  let time (j : ℕ) := r + (j : ℝ) * width
  have htime₀ : time 0 = r := by simp [time]
  have htimeEnd : time count = q := by
    dsimp only [time, width]
    field_simp [hcount'.ne']
    ring
  have hmono : StrictMono time := by
    intro i j hij
    have hcast : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
    exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_right hcast hwidth)
  refine ⟨count, hcount, time, htime₀, htimeEnd, ?_, ?_⟩
  · intro t ht
    have hexists : ∃ j, t ≤ time j := ⟨count, ht.2.trans_eq htimeEnd.symm⟩
    have hle := Nat.find_min' hexists (ht.2.trans_eq htimeEnd.symm)
    have hhit := Nat.find_spec hexists
    cases hc : Nat.find hexists with
    | zero =>
      rw [hc] at hhit
      exact ⟨0, hcount, htime₀.symm ▸ ht.1, hhit.trans (hmono.monotone (Nat.zero_le 1))⟩
    | succ j =>
      have hbefore : j < Nat.find hexists := by rw [hc]; exact Nat.lt_succ_self j
      rw [hc] at hhit hle
      exact ⟨j, Nat.lt_of_succ_le hle, (lt_of_not_ge (Nat.find_min hexists hbefore)).le, hhit⟩
  · intro j hj
    refine ⟨htime₀ ▸ hmono.monotone (Nat.zero_le j), hmono (Nat.lt_succ_self j),
      (hmono.monotone (Nat.succ_le_of_lt hj)).trans_eq htimeEnd, ?_⟩
    convert hwidth' using 1
    dsimp only [time]
    push_cast
    ring

set_option maxHeartbeats 3300000 in
/-- The regenerated first-crossing prefix has one finite registry of the
    raw-threshold affine parents from all its short restarted windows. -/
theorem exists_primary_affineRawWork_prefixRegistry
    {T ν r s scale B floor charge detector testConstant aboveTestConstant b payment q terminal E₀ window : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {seeds : Finset WaveVector}
    {e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
    {regs : e.RegeneratedInputRegistries b payment} {basePoint : Space}
    {ret : RegeneratedRetest regs basePoint} {S : Register → Finset ℕ}
    {hS : ∀ active, S active ⊆ Finset.range ret.cutoff} {active : Register} {i : CellLabel}
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hr : 0 ≤ r) (hs : s < T)
    (hterminal : 0 ≤ terminal) (hE₀ : 1 < E₀) (hwindow : 0 < window)
    (τ : ℕ → ℝ) (hτ : ∀ j, 0 < τ j)
    (hM : 1 ≤ max 0 floor) (hMscale : max 0 floor ≤ scale ^ (5 / 9 : ℝ))
    (hprefix : ret.PrefixReceiverBound S hS terminal) (hcross : ret.FirstCrossing S hS active i q)
    (htail : (dissipationMeasure T ν 0 u (Ioo r T)).toReal < affineFramePayment ν E₀ window)
    (scaleUnit : ℝˣ) (hunit : (scaleUnit : ℝ) = scale)
    (hchart : e.taylorChart = FloorTaylorChart.of_smooth_center
      (inv_pos.mpr (zero_lt_one.trans_le e.scale_ge_one)) e.taylorChart.center e.taylorChart.centerContinuous) :
    ∃ count > (0 : ℕ), ∃ time : ℕ → ℝ, time 0 = r ∧ time count = q ∧
      (∀ t ∈ Icc r q, ∃ j < count, t ∈ Icc (time j) (time (j + 1))) ∧
      ∃ events : Register, (∀ x ∈ events, x.2 ∈ Ico r q) ∧
      let wide := ret.addSourceEvents events
      ret.events ⊆ wide.events ∧
      ∀ j < count, r ≤ time j ∧ time j < time (j + 1) ∧ time (j + 1) ≤ q ∧
        scale ^ 2 * (time (j + 1) - time j) ≤ window ∧
        let a := time j
        let clock := physicalTime scaleUnit a
        let duration := (scaleUnit : ℝ) ^ 2 * (time (j + 1) - a)
        let frame (t : ℝ) := (e.taylorFrame a).symm.trans (e.taylorFrame (clock t))
        let M := max 0 floor
        let center := e.taylorChart.center ∘ clock
        let test := ret.cellTest active (S active) (hS active) i
        let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
        let Ψ := affinePullbackMovingTest scaleUnit a center frame (test.movingTaylorReceiverAt e.taylorChart M c)
        let raw (z : ℝ) := ∫ t in (0 : ℝ)..z, parabolicAffineMovingLowSourceTrace scaleUnit a M u center frame Ψ t
        ∃ modes : Finset WaveVector, (0 : WaveVector) ∉ modes ∧ ∃ records : Finset (Unit × ℝ),
          ∀ z ∈ Icc 0 duration, τ j < |raw z| →
            ∃ v ∈ Ioo 0 z, ∃ x ∈ events, ((), v) ∈ records ∧ τ j / 2 ≤ |raw v| ∧
              AffineRecordedParent hu r a (clock v) M (3 * τ j / 4) modes x ∧
              (x ∈ active ∨ (∃ n ∈ ownershipInputClusterModes x.1, frequencyMagnitude n < heatInputFloor scale) ∨
                (x ∉ active ∧ x ∈ wide.admittedHeatEvents)) := by
  classical
  have hrq : r < q := by obtain ⟨_, _, hq, _⟩ := hcross; exact hq.1
  obtain ⟨count, hcount, time, hzero, hend, hcover, hwindowAt⟩ :=
    exists_shortAffine_interval_partition (scale := scale) hrq hwindow
  have hlocal (j : Fin count) :=
    let hj := hwindowAt j j.isLt
    exists_primary_affineRawWork_parentRegistry hν hmean hr hs hterminal hE₀ hwindow (hτ j) hM hMscale
      hprefix hcross htail hj.1 hj.2.1.le hj.2.2.1 hj.2.2.2 scaleUnit hunit hchart
  choose modes hmodes records localEvents hcard hforward hback cutoff hcutoff hretained hbands hrecord using hlocal
  let events := ((Finset.univ : Finset (Fin count)).biUnion localEvents).filter (fun x => x.2 ∈ Ico r q)
  refine ⟨count, hcount, time, hzero, hend, hcover, events, ?_, ret.events_subset_addSourceEvents events, ?_⟩
  · exact fun _ hx => (Finset.mem_filter.mp hx).2
  · intro j hj
    let k : Fin count := ⟨j, hj⟩
    obtain ⟨hra, hab, hbq, hshort⟩ := hwindowAt j hj
    refine ⟨hra, hab, hbq, hshort, modes k, hmodes k, records k, ?_⟩
    intro z hz hbad
    obtain ⟨v, hv, x, hx, hrec, hwork, hxq, hparent, _⟩ := hrecord k z hz hbad
    have hx' : x ∈ events := Finset.mem_filter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hx⟩, hxq⟩
    refine ⟨v, hv, x, hx', hrec, hwork, hparent, ?_⟩
    by_cases hactive : x ∈ active
    · exact Or.inl hactive
    rcases ret.addSourceEvents_admitted_or_below events hx' with hadmit | hbelow
    · exact Or.inr (Or.inr ⟨hactive, hadmit⟩)
    · exact Or.inr (Or.inl hbelow)

end NavierStokes.RecurrentBlockBandExit.RegeneratedRetest
