import PeriodicAffineCollarWitnessedSaturation

open MeasureTheory Set

namespace NavierStokes

namespace AffineSampledCollarChart

/-- Express an owned chart on the common clock of the fixed block. -/
noncomputable def onClock (d : AffineSampledCollarChart) (scale origin : ℝ) : AffineSampledCollarChart :=
  let shift := normalizedTime scale origin d.origin
  { origin := origin
    left := d.left + shift
    right := d.right + shift
    cell := d.cell
    frame := fun t => d.frame (t - shift)
    center := fun t => d.center (t - shift)
    receiver := fun x => d.receiver (x.1, x.2 - shift) }

theorem clock_onClock (d : AffineSampledCollarChart) {scale : ℝ} (hscale : scale ≠ 0)
    (origin t : ℝ) :
    (d.onClock scale origin).clock scale (t + normalizedTime scale origin d.origin) = d.clock scale t := by
  dsimp only [onClock, clock, physicalTime, normalizedTime]
  field_simp [hscale]
  ring

theorem width_onClock (d : AffineSampledCollarChart) (scale origin : ℝ) :
    (d.onClock scale origin).right - (d.onClock scale origin).left = d.right - d.left := by
  dsimp only [onClock]
  ring

/-- Containment of the owned physical interval gives containment on the
    block clock used to choose the common sampled list. -/
theorem onClock_endpoints_in_block (d : AffineSampledCollarChart) {scale : ℝ} (hscale : scale ≠ 0)
    (origin r s : ℝ) (hr : r ≤ d.clock scale d.left) (hs : d.clock scale d.right ≤ s) :
    normalizedTime scale origin r ≤ (d.onClock scale origin).left ∧
      (d.onClock scale origin).right ≤ normalizedTime scale origin s := by
  have hInv (t : ℝ) : normalizedTime scale origin (d.clock scale t) =
      t + normalizedTime scale origin d.origin := by
    dsimp only [normalizedTime, clock, physicalTime]
    field_simp [hscale]
    ring
  have hMono := normalizedTime_monotone scale origin
  constructor
  · exact (hMono hr).trans_eq (hInv d.left)
  · exact (hInv d.right).symm.trans_le (hMono hs)

theorem highWork_onClock (d : AffineSampledCollarChart) {scale : ℝ} (hscale : scale ≠ 0)
    (E : AffineSampledCollarSection) (u : Velocity) (χ : Space → ℝ) (origin t : ℝ) :
    (d.onClock scale origin).highWork E u χ scale (t + normalizedTime scale origin d.origin) =
      d.highWork E u χ scale t := by
  dsimp only [highWork]
  rw [d.clock_onClock hscale origin t]
  simp only [onClock, add_sub_cancel_right]

theorem inputCollar_onClock (d : AffineSampledCollarChart) (E : AffineSampledCollarSection)
    (scale origin : ℝ) (second : Bool) (t : ℝ) :
    E.inputCollar (d.onClock scale origin) scale second (t + normalizedTime scale origin d.origin) =
      E.inputCollar d scale second t := by
  simp only [AffineSampledCollarSection.inputCollar, AffineSampledCollarSection.outputAnchors,
    onClock, add_sub_cancel_right]

/-- Common-clock translation keeps both the exact signed work and the
    original dissipation interval in physical time. -/
theorem isCharged_onClock_iff (d : AffineSampledCollarChart) {scale : ℝ} (hscale : scale ≠ 0)
    (E : AffineSampledCollarSection) (u : Velocity) (χ : Space → ℝ)
    (origin T ν reset hit δ budget : ℝ) :
    (d.onClock scale origin).IsCharged E u χ T ν scale reset hit δ budget ↔
      d.IsCharged E u χ T ν scale reset hit δ budget := by
  let shift := normalizedTime scale origin d.origin
  let d' := d.onClock scale origin
  have hLeft : d'.left = d.left + shift := rfl
  have hRight : d'.right = d.right + shift := rfl
  have hOrder : d'.left < d'.right ↔ d.left < d.right := by
    rw [hLeft, hRight]
    constructor <;> intro h <;> linarith
  have hL : d'.clock scale d'.left = d.clock scale d.left := d.clock_onClock hscale origin d.left
  have hR : d'.clock scale d'.right = d.clock scale d.right := d.clock_onClock hscale origin d.right
  have hInt (h : d.left ≤ d.right) :
      (∫ t in Ioc d'.left d'.right, d'.highWork E u χ scale t) =
        ∫ t in Ioc d.left d.right, d.highWork E u χ scale t := by
    have h' : d'.left ≤ d'.right := add_le_add h le_rfl
    rw [← intervalIntegral.integral_of_le h', ← intervalIntegral.integral_of_le h, hLeft, hRight]
    rw [← intervalIntegral.integral_comp_add_right (a := d.left) (b := d.right) (d'.highWork E u χ scale) shift]
    simp only [d', shift, d.highWork_onClock hscale]
  change d'.IsCharged E u χ T ν scale reset hit δ budget ↔ d.IsCharged E u χ T ν scale reset hit δ budget
  simp only [IsCharged, hL, hR, hOrder]
  constructor <;> rintro ⟨hleft, hlt, hright, hpay, hcharge⟩
  · exact ⟨hleft, hlt, hright, hpay, hInt hlt.le ▸ hcharge⟩
  · exact ⟨hleft, hlt, hright, hpay, (hInt hlt.le).symm ▸ hcharge⟩

/-- The selected record retains its exact input labels, first-hit time,
    and velocity test after putting its receiver on the common clock. -/
theorem parentAt_onClock_iff (d : AffineSampledCollarChart) {scale : ℝ} (hscale : scale ≠ 0)
    (E : AffineSampledCollarSection) (origin : ℝ)
    {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p)
    (events : Finset FloorTaylorEvent) (reset level R : ℝ) (x : FloorTaylorEvent) :
    (d.onClock scale origin).ParentAt E hu events scale reset level R x ↔
      d.ParentAt E hu events scale reset level R x := by
  let shift := normalizedTime scale origin d.origin
  let d' := d.onClock scale origin
  have hLeft : d'.left = d.left + shift := rfl
  have hRight : d'.right = d.right + shift := rfl
  have hBack (t : ℝ) : d'.clock scale t = d.clock scale (t - shift) := by
    have h := d.clock_onClock hscale origin (t - shift)
    change d'.clock scale ((t - shift) + shift) = _ at h
    simpa only [sub_add_cancel] using h
  have hCollar (second : Bool) (t : ℝ) :
      E.inputCollar d' scale second t = E.inputCollar d scale second (t - shift) := by
    have h := d.inputCollar_onClock E scale origin second (t - shift)
    change E.inputCollar d' scale second ((t - shift) + shift) = _ at h
    simpa only [sub_add_cancel] using h
  change d'.ParentAt E hu events scale reset level R x ↔ d.ParentAt E hu events scale reset level R x
  simp only [ParentAt, hLeft, hRight, hBack, hCollar, add_sub_cancel_right]
  constructor
  · rintro ⟨hEvent, t, ht, second, hEq, hTime, hStrict, hVelocity⟩
    exact ⟨hEvent, t - shift, ⟨(lt_sub_iff_add_lt).mpr ht.1, (sub_lt_iff_lt_add).mpr ht.2⟩,
      second, hEq, hTime, hStrict, hVelocity⟩
  · rintro ⟨hEvent, t, ht, second, hEq, hTime, hStrict, hVelocity⟩
    refine ⟨hEvent, t + shift, ⟨add_lt_add_of_lt_of_le ht.1 le_rfl, add_lt_add_of_lt_of_le ht.2 le_rfl⟩,
      second, ?_⟩
    simpa only [add_sub_cancel_right] using And.intro hEq (And.intro hTime (And.intro hStrict hVelocity))

end AffineSampledCollarChart
end NavierStokes
