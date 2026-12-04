import PeriodicRecurrentSmoothAffineReceiverCap
import PeriodicAffineMovingCrossingHull

open MeasureTheory Set

namespace NavierStokes

private theorem AffineRecordedParent.of_mul_level
    {T ν r origin hit M level k : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} {modes : Finset WaveVector} {x : FloorTaylorEvent}
    (h : AffineRecordedParent hu r origin hit M (k * level) modes x) (hk : 0 < k) :
    AffineRecordedParent hu r origin hit M level modes x := by
  obtain ⟨hparent, B, hB, K, hK, hsupport, hcharge, hcluster⟩ := h
  refine ⟨hparent, B / k, div_pos hB hk, K, hK, hsupport, ?_, hcluster⟩
  have hlev : k⁻¹ ^ 2 * ((k * level) ^ 2 / 2) = level ^ 2 / 2 := by
    field_simp [hk.ne']
  have hbound : k⁻¹ ^ 2 * B ^ 2 = (B / k) ^ 2 := by
    rw [div_eq_mul_inv, mul_pow, mul_comm]
  rw [← hlev, ← hbound, mul_assoc]
  exact mul_le_mul_of_nonneg_left hcharge (sq_nonneg _)

namespace RecurrentBlockBandExit.RegeneratedRetest

local notation "Register" => Finset FloorTaylorEvent
local notation "CellLabel" => Bool × (WaveVector × WaveVector × WaveVector)

set_option maxHeartbeats 3700000 in
/-- On the current short restart, an excess in the original signed work
    yields an earlier physical parent in a finite registry chosen at that
    work tolerance. The scaling of the test also scales both crossing levels. -/
theorem exists_primary_affineRawWork_parentRegistry
    {T ν r s scale B floor charge detector testConstant aboveTestConstant b payment q a d terminal E₀ window τ : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {seeds : Finset WaveVector}
    {e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
    {regs : e.RegeneratedInputRegistries b payment} {basePoint : Space}
    {ret : RegeneratedRetest regs basePoint} {S : Register → Finset ℕ}
    {hS : ∀ active, S active ⊆ Finset.range ret.cutoff} {active : Register} {i : CellLabel}
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hr : 0 ≤ r) (hs : s < T)
    (hterminal : 0 ≤ terminal) (hE₀ : 1 < E₀) (hwindow : 0 < window) (hτ : 0 < τ)
    (hM : 1 ≤ max 0 floor) (hMscale : max 0 floor ≤ scale ^ (5 / 9 : ℝ))
    (hprefix : ret.PrefixReceiverBound S hS terminal) (hcross : ret.FirstCrossing S hS active i q)
    (htail : (dissipationMeasure T ν 0 u (Ioo r T)).toReal < affineFramePayment ν E₀ window)
    (ha : r ≤ a) (had : a ≤ d) (hdq : d ≤ q) (hshort : scale ^ 2 * (d - a) ≤ window)
    (scaleUnit : ℝˣ) (hunit : (scaleUnit : ℝ) = scale)
    (hchart : e.taylorChart = FloorTaylorChart.of_smooth_center
      (inv_pos.mpr (zero_lt_one.trans_le e.scale_ge_one)) e.taylorChart.center e.taylorChart.centerContinuous) :
    let clock := physicalTime scaleUnit a
    let duration := (scaleUnit : ℝ) ^ 2 * (d - a)
    let frame (t : ℝ) := (e.taylorFrame a).symm.trans (e.taylorFrame (clock t))
    let M := max 0 floor
    let center := e.taylorChart.center ∘ clock
    let test := ret.cellTest active (S active) (hS active) i
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    let Ψ := affinePullbackMovingTest scaleUnit a center frame (test.movingTaylorReceiverAt e.taylorChart M c)
    let raw (z : ℝ) := ∫ t in (0 : ℝ)..z, parabolicAffineMovingLowSourceTrace scaleUnit a M u center frame Ψ t
    ∃ modes : Finset WaveVector, (0 : WaveVector) ∉ modes ∧ ∃ records : Finset (Unit × ℝ),
      ∃ events : Register, events.card ≤ records.card ∧
      (∀ record ∈ records, ∃ x ∈ events,
        AffineRecordedParent hu r a (clock record.2) M (3 * τ / 4) modes x) ∧
      (∀ x ∈ events, ∃ record ∈ records,
        AffineRecordedParent hu r a (clock record.2) M (3 * τ / 4) modes x) ∧
      ∃ N : ℕ, ret.taylorCutoff ≤ N ∧
      let wide := ret.addSourceEvents events
      ret.events ⊆ wide.events ∧
      (∀ k ∈ wide.shells, periodicDyadicBandModes k ⊆ retainedRegistryInputModes N (wide.receiverSignedSection N)) ∧
      ∀ z ∈ Icc 0 duration, τ < |raw z| →
        ∃ v ∈ Ioo 0 z, ∃ x ∈ events,
          ((), v) ∈ records ∧ τ / 2 ≤ |raw v| ∧ x.2 ∈ Ico r q ∧
          AffineRecordedParent hu r a (clock v) M (3 * τ / 4) modes x ∧
          (x ∈ active ∨ (∃ n ∈ ownershipInputClusterModes x.1, frequencyMagnitude n < heatInputFloor scale) ∨
            (x ∉ active ∧ x ∈ wide.admittedHeatEvents)) := by
  classical
  intro clock duration frame M center test c Ψ raw
  obtain ⟨_, _, hcap⟩ := exists_smooth_primary_affineTaylorReceiver_prefix_bounds hu hν hterminal hE₀ hwindow
  obtain ⟨hclock, hflow, _, hΨsmooth, hΨsupport, hΨ, hDΨ, _, _⟩ :=
    hcap hr hs hM hMscale hprefix hcross htail ha had hdq hshort scaleUnit hunit hchart
  have hqs : q ≤ s := by
    obtain ⟨stop, hstop, hq, _⟩ := hcross
    exact hq.2.le.trans hstop.2
  have hclock' : MapsTo clock (Icc 0 duration) (Icc 0 s) := fun _ ht =>
    ⟨hr.trans (ha.trans (hclock ht).1), (hclock ht).2.trans (hdq.trans hqs)⟩
  have hscale : 0 < (scaleUnit : ℝ) := by
    rw [hunit]
    exact zero_lt_one.trans_le e.scale_ge_one
  let k := scale⁻¹ ^ (3 : ℕ)
  have hk : 0 < k := pow_pos (inv_pos.mpr (zero_lt_one.trans_le e.scale_ge_one)) _
  let δ := k * (τ / 4)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  let scaled (_ : Unit) (t : ℝ) (y : Space) := k • Ψ t y
  let box : Set Space := Icc (fun _ => -E₀) (fun _ => E₀)
  let upper := fun _ : Unit => k * τ
  let lower := fun _ : Unit => (0 : ℝ)
  have hgap (j : Unit) (_ : j ∈ Finset.univ) : lower j + δ < upper j - δ := by
    have hpos := mul_pos hk hτ
    dsimp only [lower, δ, upper]
    linarith only [hpos]
  obtain ⟨modes, hmodes, records, events, hcard, hparent, hsource, hfind, _, _, N, _, hN, hhull⟩ :=
    ret.exists_affineMovingCrossingHull hν hmean hM hr ha hs (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr had))
      hδ scaleUnit hscale center frame hclock' hflow Finset.univ scaled box isCompact_Icc
      (fun _ _ => hΨsmooth) (fun _ _ => hΨsupport) (fun _ _ => hΨ) (fun _ _ => hDΨ)
      lower upper (fun _ _ => le_rfl) hgap 0
  obtain ⟨hretained, hclass, hbands, _⟩ := hhull
  have hwork (j : Unit) (z : ℝ) :
      |∫ t in (0 : ℝ)..z, parabolicAffineMovingLowSourceTrace scaleUnit a M u center frame (scaled j) t| =
        k * |raw z| := by
    dsimp only [scaled, raw]
    rw [parabolicAffineMovingLowSourceWork_smul, abs_mul, abs_of_pos hk]
  have htoRaw {hit : ℝ} {x : FloorTaylorEvent} (j : Unit)
      (hp : AffineRecordedParent hu r a hit M (upper j - δ) modes x) :
      AffineRecordedParent hu r a hit M (3 * τ / 4) modes x := by
    have he : upper j - δ = k * (3 * τ / 4) := by dsimp only [upper, δ]; ring
    rw [he] at hp
    exact hp.of_mul_level hk
  refine ⟨modes, hmodes, records, events, hcard, ?_, ?_, N, hN, hretained, hbands, ?_⟩
  · intro z hz
    obtain ⟨x, hx, h⟩ := hparent z hz
    exact ⟨x, hx, htoRaw z.1 h⟩
  · intro x hx
    obtain ⟨z, hz, h⟩ := hsource x hx
    exact ⟨z, hz, htoRaw z.1 h⟩
  · intro z hz hbad
    have hreset : |∫ t in (0 : ℝ)..(0 : ℝ),
        parabolicAffineMovingLowSourceTrace scaleUnit a M u center frame (scaled ()) t| ≤ lower () := by
      simp [lower]
    have hexcess : upper () <
        |∫ t in (0 : ℝ)..z, parabolicAffineMovingLowSourceTrace scaleUnit a M u center frame (scaled ()) t| := by
      rw [hwork () z]
      exact mul_lt_mul_of_pos_left hbad hk
    obtain ⟨v, hv, x, hx, hrecord, hcharge, htime, hp⟩ :=
      hfind () (Finset.mem_univ ()) 0 z ⟨le_rfl, hz.1⟩ hz.2 hreset hexcess
    have hworkRaw : τ / 2 ≤ |raw v| := by
      rw [hwork () v] at hcharge
      apply le_of_mul_le_mul_left ?_ hk
      exact (show k * (τ / 2) = upper () - 2 * δ by dsimp only [upper, δ]; ring).trans_le hcharge
    have hq : x.2 ∈ Ico r q := ⟨hp.1.2.1.1, (hp.1.2.1.2.trans htime).trans_le ((hclock hz).2.trans hdq)⟩
    refine ⟨v, hv, x, hx, hrecord, hworkRaw, hq, htoRaw () hp, ?_⟩
    by_cases hactive : x ∈ active
    · exact Or.inl hactive
    rcases hclass x hx with hadmit | hbelow
    · exact Or.inr (Or.inr ⟨hactive, hadmit⟩)
    · exact Or.inr (Or.inl hbelow)

end RecurrentBlockBandExit.RegeneratedRetest
end NavierStokes
