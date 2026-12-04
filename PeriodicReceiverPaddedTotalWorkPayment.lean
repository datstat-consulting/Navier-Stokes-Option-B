import PeriodicReceiverPaddedTotalWorkCrossing
import PeriodicHighInputRegistry

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes.RecurrentBlockBandExit.RegeneratedRetest

local notation "Register" => Finset FloorTaylorEvent
local notation "CellLabel" => Bool × (WaveVector × WaveVector × WaveVector)
local notation "PacketTriple" => (PacketTorus × WaveVector) × (PacketTorus × WaveVector) × (PacketTorus × WaveVector)

set_option maxHeartbeats 4400000 in
/-- At the actual padded total crossing, the output-dependent high-input
    cutoff either pays a fixed amount on the physical prefix or leaves a
    charged low-input test with the same mask, output and endpoint. -/
theorem exists_widened_totalWork_payment_or_lowWork
    {T ν terminal : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hterminal : 0 < terminal) :
    ∃ physical > (0 : ℝ), ∀ {r s scale B floor charge detector testConstant aboveTestConstant b payment : ℝ}
      {seeds : Finset WaveVector}
      {e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
      {regs : e.RegeneratedInputRegistries b payment} {basePoint : Space}
      (ret : RegeneratedRetest regs basePoint) (N₀ N : ℕ),
      0 ≤ r → s < T →
      ∃ root cut : ℕ, root ≤ cut ∧ scale ≤ (2 : ℝ) ^ root ∧ (2 : ℝ) ^ root ≤ 2 * scale ∧
        scale * Real.sqrt scale ≤ (2 : ℝ) ^ cut ∧ (2 : ℝ) ^ cut ≤ 2 * (scale * Real.sqrt scale) ∧
        ∀ (extra active : Register) (A : ℝ) (hA : 0 ≤ A) (S : Finset ℕ) (hS : S ⊆ Finset.range N),
        ∀ q ∈ Ioo r s,
          let test := ret.receiverCellTestAt N extra active A hA S hS
          let st := ret.receiverSignedStage extra active A hA N S hS
          let run := st.run (ret.zero_notMem_receiverSignedSection N) u r ret.width
          scale * (∑ i ∈ periodicTransitionLabels ret.width N₀, |run i q|) = terminal / 64 →
          (∀ t ∈ Icc r q, ∀ j : CellLabel,
            (test j).maskEnergy u t + ν * (test j).maskDissipation u r t ≤ (3 * terminal / 16) / scale) →
          (∀ ledgerEnd ≤ r, RootReceiverPhysicalPayment T ν u ledgerEnd q physical) ∨
          ∃ G : PeriodicRetainedTransitionTest ret.shells N (ret.receiverSignedSection N) ret.width,
            G.shells = st.shells ∧ G.mask = st.mask ∧ G.core = st.core ∧ G.exterior = st.exterior ∧
            (∀ j k l z, G.selector j k l z ≠ 0 → max j k ≤ periodicInputCutoffAtOutput root cut l + 2) ∧
            terminal / 256 ≤ scale * G.runningWork u r q := by
  obtain ⟨C, hC, hchoose⟩ := hu.exists_transitionRegistry_outputDependent_payment_or_lowWork hν
  let cap := Real.sqrt (3 * terminal / 16)
  have hcap₀ : 0 < cap := Real.sqrt_pos.mpr (by positivity)
  let physical := ν * (terminal / 64 / 4) / (C * cap)
  refine ⟨physical, by dsimp only [physical]; positivity, ?_⟩
  intro r s scale B floor charge detector testConstant aboveTestConstant b payment seeds e regs basePoint
    ret N₀ N hr hs
  have hscale := zero_lt_one.trans_le e.scale_ge_one
  obtain ⟨root, cut, hroot, hrootLower, hrootUpper, hcutLower, hcutUpper, hsplit⟩ :=
    hchoose e.scale_ge_one
  refine ⟨root, cut, hroot, hrootLower, hrootUpper, hcutLower, hcutUpper, ?_⟩
  intro extra active A hA S hS q hq test st run htotal hprefix
  let modulations := waveBox ⌈ret.width * periodicDyadicScale (N₀ : ℤ)⌉₊
  let J := modulations.product (modulations.product modulations)
  let i₀ : CellLabel := (false, 0, 0, 0)
  have hmask₀ (z : PeriodicFramePhase) : 0 ≤ st.mask z := (test i₀).maskNonneg z
  have henergy (t : ℝ) (ht : t ∈ Icc r q) : scale * (test i₀).maskEnergy u t ≤ cap ^ 2 := by
    have hdiss := mul_nonneg hν.le ((test i₀).maskDissipation_nonneg u ht.1)
    have hbound := (le_add_of_nonneg_right hdiss).trans (hprefix t ht i₀)
    rw [show cap ^ 2 = 3 * terminal / 16 from Real.sq_sqrt (by positivity)]
    rw [mul_comm]
    exact (le_div_iff₀ hscale).mp hbound
  have htotal' : terminal / 64 ≤ scale * ∑ second : Bool, ∑ i ∈ J, |run (second, i) q| := by
    apply le_of_eq
    calc
      terminal / 64 = scale * ∑ i ∈ (Finset.univ : Finset Bool).product J, |run i q| := htotal.symm
      _ = _ := congrArg (scale * ·) (Finset.sum_product (Finset.univ : Finset Bool) J
        (fun i : CellLabel => |run i q|))
  rcases hsplit hr hq.1.le (hq.2.trans hs) hcap₀ ret.shells st.shells (ret.receiverSignedSection N)
      (ret.zero_notMem_receiverSignedSection N) st.mask st.maskMeasurable st.maskBound hmask₀ st.maskSupported
      ret.width st.core st.exterior st.coreMeasurable st.exteriorMeasurable J 0 (fun t ht => by
        have hreg : t ∈ Ico 0 T := ⟨hr.trans ht.1, ht.2.trans_lt (hq.2.trans hs)⟩
        have hsol (n : WaveVector) := lerayMode_of_solenoidal (velocityFourierCoeff_solenoidal
          (hu.smoothPeriodicSolenoidal_slice hreg) n)
        simpa only [PeriodicRetainedTransitionTest.maskEnergy, receiverCellTestAt,
          periodicSolenoidalSectionSignal, hsol, test, st] using henergy t ht) htotal' with hpay | hlow
  · exact Or.inl fun ledgerEnd hledger => ⟨r, q, hledger, hq.1, le_rfl, hpay⟩
  obtain ⟨second, w, hw, hw₁, hsupp, hwork⟩ := hlow
  let selector (j k l : ℕ) (z : PacketTriple) :=
    if max j k ≤ periodicInputCutoffAtOutput root cut l + 2 then w j k l z else 0
  let G : PeriodicRetainedTransitionTest ret.shells N (ret.receiverSignedSection N) ret.width :=
    { test (second, 0, 0, 0) with
      selector := selector
      selectorMeasurable := fun j k l => by dsimp only [selector]; split_ifs; exacts [hw j k l, measurable_const]
      selectorBound := fun j k l z => by dsimp only [selector]; split_ifs; exacts [hw₁ j k l z, by simp]
      selectorSupported := fun j k l z hz => by
        apply hsupp j k l z
        by_contra hzero
        exact hz (by simp [selector, hzero]) }
  refine Or.inr ⟨G, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro j k l z hz
    by_contra! he
    change (if max j k ≤ periodicInputCutoffAtOutput root cut l + 2 then w j k l z else 0) ≠ 0 at hz
    exact hz (if_neg (not_le_of_gt he))
  · exact (show terminal / 256 = terminal / 64 / 4 by ring).le.trans hwork

#print axioms exists_widened_totalWork_payment_or_lowWork

end NavierStokes.RecurrentBlockBandExit.RegeneratedRetest
