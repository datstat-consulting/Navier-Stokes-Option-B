import PeriodicDynamicAffineTerminalUnitHistory
import PeriodicDynamicAffineChargedCoverage

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes
namespace RecurrentBlockBandExit
namespace RegeneratedRetest

local notation "Register" => Finset FloorTaylorEvent
local notation "CellLabel" => Bool × (WaveVector × WaveVector × WaveVector)

variable {T ν r : ℝ}
variable {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}

set_option maxHeartbeats 10000000 in
/-- After the finite prefix is fixed, enlarge the root threshold so every
    covered moving-affine crossing has a charged active above-floor parent. -/
theorem exists_recurrent_dynamicAffine_terminal_chargedHistory
    {duration θ testRadius frameBound testNorm d terminal sobolevOrder : ℝ}
    (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀) (hmean : spatialMean u₀ = 0)
    (hrreg : r ∈ Ico 0 T) (hduration : 0 ≤ duration)
    (hθ₁ : (1 / 2 : ℝ) < θ) (hθ₂ : θ < 4 / 5)
    (hE : 1 ≤ frameBound) (hR : 0 ≤ testRadius) (hL : 0 ≤ testNorm) (hd : 0 < d)
    (hterminal : 0 < terminal) (hSobolev : 1 ≤ sobolevOrder)
    (m : ℕ) (hm : 0 < m) :
    ∃ budget ≥ (0 : ℝ), ∃ Λ ≥ (1 : ℝ), ∀ s < T, ∃ modes : Finset WaveVector, (0 : WaveVector) ∉ modes ∧
      ∃ Λprefix ≥ Λ, ∀ (scaleUnit : ℝˣ), Λprefix ≤ (scaleUnit : ℝ) →
      let a : ℝ := scaleUnit
      let M := a ^ θ
      let bound := 1 + Real.sqrt budget
      a * highVelocityEnergy (fun x => u (x, r)) M ≤ d ∧
      ∀ (B floor charge detector testConstant aboveTestConstant b payment : ℝ)
        (seeds : Finset WaveVector)
        (exit : RecurrentBlockBandExit hu r s a B floor charge detector testConstant aboveTestConstant seeds)
        (regs : exit.RegeneratedInputRegistries b payment) (basePoint : Space),
      terminal ≤ a * ∑ n ∈ seeds, velocityModeEnergy (fun x => u (x, s)) n →
      heatInputFloor a / 4 ≤ floor →
      ∀ origin : ℝ, r ≤ origin →
      ∃ J : Finset OwnershipSpatialSourceIndex, ∃ events highEvents : Register,
      (∀ x ∈ highEvents, ∀ n ∈ ownershipInputClusterModes x.1, heatInputFloor a ≤ frequencyMagnitude n) ∧
      ∀ (ret : RegeneratedRetest regs basePoint) (allowance : ℝ), 0 < allowance →
      ∀ (chart : FloorTaylorChart r s a⁻¹),
      ∃ L : ℝ, ∃ hL : (ret.addSourceEvents highEvents).width ≤ L, ∃ N₀ : ℕ, ∃ σ > (0 : ℝ), ∃ N : ℕ,
      N₀ ≤ N ∧ (ret.addSourceEvents highEvents).taylorCutoff ≤ N ∧
      ∃ τ > (0 : ℝ),
      ∃ queue : FlexibleFloorWorkRegistries hu r s M a⁻¹ τ N,
      ∃ split : FlexibleFloorWorkSplitRegistry queue,
      let wide := ((ret.addSourceEvents highEvents).addSourceEvents split.expandedEvents).widenReceiverTraces L hL
      ∃ A : ℝ, ∃ hA : 0 ≤ A, ∃ S : Register → Finset ℕ, ∃ hS : ∀ active, S active ⊆ Finset.range N,
      let cells := periodicTransitionLabels L N₀
      let hit (active : Register) (i : CellLabel) (q : ℝ) :=
        let run := (wide.receiverSignedStage split.expandedEvents active A hA N (S active) (hS active)).run
          (wide.zero_notMem_receiverSignedSection N) u r L
        |run i q| = σ ∧ (∀ j ∈ cells, ∀ t ∈ Ico r q, |run j t| < σ) ∧
        (∀ t ∈ Icc r q, ∀ j : CellLabel,
          (wide.receiverCellTestAt N split.expandedEvents active A hA (S active) (hS active) j).maskEnergy u t +
            ν * (wide.receiverCellTestAt N split.expandedEvents active A hA (S active) (hS active) j).maskDissipation u r t ≤
            (3 * terminal / 16) / a)
      ∀ (center : ℝ → Space) (frame : ℝ → Space ≃L[ℝ] Space),
        MapsTo (physicalTime scaleUnit origin) (Icc 0 duration) (Icc 0 s) →
        SolvesAffineChartOn (fun t => periodicLowFrequencyVelocity M
          (fun x => u (x, physicalTime scaleUnit origin t))) (a⁻¹ ^ 2) center frame (Icc 0 duration) →
        (∀ t ∈ Icc 0 duration, ‖(frame t).toContinuousLinearMap‖ ≤ frameBound ∧
          ‖(frame t).symm.toContinuousLinearMap‖ ≤ frameBound) →
        (∀ t ∈ Icc 0 duration, LinearMap.det (frame t).toLinearEquiv.toLinearMap = 1) →
      ∀ (ι : Type*) (labels : Finset ι) (Ψ : Register → ι → ℝ → Space → Space)
        (Z : Register → ι → ℝ → AffinePacketVectorL2),
        (∀ active i, i ∈ labels → MovingAffineTestGeometry duration testRadius testNorm frame (Ψ active i)) →
        (∀ active i, i ∈ labels → ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioc 0 duration)),
          ∃ v : AffinePacketVectorL2,
            (∀ᵐ x ∂volume, v x = complexAffineVelocity (Ψ active i t ((EuclideanSpace.equiv (Fin 3) ℝ) x))) ∧
              RepresentsFourierSobolev sobolevOrder v (Z active i t)) →
        (∀ active i, i ∈ labels → MemLp (Z active i) 4 ((volume : Measure ℝ).restrict (Ioc 0 duration))) →
        (∀ active i, i ∈ labels → eLpNorm (Z active i) 4 ((volume : Measure ℝ).restrict (Ioc 0 duration)) ≤ 1) →
      ∀ initial ⊆ wide.events ∪ split.expandedEvents,
      ∃ final : Register, initial ⊆ final ∧ final ⊆ wide.events ∪ split.expandedEvents ∧
        split.DynamicSignedHistory wide chart A hA S hS cells hit (heatInputFloor a) initial final ∧
        (∀ i : CellLabel, terminal / 4 ≤ a *
          (wide.receiverCellTestAt N split.expandedEvents final A hA (S final) (hS final) i).maskEnergy u s) ∧
        ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit final i q ∧
          (∀ j : CellLabel,
            a * (sSup ((fun t =>
                (wide.receiverCellTestAt N split.expandedEvents final A hA (S final) (hS final) j).maskEnergy u t)
                  '' Icc r q) +
              ν * (wide.receiverCellTestAt N split.expandedEvents final A hA (S final) (hS final) j).maskDissipation u r q)
                ≤ 3 * terminal / 8) ∧
          (∀ j ∈ periodicTransitionLabels L N, ∀ part : Option FloorChartContribution, ∀ t ∈ Icc r q,
            |queue.work chart (wide.receiverCellTestAt N split.expandedEvents final A hA (S final) (hS final) j)
              final part t| ≤ τ) ∧
          (∀ t ∈ Icc r q,
            ∑ j ∈ periodicTransitionLabels L N,
              (|queue.work chart (wide.receiverCellTestAt N split.expandedEvents final A hA (S final) (hS final) j)
                  final none t| +
               |queue.work chart (wide.receiverCellTestAt N split.expandedEvents final A hA (S final) (hS final) j)
                  final (some FloorChartContribution.affine) t| +
               |queue.work chart (wide.receiverCellTestAt N split.expandedEvents final A hA (S final) (hS final) j)
                  final (some FloorChartContribution.exterior) t|) ≤ allowance) ∧
          (∑ j ∈ periodicTransitionLabels L N,
            (sSup ((fun t => |queue.work chart
                (wide.receiverCellTestAt N split.expandedEvents final A hA (S final) (hS final) j)
                final none t|) '' Icc r q) +
             sSup ((fun t => |queue.work chart
                (wide.receiverCellTestAt N split.expandedEvents final A hA (S final) (hS final) j)
                final (some FloorChartContribution.affine) t|) '' Icc r q) +
             sSup ((fun t => |queue.work chart
                (wide.receiverCellTestAt N split.expandedEvents final A hA (S final) (hS final) j)
                final (some FloorChartContribution.exterior) t|) '' Icc r q)) ≤ allowance) ∧
          (∀ x ∈ final, x ∈ queue.contactEvents → x.2 ∈ Ico r q →
            split.SideResolved (heatInputFloor a) final x q) ∧
          DynamicAffineHighLowCoverage (origin := origin) (M := M) (duration := duration)
            (floor := heatInputFloor a) (q := q) (d := d) (bound := bound)
            hu scaleUnit center frame modes J labels Ψ events highEvents final ∧
          (∀ i ∈ labels, ∀ t ∈ Icc 0 duration, physicalTime scaleUnit origin t ≤ q →
            2 * d < |∫ z in (0 : ℝ)..t,
              parabolicAffineMovingLowSourceTrace scaleUnit origin M u center frame (Ψ final i) z| →
            AffineChargedActiveHighParent (origin := origin) (hit := physicalTime scaleUnit origin t)
              (M := M) (d := d) (bound := bound) hu modes J events highEvents final) := by
  obtain ⟨budget, hbudget, Λ, hΛ, hstage⟩ := exists_recurrent_dynamicAffine_terminal_unitSobolev_history
    (hu := hu) hν hu₀ hmean hrreg hduration hθ₁ hθ₂ hE hR hL hd hterminal hSobolev m hm
  refine ⟨budget, hbudget, Λ, hΛ, ?_⟩
  intro s hs
  obtain ⟨modes, hmodes, hstage⟩ := hstage s hs
  have hbound : 0 < 1 + Real.sqrt budget := by positivity
  obtain ⟨Λlow, hΛlow, hparents⟩ := hu.exists_dynamicAffineCoverage_chargedParents
    (duration := duration) (d := d) (bound := 1 + Real.sqrt budget) hν.le hduration hd hbound modes hmodes
  let Λprefix := max Λ Λlow
  refine ⟨modes, hmodes, Λprefix, le_max_left _ _, ?_⟩
  intro scaleUnit hscale a M bound
  have hscale₀ : Λ ≤ (scaleUnit : ℝ) := (le_max_left Λ Λlow).trans hscale
  have hscaleLow : Λlow ≤ (scaleUnit : ℝ) := (le_max_right Λ Λlow).trans hscale
  obtain ⟨henergy, hstage⟩ := hstage scaleUnit hscale₀
  refine ⟨henergy, ?_⟩
  intro B floor charge detector testConstant aboveTestConstant b payment seeds exit regs basePoint hseed hfloor origin horigin
  obtain ⟨J, events, highEvents, hhigh, hstage⟩ :=
    hstage B floor charge detector testConstant aboveTestConstant b payment seeds exit regs basePoint hseed hfloor origin horigin
  refine ⟨J, events, highEvents, hhigh, ?_⟩
  intro ret allowance hallowance chart
  obtain ⟨L, hL, N₀, σ, hσ, N, hN₀, hNold, τ, hτ, queue, split, A, hA, S, hS, hstage⟩ :=
    hstage ret allowance hallowance chart
  refine ⟨L, hL, N₀, σ, hσ, N, hN₀, hNold, τ, hτ, queue, split, A, hA, S, hS, ?_⟩
  intro cells hit center frame hclock hflow hframe hdet ι labels Ψ Z hgeometry hrep hLp hnorm initial hinit
  obtain ⟨final, hinitial, hfinal, hhistory, hterminalEnergy, i, hi, q, hq, hhit, hblock, hwork, hsum, hsup, hside, hcoverage⟩ :=
    hstage center frame hclock hflow hframe hdet ι labels Ψ Z hgeometry hrep hLp hnorm initial hinit
  refine ⟨final, hinitial, hfinal, hhistory, hterminalEnergy, i, hi, q, hq, hhit, hblock, hwork, hsum, hsup, hside, hcoverage, ?_⟩
  have horigin0 : 0 ≤ origin := hrreg.1.trans horigin
  exact hparents scaleUnit hscaleLow origin horigin0 M q J events highEvents final center frame ι labels Ψ
    (hq.2.trans hs) hcoverage

end RegeneratedRetest
end RecurrentBlockBandExit
end NavierStokes
