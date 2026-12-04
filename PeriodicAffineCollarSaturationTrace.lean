import PeriodicDiscreteCollarLocalRegistry
import PeriodicReceiverSourceExpansion

open scoped Classical

namespace NavierStokes

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize

/-- Every mode in the selected input collar belongs to the original
    gated input or an adjacent part of the same analysis band. -/
theorem periodicSampledInputCollarParent_modes {M R L : ℝ}
    (hM : 0 ≤ M) (p : WaveVector → ℂ)
    (hp : ∀ n, p n ≠ 0 → M < frequencyMagnitude n ∧ frequencyMagnitude n ≤ 4 * R)
    (S Z : Finset GridPhase) :
    let H := Z.biUnion (fun z => periodicDiscreteConvectionInputCollar L z
      (periodicConvectionActiveGridLabels p S))
    ∀ n ∈ ownershipInputClusterModes (periodicConvectionGridOwnershipInputs H),
      M / 16 < frequencyMagnitude n ∧ frequencyMagnitude n < 16 * R := by
  intro H n hn
  obtain ⟨x, hx, hnBand⟩ := periodicConvectionGridOwnershipInputs_modes hn
  obtain ⟨z, _, hxc⟩ := Finset.mem_biUnion.mp hx
  have hxActive : x ∈ periodicConvectionActiveGridLabels p S := (Finset.mem_filter.mp hxc).1
  obtain ⟨hxLo, hxHi⟩ := periodicConvectionActiveGridLabels_scale hp hxActive
  obtain ⟨hnLo, hnHi⟩ := mem_periodicDyadicBandModes.mp hnBand
  exact ⟨by linarith only [hM, hxLo, hnLo], by linarith only [hxHi, hnHi]⟩

namespace RecurrentBlockBandExit.RegeneratedRetest

variable {T ν r s scale B floor charge detector testConstant aboveTestConstant b payment : ℝ}
variable {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
variable {seeds : Finset WaveVector}
variable {e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
variable {regs : e.RegeneratedInputRegistries b payment} {basePoint : Space}

/-- A selected collar record is admitted into the finite recurrent
    universe with each of its incident analysis-band traces. Filtering the
    candidates preserves the original mode ceiling for the expansion. -/
theorem admit_sampledInputCollarParent (ret : RegeneratedRetest regs basePoint)
    {M R L q : ℝ} (hM : 0 ≤ M) (hFloor : heatInputFloor scale ≤ M / 16)
    (w : WaveVector → ℂ) (hw : ∀ n, w n ≠ 0 → M < frequencyMagnitude n ∧ frequencyMagnitude n ≤ 4 * R)
    (S Z : Finset GridPhase) (events : Finset FloorTaylorEvent) :
    let H := Z.biUnion (fun z => periodicDiscreteConvectionInputCollar L z
      (periodicConvectionActiveGridLabels w S))
    let x : FloorTaylorEvent := (periodicConvectionGridOwnershipInputs H, q)
    x ∈ events →
    let extra := events.filter (fun y => ∀ n ∈ ownershipInputClusterModes y.1,
      heatInputFloor scale ≤ frequencyMagnitude n ∧ frequencyMagnitude n ≤ 16 * R)
    let wide := ret.addSourceEvents extra
    x ∈ extra ∧ x ∈ wide.events ∧ ret.events ⊆ wide.events ∧
      (∀ y ∈ extra, ∀ n ∈ ownershipInputClusterModes y.1, frequencyMagnitude n ≤ 16 * R) ∧
      ∀ (active : Finset FloorTaylorEvent), x ∈ active →
        ∀ (j : OwnershipInputPacketIndex), j ∈ x.1 →
        ∀ (n : WaveVector), n ∈ ownershipInputPacketModes j → n ≠ 0 →
        ∀ k : ℤ, n ∈ periodicDyadicBandModes k → k ∈ wide.shells ∧ Sum.inr x ∈ wide.hull active k := by
  intro H x hx extra wide
  have hMode (n : WaveVector) (hn : n ∈ ownershipInputClusterModes x.1) :
      heatInputFloor scale ≤ frequencyMagnitude n ∧ frequencyMagnitude n ≤ 16 * R := by
    obtain ⟨hLo, hHi⟩ := periodicSampledInputCollarParent_modes (L := L) hM w hw S Z n hn
    exact ⟨hFloor.trans hLo.le, hHi.le⟩
  have hxExtra : x ∈ extra := Finset.mem_filter.mpr ⟨hx, hMode⟩
  have hxAdmit : x ∈ wide.admittedHeatEvents := by
    rcases ret.addSourceEvents_admitted_or_below extra hxExtra with h | ⟨n, hn, hlt⟩
    · exact h
    · exact (hlt.not_ge (hMode n hn).1).elim
  refine ⟨hxExtra, Finset.mem_union_right _ hxAdmit, ret.events_subset_addSourceEvents extra, ?_, ?_⟩
  · exact fun y hy n hn => ((Finset.mem_filter.mp hy).2 n hn).2
  · intro active hActive j hj n hn hn₀ k hk
    exact ret.addSourceEvents_band_has_trace extra hxExtra (fun n hn => (hMode n hn).1) hActive hj hn hn₀ hk

/-- A strict parent supplied by the charged collar is already active or
    gives a legal insertion before the dynamic receiver hit. -/
theorem sampledInputCollarParent_active_or_insertable (ret : RegeneratedRetest regs basePoint)
    {M R L q finish hit level : ℝ} (hM : 0 ≤ M) (hFloor : heatInputFloor scale ≤ M / 16)
    (w : WaveVector → ℂ) (hw : ∀ n, w n ≠ 0 → M < frequencyMagnitude n ∧ frequencyMagnitude n ≤ 4 * R)
    (S Z : Finset GridPhase) (events active : Finset FloorTaylorEvent) (hfinish : finish ≤ hit) :
    let H := Z.biUnion (fun z => periodicDiscreteConvectionInputCollar L z
      (periodicConvectionActiveGridLabels w S))
    let x : FloorTaylorEvent := (periodicConvectionGridOwnershipInputs H, q)
    let extra := events.filter (fun y => ∀ n ∈ ownershipInputClusterModes y.1,
      heatInputFloor scale ≤ frequencyMagnitude n ∧ frequencyMagnitude n ≤ 16 * R)
    x ∈ events → AffineStrictParentAtLevel hu r finish level x →
    x ∈ active ∨
      (x ∈ (ret.addSourceEvents extra).events ∧ x ∉ active ∧ x.2 ∈ Set.Ico r hit) := by
  intro H x extra hx hParent
  obtain ⟨_, hWide, _, _, _⟩ := ret.admit_sampledInputCollarParent (L := L) (q := q) hM hFloor w hw S Z events hx
  by_cases hActive : x ∈ active
  · exact Or.inl hActive
  · have hTime := hParent.2.1
    exact Or.inr ⟨hWide, hActive, hTime.1.le, hTime.2.trans_le hfinish⟩

end RecurrentBlockBandExit.RegeneratedRetest
end NavierStokes
