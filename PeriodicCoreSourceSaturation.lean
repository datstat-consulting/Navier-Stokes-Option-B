import PeriodicCoreDynamicSaturation

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes
namespace RecurrentBlockBandExit
namespace RegeneratedRetest

local notation "Register" => Finset FloorTaylorEvent
local notation "CellLabel" => Bool × (WaveVector × WaveVector × WaveVector)

variable {T ν r : ℝ}
variable {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}

attribute [local instance] periodicSignalL2_isScalarTower

set_option maxHeartbeats 12000000 in
/-- A fixed physical-source registry and witnessed receiver saturation
    cover every charged backward core source ending before the receiver hit. -/
theorem exists_recurrent_core_source_stage_history
    {ρ charge K S : ℝ} (hν : 0 < ν) (hrreg : r ∈ Ico 0 T)
    (hρ : 0 < ρ) (hcharge : 0 < charge) (hK : 0 < K) (hS : 0 < S) :
    let d := charge / (2 * (K * Real.sqrt S))
    ∃ level > (0 : ℝ), ∃ Λ ≥ (1 : ℝ), ∀ scale ≥ Λ, ∀ s < T, ∀ O : Finset WaveVector,
    ∃ J : Finset OwnershipSpatialSourceIndex, ∃ events : Register,
      (∀ x ∈ events, r < x.2 ∧ ∀ n ∈ ownershipInputClusterModes x.1, heatInputFloor scale ≤ frequencyMagnitude n) ∧
    ∀ (B floor exitCharge detector testConstant aboveTestConstant b payment : ℝ)
      (seeds : Finset WaveVector)
      (exit : RecurrentBlockBandExit hu r s scale B floor exitCharge detector testConstant aboveTestConstant seeds)
      (regs : exit.RegeneratedInputRegistries b payment) (basePoint : Space),
    ∀ (ret : RegeneratedRetest regs basePoint) (N : ℕ) (M radius τ : ℝ), 0 < M →
      let wide := ret.addSourceEvents events
      ∀ (queue : FlexibleFloorWorkRegistries hu r s M radius τ N)
        (split : FlexibleFloorWorkSplitRegistry queue) (chart : FloorTaylorChart r s radius),
      ∀ (A : ℝ) (hA : 0 ≤ A) (shells : Register → Finset ℕ) (hshells : ∀ active, shells active ⊆ Finset.range N),
      ∀ (cells : Finset CellLabel) (hit : Register → CellLabel → ℝ → Prop) (H : ℝ),
        0 < H → 0 < τ →
        (∀ active ⊆ wide.events ∪ split.expandedEvents, ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit active i q) →
      ∀ initial ⊆ wide.events ∪ split.expandedEvents,
      ∃ final : Register, initial ⊆ final ∧ final ⊆ wide.events ∪ split.expandedEvents ∧
        split.DynamicWitnessedHistory wide chart A hA shells hshells cells hit H
          (fun _ q x => CoreChargedWindowParentWitness (reset := r) (scale := scale) (ρ := ρ)
            (d := d) (level := level) hu J events q x) initial final ∧
        ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit final i q ∧
        (∀ j ∈ periodicTransitionLabels wide.width N, ∀ part : Option FloorChartContribution, ∀ t ∈ Icc r q,
          |queue.work chart (wide.receiverCellTestAt N split.expandedEvents final A hA (shells final) (hshells final) j)
            final part t| ≤ τ) ∧
        (∀ x ∈ final, x ∈ queue.contactEvents → x.2 ∈ Ico r q → split.SideResolved H final x q) ∧
        CoreChargedWindowParentCoverage (reset := r) (scale := scale) (ρ := ρ) (d := d)
          (level := level) hu J events final q ∧
        ∀ (origin finish : ℝ), finish ≤ q → (∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k) →
        ∀ w ∈ Ioo (normalizedTime scale origin r) (normalizedTime scale origin finish),
          normalizedTime scale origin finish - w ≤ S →
        ∀ (p₀ p₂ p'₀ p'₂ : ℝ → WaveVector → ℝ)
          (Q C : ℝ → PeriodicSignalL2 →L[ℂ] PeriodicSignalL2)
          (Q' C' : ℝ → PeriodicSignalL2 →L[ℝ] PeriodicSignalL2) (z : ℝ → PeriodicCoreEnergySpace O),
          let I := Icc (normalizedTime scale origin r) (normalizedTime scale origin finish)
          let start := physicalTime scale origin w
          (∀ t ∈ I, ∀ k ∈ O, HasDerivWithinAt (fun v => p₀ v k) (p'₀ t k) I t ∧
            HasDerivWithinAt (fun v => p₂ v k) (p'₂ t k) I t) →
          (∀ t ∈ I, HasDerivWithinAt (fun v => (Q v).restrictScalars ℝ) (Q' t) I t ∧
            HasDerivWithinAt (fun v => (C v).restrictScalars ℝ) (C' t) I t) →
          (∀ t ∈ I, HasDerivWithinAt z ((periodicCoreEnergyViscosity O ν scale).adjoint (z t)) I t) →
          (∀ t ∈ Icc start finish, ‖periodicCorePhysicalSourceTest O scale origin p₀ p₂ Q C z t‖ ≤ scale * K) →
          charge ≤ |∫ t in Ioc start finish,
            (⟪periodicCorePhysicalSourceTest O scale origin p₀ p₂ Q C z t,
              normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re| →
          ∃ packets : Finset OwnershipInteractionPacketIndex,
            (∀ j ∈ packets, j.2 ∈ J ∧ (ownershipInputPacketModes j.2.1 ∩ O).Nonempty ∧
              (ownershipInputPacketModes j.2.2 ∩ O).Nonempty) ∧
            d ^ 2 ≤ affineBundleChargeSq hu start finish packets ∧
            ∃ second : Bool, ∃ P ⊆ packets,
              d ^ 2 / 2 ≤ affineBundleChargeSq hu start finish P ∧
              ∃ x ∈ events, x ∈ final ∧ x.1 = P.image (fun j => if second then j.2.2 else j.2.1) ∧
                AffineStrictParentAtLevel hu r finish level x := by
  intro d
  have hd : 0 < d := by dsimp only [d]; positivity
  obtain ⟨level, hlevel, Λ, hΛ, hstage⟩ :=
    exists_recurrent_core_chargedWindow_stage_history (hu := hu) hν hrreg hρ hd
  refine ⟨level, hlevel, Λ, hΛ, ?_⟩
  intro scale hscale s hs O
  have hscale₀ : 0 < scale := zero_lt_one.trans_le (hΛ.trans hscale)
  obtain ⟨J, hsource⟩ := hu.exists_periodicCore_backwardRegular_packet_registry_on_prefix
    hrreg.1 hs hcharge hK hS O
  obtain ⟨events, hevents, hsaturation⟩ := hstage scale hscale s hs J
  refine ⟨J, events, hevents, ?_⟩
  intro B floor exitCharge detector testConstant aboveTestConstant b payment seeds exit regs basePoint
    ret N M radius τ hM wide queue split chart A hA shells hshells cells hit H hH hτ hfind initial hinit
  obtain ⟨final, hinitFinal, hfinal, hhistory, i, hi, q, hq, hhit, hwork, hside, hgood, hparents⟩ :=
    hsaturation B floor exitCharge detector testConstant aboveTestConstant b payment seeds exit regs basePoint
      ret N M radius τ hM queue split chart A hA shells hshells cells hit H hH hτ hfind initial hinit
  refine ⟨final, hinitFinal, hfinal, hhistory, i, hi, q, hq, hhit, hwork, hside, hgood, ?_⟩
  intro origin finish hfinish hlo w hw hwidth p₀ p₂ p'₀ p'₂ Q C Q' C' z I start hp hQC hz hpoint hcharge'
  have hfinishS : finish ≤ s := hfinish.trans hq.2.le
  obtain ⟨packets, hlabels, hmass⟩ := hsource finish hfinishS scale origin hscale₀ w hw hwidth
    p₀ p₂ p'₀ p'₂ Q C Q' C' z hp hQC hz hpoint hcharge'
  obtain ⟨second, P, hsub, hmass', x, hx, hxactive, hxP, hparent⟩ :=
    hparents origin O finish hfinish hlo w hw packets hlabels hmass
  exact ⟨packets, hlabels, hmass, second, P, hsub, hmass', x, hx, hxactive, hxP, hparent⟩

end RegeneratedRetest
end RecurrentBlockBandExit
end NavierStokes
