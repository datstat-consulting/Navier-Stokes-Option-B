import PeriodicNormalizedLocalInputActivity
import PeriodicDiscreteConvectionRegistryPower
import PeriodicDiscreteWeightedConvectionSupport
import PeriodicDiscreteWeightedConvectionCollarPower

open Set MeasureTheory

namespace NavierStokes

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6400000 in
/-- A normalized signed charge controlled by the two sampled input
    collars yields an earlier registry crossing of the same polarized
    labels. The preassigned catalog only uses shells that meet an input
    multiplier, and their bands are padded for the exact gradient readout. -/
theorem SolvesOn.exists_registered_parent_of_sampled_collar_work
    {T ν reset horizon level floor M R : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hreset : reset ∈ Ico 0 T) (hhorizon : horizon < T)
    (hlevel : 0 < level) (hM : 0 < M) (hR : 1 ≤ R) (hfloor : floor ≤ M / 16)
    (hresetEnergy : cellIntegral 0 (gradientSquared (fun x => u (x, reset))) < level)
    (J₀ J₁ : Finset GridPhase) (p₀ p₁ : WaveVector → ℂ)
    (hp₀ : ∀ q, p₀ q ≠ 0 → M < frequencyMagnitude q ∧ frequencyMagnitude q ≤ 4 * R)
    (hp₁ : ∀ q, p₁ q ≠ 0 → M < frequencyMagnitude q ∧ frequencyMagnitude q ≤ 4 * R)
    (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) :
    let A₀ := periodicConvectionActiveGridLabels p₀ J₀
    let A₁ := periodicConvectionActiveGridLabels p₁ J₁
    (∀ z ∈ A₀ ∪ A₁, periodicDyadicBandModes z.1 ⊆ E) →
    let U := periodicConvectionGridOwnershipInputs (A₀ ∪ A₁)
    ∃ events : Finset FloorTaylorEvent, events.card ≤ 2 ^ U.card ∧
      ∀ {r s scale origin charge duration cap : ℝ}, reset ≤ r → r < s → s ≤ horizon →
      0 < scale → 0 < charge → 0 < duration → 0 < cap → scale ^ 2 * (s - r) ≤ duration →
      level ≤ scale * (charge / (2 * cap * duration)) →
      ∀ (work : ℝ → ℝ) (H : Bool → ℝ → Finset GridPhase),
      let l := normalizedTime scale origin r
      let b := normalizedTime scale origin s
      let clock := physicalTime scale origin
      let c (τ : ℝ) (n : WaveVector) := (frequencyMagnitude n : ℂ) •
        velocityFourierCoeff (fun x => u (x, clock τ)) n
      let power (j : Bool) (τ : ℝ) := ∑ i : Fin 3, ∑ z ∈ H j τ,
        ‖periodicDyadicDiscreteGaussianIsometry (periodicSolenoidalSectionSignal E hE₀ (c τ) i) z‖ ^ 2
      IntegrableOn work (Ioc l b) →
      (∀ τ ∈ Ioo l b, H false τ ⊆ A₀ ∧ H true τ ⊆ A₁) →
      (∀ τ ∈ Ioo l b, |work τ| ≤ (scale⁻¹ * cap) *
        (Real.sqrt (power false τ) * Real.sqrt (power true τ))) →
      charge ≤ |∫ τ in Ioc l b, work τ| →
      ∃ τ ∈ Ioo l b, ∃ j : Bool, ∃ v ∈ Ioc reset (clock τ),
        let P := periodicConvectionGridOwnershipInputs (H j τ)
        (P, v) ∈ events ∧ AffineStrictParentAtLevel hu reset s level (P, v) ∧
          HeatInputVelocityParent u reset v (4 * R) level P := by
  intro A₀ A₁ hPad U
  obtain ⟨events, hCard, hFind⟩ := hu.exists_registered_parent_of_normalized_localized_signed_work
    (floor := floor) hreset hhorizon hlevel U hresetEnergy
  refine ⟨events, hCard, ?_⟩
  intro r s scale origin charge duration cap hr hrs hs hscale hcharge hdur hcap hwidth hfront
    work H l b clock c power hInt hLabels hPoint hCharge
  let labels (j : Bool) (τ : ℝ) := periodicConvectionGridOwnershipInputs (H j τ)
  have hInside (τ : ℝ) (hτ : τ ∈ Ioo l b) (j : Bool) : H j τ ⊆ A₀ ∪ A₁ := by
    cases j
    · exact fun _ hz => Finset.mem_union_left _ ((hLabels τ hτ).1 hz)
    · exact fun _ hz => Finset.mem_union_right _ ((hLabels τ hτ).2 hz)
  have hScale (z : GridPhase) (hz : z ∈ A₀ ∪ A₁) :
      M / 4 < periodicDyadicScale z.1 ∧ periodicDyadicScale z.1 < 4 * R := by
    rcases Finset.mem_union.mp hz with hz | hz
    · exact periodicConvectionActiveGridLabels_scale hp₀ hz
    · exact periodicConvectionActiveGridLabels_scale hp₁ hz
  have hLabel (τ : ℝ) (hτ : τ ∈ Ioo l b) (j : Bool) :
      labels j τ ⊆ U ∧ ∀ n ∈ ownershipInputClusterModes (labels j τ),
        M / 16 ≤ frequencyMagnitude n ∧ frequencyMagnitude n ≤ 4 * (4 * R) := by
    refine ⟨periodicConvectionGridOwnershipInputs_mono (hInside τ hτ j), ?_⟩
    intro n hn
    obtain ⟨z, hz, hBand⟩ := periodicConvectionGridOwnershipInputs_modes hn
    obtain ⟨hLo, hHi⟩ := hScale z (hInside τ hτ j hz)
    obtain ⟨hnLo, hnHi⟩ := mem_periodicDyadicBandModes.mp hBand
    exact ⟨by linarith only [hM, hLo, hnLo], by linarith only [hHi, hnHi]⟩
  have hPower (τ : ℝ) (hτ : τ ∈ Ioo l b) (j : Bool) :
      power j τ = hu.ownershipInputClusterPower (labels j τ) (clock τ) := by
    have ht : clock τ ∈ Ico 0 T := physicalTime_mem_Ico hscale.ne'
      (hreset.1.trans hr) (hs.trans_lt hhorizon) ⟨hτ.1.le, hτ.2.le⟩
    exact hu.periodicGradientSection_power_eq_ownershipInputClusterPower ht E hE₀ (H j τ)
      (fun z hz => hPad z (hInside τ hτ j hz))
  have hLocal (τ : ℝ) (hτ : τ ∈ Ioo l b) :
      |work τ| ≤ (scale⁻¹ * cap) *
        (Real.sqrt (hu.ownershipInputClusterPower (labels false τ) (clock τ)) *
          Real.sqrt (hu.ownershipInputClusterPower (labels true τ) (clock τ))) := by
    rw [← hPower τ hτ false, ← hPower τ hτ true]
    exact hPoint τ hτ
  exact hFind hr hrs hs hscale hcharge hdur hcap hwidth hfront (by linarith only [hR]) hfloor
    work labels hInt hLabel hLocal hCharge

#print axioms SolvesOn.exists_registered_parent_of_sampled_collar_work

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6800000 in
/-- Exact weighted near work on the sampled output anchors selects a
    parent on the union of their two original input collars. The only
    kernel bound needed here is the output-weighted pair charge. -/
theorem SolvesOn.exists_registered_parent_of_weighted_anchor_nearWork
    {T ν reset horizon level floor M R : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hreset : reset ∈ Ico 0 T) (hhorizon : horizon < T)
    (hlevel : 0 < level) (hM : 0 < M) (hR : 1 ≤ R) (hfloor : floor ≤ M / 16)
    (hresetEnergy : cellIntegral 0 (gradientSquared (fun x => u (x, reset))) < level)
    (J₀ J₁ : Finset GridPhase) (symbol : Fin 3 → WaveVector → ℂ)
    (hp₀ : ∀ q, symbol 0 q ≠ 0 → M < frequencyMagnitude q ∧ frequencyMagnitude q ≤ 4 * R)
    (hp₁ : ∀ q, symbol 1 q ≠ 0 → M < frequencyMagnitude q ∧ frequencyMagnitude q ≤ 4 * R)
    (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) :
    let A₀ := periodicConvectionActiveGridLabels (symbol 0) J₀
    let A₁ := periodicConvectionActiveGridLabels (symbol 1) J₁
    (∀ z ∈ A₀ ∪ A₁, periodicDyadicBandModes z.1 ⊆ E) →
    let U := periodicConvectionGridOwnershipInputs (A₀ ∪ A₁)
    ∃ events : Finset FloorTaylorEvent, events.card ≤ 2 ^ U.card ∧
      ∀ {r s scale origin charge duration cap L : ℝ}, reset ≤ r → r < s → s ≤ horizon →
      0 < scale → 0 < charge → 0 < duration → 0 < cap → scale ^ 2 * (s - r) ≤ duration →
      level ≤ scale * (charge / (2 * cap * duration)) →
      ∀ (out : ℝ → Fin 3 → PeriodicMeanZeroL2) (Z : ℝ → Finset GridPhase)
        (select : ℝ → GridPhase → GridPhase → GridPhase → ℂ),
      let a := normalizedTime scale origin r
      let b := normalizedTime scale origin s
      let clock := physicalTime scale origin
      let c (τ : ℝ) (n : WaveVector) := (frequencyMagnitude n : ℂ) •
        velocityFourierCoeff (fun x => u (x, clock τ)) n
      let g (τ : ℝ) := periodicSolenoidalSectionSignal E hE₀ (c τ)
      let f (τ : ℝ) : Fin 3 → Fin 3 → PeriodicMeanZeroL2 := ![g τ, g τ, out τ]
      let H (j : Bool) (τ : ℝ) := (Z τ).biUnion
        (fun z => periodicDiscreteConvectionInputCollar L z (if j then A₁ else A₀))
      let work (τ : ℝ) := (periodicDiscreteWeightedConvectionSelected E symbol A₀ A₁ (Z τ) (f τ)
        (fun x y z => if periodicDiscreteConvectionPhaseDistance x y z < L then select τ x y z else 0)).re
      IntegrableOn work (Ioc a b) →
      (∀ τ ∈ Ioo a b, periodicDiscreteConvectionAnchorPairCharge E symbol A₀ A₁ (Z τ)
        (out τ) (select τ) L ≤ scale⁻¹ * cap) →
      charge ≤ |∫ τ in Ioc a b, work τ| →
      ∃ τ ∈ Ioo a b, ∃ j : Bool, ∃ v ∈ Ioc reset (clock τ),
        let P := periodicConvectionGridOwnershipInputs (H j τ)
        (P, v) ∈ events ∧ AffineStrictParentAtLevel hu reset s level (P, v) ∧
          HeatInputVelocityParent u reset v (4 * R) level P := by
  intro A₀ A₁ hPad U
  obtain ⟨events, hCard, hFind⟩ := hu.exists_registered_parent_of_sampled_collar_work
    hreset hhorizon hlevel hM hR hfloor hresetEnergy J₀ J₁ (symbol 0) (symbol 1) hp₀ hp₁ E hE₀ hPad
  refine ⟨events, hCard, ?_⟩
  intro r s scale origin charge duration cap L hr hrs hs hscale hcharge hdur hcap hwidth hfront
    out Z select a b clock c g f H work hInt hPairCharge hWork
  have hCollars (τ : ℝ) (j : Bool) : H j τ ⊆ if j then A₁ else A₀ := by
    intro n hn
    obtain ⟨z, _, hz⟩ := Finset.mem_biUnion.mp hn
    exact (Finset.mem_filter.mp hz).1
  have h₀ (τ : ℝ) (z : GridPhase) (hz : z ∈ Z τ) :
      periodicDiscreteConvectionInputCollar L z A₀ ⊆ H false τ :=
    fun _ hx => Finset.mem_biUnion.mpr ⟨z, hz, hx⟩
  have h₁ (τ : ℝ) (z : GridPhase) (hz : z ∈ Z τ) :
      periodicDiscreteConvectionInputCollar L z A₁ ⊆ H true τ :=
    fun _ hx => Finset.mem_biUnion.mpr ⟨z, hz, hx⟩
  have hPoint (τ : ℝ) (hτ : τ ∈ Ioo a b) :
      |work τ| ≤ (scale⁻¹ * cap) *
        (Real.sqrt (periodicDiscreteConvectionInputPower (H false τ) (g τ)) *
          Real.sqrt (periodicDiscreteConvectionInputPower (H true τ) (g τ))) := by
    have h := norm_periodicDiscreteWeightedConvectionSelected_near_le_anchorPairCharge
      E symbol A₀ A₁ (Z τ) (H false τ) (H true τ) (f τ) (select τ) L (h₀ τ) (h₁ τ)
    exact ((Complex.abs_re_le_norm _).trans h).trans
      (mul_le_mul_of_nonneg_right (hPairCharge τ hτ) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  exact hFind hr hrs hs hscale hcharge hdur hcap hwidth hfront work H hInt
    (fun τ _ => ⟨hCollars τ false, hCollars τ true⟩) hPoint hWork

#print axioms SolvesOn.exists_registered_parent_of_weighted_anchor_nearWork

end NavierStokes
