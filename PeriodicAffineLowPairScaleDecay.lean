import PeriodicAffineLowPairExclusion
import PeriodicRecurrentRegeneratedHull

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

/-- Every finite nonzero mode set has a finite annular cutoff. -/
theorem exists_annularCutoff_contains_finite (S : Finset WaveVector) (hS : (0 : WaveVector) ∉ S) :
    ∃ cutoff ≥ (0 : ℝ), S ⊆ annularCutoffModes cutoff := by
  let cutoff := ∑ n ∈ S, frequencyMagnitude n
  have hcutoff : 0 ≤ cutoff := Finset.sum_nonneg fun n _ => frequencyMagnitude_nonneg n
  refine ⟨cutoff, hcutoff, ?_⟩
  intro n hn
  apply mem_annularCutoffModes.mpr
  refine ⟨fun he => hS (he ▸ hn), ?_⟩
  exact Finset.single_le_sum (fun k _ => frequencyMagnitude_nonneg k) hn

/-- With a fixed prefix cutoff, the below-floor source bound on a fixed
    normalized time window decays like the inverse root scale. -/
theorem exists_affineLowPair_scale_threshold
    {energy cutoff duration d bound : ℝ} (henergy : 0 ≤ energy) (hcutoff : 0 ≤ cutoff)
    (hduration : 0 ≤ duration) (hd : 0 < d) (hbound : 0 < bound) :
    ∃ Λ ≥ (1 : ℝ), ∀ a ≥ Λ,
      ((4 * RecurrentBlockBandExit.heatInputFloor a) ^ 2 * energy) *
        ((4 * cutoff) ^ 2 * energy) * (duration / a ^ 2) < (d / (2 * bound)) ^ 2 / 2 := by
  let δ := (d / (2 * bound)) ^ 2 / 2
  let C := ((4 * cutoff) ^ 2 * energy ^ 2 * duration) / 4096
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let Λ := max 1 (C / δ + 1)
  refine ⟨Λ, le_max_left _ _, ?_⟩
  intro a ha
  have ha₁ : 1 ≤ a := (le_max_left (1 : ℝ) (C / δ + 1)).trans ha
  have ha0 : 0 < a := zero_lt_one.trans_le ha₁
  have hbig : C / δ < a := by
    have h := (le_max_right (1 : ℝ) (C / δ + 1)).trans ha
    linarith
  have hprod : C < δ * a := by simpa only [mul_comm] using (div_lt_iff₀ hδ).mp hbig
  have hsmall : C / a < δ := (div_lt_iff₀ ha0).mpr (by nlinarith [hprod])
  have hfloor : (4 * RecurrentBlockBandExit.heatInputFloor a) ^ 2 = a / 4096 := by
    have hsqrt := Real.sq_sqrt ha0.le
    dsimp only [RecurrentBlockBandExit.heatInputFloor]
    nlinarith [hsqrt]
  rw [hfloor]
  have heq : (a / 4096 * energy) * ((4 * cutoff) ^ 2 * energy) * (duration / a ^ 2) = C / a := by
    dsimp only [C]
    field_simp [ha0.ne']
    <;> ring
  rw [heq]
  exact hsmall

/-- At large root scale, a charged affine source on a fixed normalized
    window must have an active above-floor parent. The threshold depends
    on the finite prefix cutoff. -/
theorem SolvesOn.exists_affineHighLow_active_parent_scale
    {T ν duration d bound cutoff : ℝ} {u₀ : Space → Space}
    {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (hduration : 0 ≤ duration)
    (hd : 0 < d) (hbound : 0 < bound) (hcutoff : 0 ≤ cutoff)
    (S : Finset WaveVector) (hS : S ⊆ annularCutoffModes cutoff) :
    ∃ Λ ≥ (1 : ℝ), ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) → ∀ origin : ℝ, 0 ≤ origin →
      ∀ t ∈ Ioc 0 duration, physicalTime scale origin t < T →
      ∀ (M : ℝ) (J : Finset OwnershipSpatialSourceIndex) (events highEvents active : Finset FloorTaylorEvent),
      AffineHighLowWitness (origin := origin) (hit := physicalTime scale origin t)
        (M := M) (d := d) (bound := bound) (floor := RecurrentBlockBandExit.heatInputFloor scale)
        hu S J events highEvents active →
      ∃ x ∈ highEvents, x ∈ active ∧ AffineGlobalParent hu origin (physicalTime scale origin t) x := by
  obtain ⟨Λ, hΛ, hsmall⟩ := exists_affineLowPair_scale_threshold
    (energy := cellEnergy 0 u₀) (cellEnergy_nonneg 0 u₀) hcutoff hduration hd hbound
  refine ⟨Λ, hΛ, ?_⟩
  intro scale hscale origin horigin t ht hT M J events highEvents active hwitness
  let a : ℝ := scale
  have ha : 0 < a := zero_lt_one.trans_le (hΛ.trans hscale)
  have htime : origin < physicalTime scale origin t := by
    dsimp only [physicalTime]
    have h := mul_pos (sq_pos_of_pos (inv_pos.mpr ha)) ht.1
    linarith
  have hfloor : 0 < RecurrentBlockBandExit.heatInputFloor a := by
    dsimp only [RecurrentBlockBandExit.heatInputFloor]
    positivity
  have hlen : physicalTime scale origin t - origin ≤ duration / a ^ 2 := by
    have h := mul_le_mul_of_nonneg_left ht.2 (sq_nonneg a⁻¹)
    dsimp only [physicalTime]
    simpa only [add_sub_cancel_right, inv_pow, div_eq_mul_inv, mul_comm] using h
  have hcoef : 0 ≤ ((4 * RecurrentBlockBandExit.heatInputFloor a) ^ 2 * cellEnergy 0 u₀) *
      ((4 * cutoff) ^ 2 * cellEnergy 0 u₀) := by
    have hE := cellEnergy_nonneg 0 u₀
    positivity
  have hsmall' : ((4 * RecurrentBlockBandExit.heatInputFloor a) ^ 2 * cellEnergy 0 u₀) *
      ((4 * cutoff) ^ 2 * cellEnergy 0 u₀) * (physicalTime scale origin t - origin) <
        (d / (2 * bound)) ^ 2 / 2 :=
    (mul_le_mul_of_nonneg_left hlen hcoef).trans_lt (hsmall a hscale)
  exact hwitness.active_parent_of_small_lowPair hν horigin htime hT hfloor hcutoff hS hsmall'

/-- The root threshold may be chosen after fixing the finite prefix set;
    no output-frequency restriction is imposed on the source bundle. -/
theorem SolvesOn.exists_affineHighLow_active_parent_finite
    {T ν duration d bound : ℝ} {u₀ : Space → Space}
    {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (hduration : 0 ≤ duration)
    (hd : 0 < d) (hbound : 0 < bound) (S : Finset WaveVector) (hS : (0 : WaveVector) ∉ S) :
    ∃ Λ ≥ (1 : ℝ), ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) → ∀ origin : ℝ, 0 ≤ origin →
      ∀ t ∈ Ioc 0 duration, physicalTime scale origin t < T →
      ∀ (M : ℝ) (J : Finset OwnershipSpatialSourceIndex) (events highEvents active : Finset FloorTaylorEvent),
      AffineHighLowWitness (origin := origin) (hit := physicalTime scale origin t)
        (M := M) (d := d) (bound := bound) (floor := RecurrentBlockBandExit.heatInputFloor scale)
        hu S J events highEvents active →
      ∃ x ∈ highEvents, x ∈ active ∧ AffineGlobalParent hu origin (physicalTime scale origin t) x := by
  obtain ⟨cutoff, hcutoff, hsub⟩ := exists_annularCutoff_contains_finite S hS
  exact hu.exists_affineHighLow_active_parent_scale hν hduration hd hbound hcutoff S hsub

end NavierStokes
