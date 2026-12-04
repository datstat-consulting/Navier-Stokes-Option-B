import PeriodicCoreParentBudget

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

set_option maxHeartbeats 12000000 in
/-- A charged backward core crossing retains its source bundle and yields
    an earlier above-floor velocity parent using the initial-energy budget. -/
theorem SolvesOn.exists_periodic_core_backward_crossing_with_velocityParent
    {T ν scale origin r s ρ R frontier cap : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hscale : 0 < scale) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T)
    (hρ : 0 < ρ) (hR : 0 < R) (hfrontier : 0 < frontier) (hcap : 0 < cap)
    (O : Finset WaveVector) (hO : 0 ∉ O)
    (hlo : ∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k) (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale)
    (p₀ p₂ p'₀ p'₂ : ℝ → WaveVector → ℝ)
    (Q C : ℝ → PeriodicSignalL2 →L[ℂ] PeriodicSignalL2) (Q' C' : ℝ → PeriodicSignalL2 →L[ℝ] PeriodicSignalL2)
    (φ : PeriodicCoreEnergySpace O) (hφ : ‖φ‖ = 1) (base : Space) :
    let a := normalizedTime scale origin r
    let b := normalizedTime scale origin s
    let I := Icc a b
    let Qℝ (t : ℝ) := (Q t).restrictScalars ℝ
    let Cℝ (t : ℝ) := (C t).restrictScalars ℝ
    let G (t : ℝ) := periodicCoreSignalFilter O (p₀ t) (p₂ t) (Qℝ t) (Cℝ t)
    let G' (t : ℝ) := periodicCoreSignalFilter O (p₀ t) (p'₂ t) (Qℝ t) (Cℝ t) +
      periodicCoreSignalFilter O (p₀ t) (p₂ t) (Q' t) (Cℝ t) + periodicCoreSignalFilter O (p₀ t) (p₂ t) (Qℝ t) (C' t) +
      periodicCoreSignalFilter O (p'₀ t) (p₂ t) (Qℝ t) (Cℝ t)
    let P (t : ℝ) := periodicCoreModeFilter O (G t)
    let P' (t : ℝ) := periodicCoreModeFilter O (G' t)
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, physicalTime scale origin t))
    let E := periodicCoreEnergyTransport O scale
    let y (t : ℝ) := E (P t (fun k => c t k))
    let f (t : ℝ) := E (periodicCoreQuadraticModes scale (P t) (c t))
    let res (j : Fin 8) (t : ℝ) := E (periodicCoreResidualModes ν scale (P t) (P' t) (c t) j)
    let A := periodicCoreEnergyViscosity O ν scale
    let κ := ν * ρ ^ 2
    let K := Real.sqrt ((R / ρ) ^ 4 * (360 * R))
    let S := max 1 (Real.log (2 * cap / frontier) / κ)
    (∀ t ∈ I, ∀ k ∈ O, HasDerivWithinAt (fun q => p₀ q k) (p'₀ t k) I t ∧
      HasDerivWithinAt (fun q => p₂ q k) (p'₂ t k) I t) →
    (∀ t ∈ I, HasDerivWithinAt Qℝ (Q' t) I t ∧ HasDerivWithinAt Cℝ (C' t) I t) →
    ContinuousOn P' I → (∀ t ∈ I, ‖periodicCoreComplexFilter O (p₀ t) (p₂ t) (Q t) (C t)‖ ≤ 1) →
    (∀ t ∈ I, ‖y t‖ ≤ cap) → frontier ≤ |⟪y b, φ⟫_ℝ| →
    ∃ J : Finset OwnershipSpatialSourceIndex, ∃ z : ℝ → PeriodicCoreEnergySpace O, z b = φ ∧
      (∀ t ∈ I, HasDerivWithinAt z (A.adjoint (z t)) I t) ∧
      (∀ t ∈ I, ‖z t‖ ≤ Real.exp (-κ * (b - t))) ∧ (∫ t in a..b, ‖z t‖ ^ 2) ≤ 1 / (2 * κ) ∧
      (frontier / 2 ≤ |⟪y a, z a⟫_ℝ| ∨ ∃ q ∈ Ioo a b, |⟪y q, z q⟫_ℝ| = frontier / 2 ∧
        (∀ t ∈ Ioc q b, frontier / 2 < |⟪y t, z t⟫_ℝ|) ∧ b - q ≤ Real.log (2 * cap / frontier) / κ ∧
        ((frontier / 4 ≤ |∫ t in q..b, ⟪f t, z t⟫_ℝ| ∧ (ν * (frontier / 4) / K) * scale⁻¹ ≤
          (dissipationMeasure T ν base u (Ioc (physicalTime scale origin q) s)).toReal ∧
          frontier / 4 ≤ |∫ t in Ioc (physicalTime scale origin q) s,
            (⟪periodicCorePhysicalSourceTest O scale origin p₀ p₂ Q C z t,
              normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re| ∧
          (∀ t ∈ Icc (physicalTime scale origin q) s,
            ‖periodicCorePhysicalSourceTest O scale origin p₀ p₂ Q C z t‖ ≤ scale * K) ∧
          ∃ packets : Finset OwnershipInteractionPacketIndex,
            (∀ j ∈ packets, j.2 ∈ J ∧ (ownershipInputPacketModes j.2.1 ∩ O).Nonempty ∧
              (ownershipInputPacketModes j.2.2 ∩ O).Nonempty) ∧
            ((frontier / 4) / (2 * (K * Real.sqrt S))) ^ 2 ≤
              ∑ j ∈ packets, ‖∫ t in Ioc (physicalTime scale origin q) s,
                ⟪ownershipInteractionPacketAtom (r := physicalTime scale origin q) (s := s) j t,
                  normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2 ∧
            ∃ second : Bool, ∃ inputs ⊆ packets,
              (∀ j ∈ inputs, ownershipInputPacketAboveFloor (ρ * scale / 16)
                (if second then j.2.2 else j.2.1)) ∧
              ((frontier / 4) / (2 * (K * Real.sqrt S))) ^ 2 / 2 ≤
                ∑ j ∈ inputs, ‖∫ t in Ioc (physicalTime scale origin q) s,
                  ⟪ownershipInteractionPacketAtom (r := physicalTime scale origin q) (s := s) j t,
                    normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2 ∧
              ∃ v : ℝ, let H := inputs.image fun j => if second then j.2.2 else j.2.1
                (∀ n ∈ ownershipInputClusterModes H, ρ * scale / 16 ≤ frequencyMagnitude n) ∧
                AffineGlobalParent hu (physicalTime scale origin q) s (H, v)) ∨
          ∃ j, frontier / 32 ≤ |∫ t in q..b, ⟪res j t, z t⟫_ℝ|)) := by
  intro a b I Qℝ Cℝ G G' P P' c E y f res A κ K S hp hQC hP' hfilter hsize hhit
  have hK : 0 < K := by dsimp only [K]; positivity
  have hS : 0 < S := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨J, z, hterm, hder, hdec, hsq, hcross⟩ :=
    hu.exists_periodic_core_backward_crossing_with_registeredSource hν hscale hr hrs hs hρ hR hfrontier hcap
      O hO hlo hhi p₀ p₂ p'₀ p'₂ Q C Q' C' φ hφ base hp hQC hP' hfilter hsize hhit
  refine ⟨J, z, hterm, hder, hdec, hsq, hcross.imp_right ?_⟩
  rintro ⟨q, hq, hhalf, hafter, hlength, hbranch⟩
  refine ⟨q, hq, hhalf, hafter, hlength, hbranch.imp_left ?_⟩
  rintro ⟨hcharge, hpay, hphysical, hpoint, packets, hlabels, hmass⟩
  have hd : 0 < (frontier / 4) / (2 * (K * Real.sqrt S)) := by positivity
  obtain ⟨second, inputs, hsub, hfloor, hmass', v, hfreq, hparent⟩ :=
    hu.exists_energyBounded_parent_of_backward_core_packets hν hscale hr hs hρ hd O hlo q hq packets
      (fun j hj => (hlabels j hj).2) hmass
  exact ⟨hcharge, hpay, hphysical, hpoint, packets, hlabels, hmass, second, inputs, hsub,
    hfloor, hmass', v, hfreq, hparent⟩

end NavierStokes
