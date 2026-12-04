import PeriodicHighOutputSourceRegistry

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

private theorem inner_firstInput_packet_basis_eq_zero
    (z : OwnershipSpatialSourceIndex) (i : PeriodicSourceIndex)
    (hdis : i.1.1 ∉ ownershipInputPacketModes z.1) :
    ⟪physicalSourcePacketAtom z, physicalPeriodicSourceBasis i⟫_ℂ = 0 := by
  rw [← inner_conj_symm, ← HilbertBasis.repr_apply_apply,
    physicalPeriodicSourceBasis_repr, physicalSourcePacketAtom_fourier,
    ownershipInputPacketFourier_eq_zero_of_notMem z.1 i.1.1 i.1.2 hdis, zero_mul, map_zero]

/-- A test whose first input is above the floor is orthogonal, after any
    finite Fourier projection, to packets whose first input is below it. -/
theorem inner_projectedPhysicalSource_eq_zero_of_firstInput_gap
    {floor lower : ℝ} (hfloor : 0 < floor) (hgap : 4 * floor ≤ lower)
    (D : Finset PeriodicSourceIndex) (G : PhysicalPeriodicSource)
    (hG : ∀ i : PeriodicSourceIndex, frequencyMagnitude i.1.1 < lower →
      physicalPeriodicSourceBasis.repr G i = 0)
    (z : OwnershipSpatialSourceIndex) (hbelow : ¬ ownershipInputPacketAboveFloor floor z.1) :
    ⟪physicalSourcePacketAtom z, physicalSourceFourierProjection D G⟫_ℂ = 0 := by
  classical
  let F := physicalSourceFourierProjection D G
  have hsupp : ∀ i ∉ D, physicalPeriodicSourceBasis.repr F i = 0 :=
    fun i hi => physicalSourceFourierProjection_repr_eq_zero_of_notMem D G i hi
  have hlow : ∀ i : PeriodicSourceIndex, frequencyMagnitude i.1.1 < lower →
      physicalPeriodicSourceBasis.repr F i = 0 := by
    intro i hi
    exact physicalSourceFourierProjection_preserves_support D G
      {j : PeriodicSourceIndex | lower ≤ frequencyMagnitude j.1.1}
      (fun j hj => hG j (lt_of_not_ge hj)) i (not_le_of_gt hi)
  have hsum : (∑ i ∈ D, physicalPeriodicSourceBasis.repr F i • physicalPeriodicSourceBasis i) = F := by
    calc
      _ = ∑' i, physicalPeriodicSourceBasis.repr F i • physicalPeriodicSourceBasis i := by
        symm
        apply tsum_eq_sum
        intro i hi
        rw [hsupp i hi, zero_smul]
      _ = F := (physicalPeriodicSourceBasis.hasSum_repr F).tsum_eq
  change ⟪physicalSourcePacketAtom z, F⟫_ℂ = 0
  conv_lhs => rw [← hsum]
  rw [inner_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  by_cases hpair : i.1.1 ∈ ownershipInputPacketModes z.1
  · have hupper := ownershipInputPacket_modes_lt_four_floor_of_not_above hfloor z.1 hbelow i.1.1 hpair
    have hless : frequencyMagnitude i.1.1 < lower := hupper.trans_le hgap
    rw [hlow i hless, zero_smul, inner_zero_right]
  · rw [inner_smul_right, inner_firstInput_packet_basis_eq_zero z i hpair, mul_zero]

/-- The same preassigned physical source registry detects every charged
    test with its first input supported above the packet floor. -/
def HighFirstInputPhysicalL2SourceCoverage {T ν : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (horizon charge bound : ℝ) (J : Finset OwnershipSpatialSourceIndex) : Prop :=
  ∀ {a b floor lower : ℝ}, 0 ≤ a → a < b → b ≤ horizon → 0 < floor → 4 * floor ≤ lower →
  ∀ (G : ℝ → PhysicalPeriodicSource)
    (hG : MemLp G 2 (ownershipTimeMeasure a b)), ‖hG.toLp G‖ ≤ bound →
    (∀ t ∈ Ioc a b, ∀ i : PeriodicSourceIndex, frequencyMagnitude i.1.1 < lower →
      physicalPeriodicSourceBasis.repr (G t) i = 0) →
    charge ≤ |∫ t in Ioc a b, (⟪G t, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re| →
    ∃ P : Finset OwnershipInteractionPacketIndex,
      (∀ j ∈ P, j.2 ∈ J ∧ ownershipInputPacketAboveFloor floor j.2.1) ∧
      (charge / (4 * bound)) ^ 2 ≤ affineBundleChargeSq hu a b P

/-- The registry is chosen independently of the test and its interval. -/
theorem SolvesOn.exists_highFirstInputPhysicalSourceCoverage
    {T ν horizon charge bound : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hhorizon : horizon < T)
    (hcharge : 0 < charge) (hbound : 0 < bound) :
    ∃ J : Finset OwnershipSpatialSourceIndex,
      UnrestrictedPhysicalL2SourceCoverage hu horizon charge bound J ∧
      SupportedPhysicalL2SourceCoverage hu horizon charge bound J ∧
      HighFirstInputPhysicalL2SourceCoverage hu horizon charge bound J := by
  classical
  obtain ⟨D, J, hregistry⟩ := hu.exists_unrestrictedPhysicalSource_projected_registry hhorizon hcharge hbound
  refine ⟨J, ?_, ?_, ?_⟩
  · intro a b ha hab hb G hG hnorm hwork
    obtain ⟨P, hP, hmass⟩ := hregistry ha hab hb G hG hnorm hwork (fun _ => True) (by simp)
    exact ⟨P, fun j hj => (hP j hj).1, hmass⟩
  · intro a b ha hab hb O G hG hnorm hsupport hwork
    let pairs := D.filter (fun i => i ∈ periodicCoreSourcePairs O)
    let admissible (j : OwnershipSpatialSourceIndex) :=
      (ownershipInputPacketModes j.1 ∩ O).Nonempty ∧ (ownershipInputPacketModes j.2 ∩ O).Nonempty
    have hspan (t : ℝ) (ht : t ∈ Ioc a b) (j : OwnershipSpatialSourceIndex) (hj : ¬ admissible j) :
        ⟪physicalSourcePacketAtom j, physicalSourceFourierProjection D (G t)⟫_ℂ = 0 := by
      have hpairs (i : PeriodicSourceIndex) (hi : i ∈ pairs) : i.1.1 ∈ O ∧ i.2.1 ∈ O := by
        have hiO : i ∈ periodicCoreSourcePairs O := (Finset.mem_filter.mp hi).2
        exact ⟨(Finset.mem_product.mp (Finset.mem_product.mp hiO).1).1,
          (Finset.mem_product.mp (Finset.mem_product.mp hiO).2).1⟩
      have hproj : ∀ i ∉ pairs, physicalPeriodicSourceBasis.repr (physicalSourceFourierProjection D (G t)) i = 0 := by
        intro i hi
        by_cases hiD : i ∈ D
        · have hiO : i ∉ periodicCoreSourcePairs O := by
            intro h
            exact hi (Finset.mem_filter.mpr ⟨hiD, h⟩)
          exact physicalSourceFourierProjection_preserves_support D (G t) (↑(periodicCoreSourcePairs O) : Set PeriodicSourceIndex)
            (fun k hk => hsupport t ht k hk) i hiO
        · exact physicalSourceFourierProjection_repr_eq_zero_of_notMem D (G t) i hiD
      exact inner_physicalSourcePacketAtom_eq_zero_of_disjoint_support O pairs hpairs
        (physicalSourceFourierProjection D (G t)) hproj j hj
    obtain ⟨P, hP, hmass⟩ := hregistry ha hab hb G hG hnorm hwork admissible hspan
    exact ⟨P, fun j hj => ⟨(hP j hj).1, (hP j hj).2.1, (hP j hj).2.2⟩, hmass⟩
  · intro a b floor lower ha hab hb hfloor hgap G hG hnorm hsupport hwork
    let admissible (j : OwnershipSpatialSourceIndex) := ownershipInputPacketAboveFloor floor j.1
    have hspan (t : ℝ) (ht : t ∈ Ioc a b) (j : OwnershipSpatialSourceIndex) (hj : ¬ admissible j) :
        ⟪physicalSourcePacketAtom j, physicalSourceFourierProjection D (G t)⟫_ℂ = 0 :=
      inner_projectedPhysicalSource_eq_zero_of_firstInput_gap hfloor hgap D (G t) (hsupport t ht) j hj
    obtain ⟨P, hP, hmass⟩ := hregistry ha hab hb G hG hnorm hwork admissible hspan
    exact ⟨P, hP, hmass⟩

/-- A charged test with high first input supplies a registered strict
    parent without a two-low alternative. -/
theorem SolvesOn.highFirstInputPhysicalL2Source_has_active_parent
    {T ν reset scale lower charge bound level current horizon start finish : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hreset : 0 ≤ reset) (hfloor : 0 < RecurrentBlockBandExit.heatInputFloor scale)
    (hgap : 4 * RecurrentBlockBandExit.heatInputFloor scale ≤ lower)
    (hcharge : 0 < charge) (hbound : 0 < bound)
    (J : Finset OwnershipSpatialSourceIndex) (events active : Finset FloorTaylorEvent)
    (hsource : HighFirstInputPhysicalL2SourceCoverage hu horizon charge bound J)
    (hresolution : RegisteredHighWindowResolution (reset := reset) (scale := scale)
      (d := (charge / (4 * bound)) / Real.sqrt 2) (level := level) hu J events active current)
    (hstart : reset ≤ start) (hinterval : start < finish) (hcurrent : finish ≤ current) (hhorizon : finish ≤ horizon)
    (G : ℝ → PhysicalPeriodicSource) (hG : MemLp G 2 (ownershipTimeMeasure start finish))
    (hnorm : ‖hG.toLp G‖ ≤ bound)
    (hsupport : ∀ t ∈ Ioc start finish, ∀ i : PeriodicSourceIndex, frequencyMagnitude i.1.1 < lower →
      physicalPeriodicSourceBasis.repr (G t) i = 0)
    (hwork : charge ≤ |∫ t in Ioc start finish, (⟪G t, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re|) :
    let d := charge / (4 * bound)
    ∃ packets : Finset OwnershipInteractionPacketIndex,
      (∀ j ∈ packets, j.2 ∈ J ∧
        ownershipInputPacketAboveFloor (RecurrentBlockBandExit.heatInputFloor scale) j.2.1) ∧
      d ^ 2 ≤ affineBundleChargeSq hu start finish packets ∧
      ∃ second : Bool, ∃ P ⊆ packets,
        d ^ 2 / 4 ≤ affineBundleChargeSq hu start finish P ∧
        ∃ x ∈ events, x ∈ active ∧ x.1 = P.image (fun j => if second then j.2.2 else j.2.1) ∧
          AffineStrictParentAtLevel hu reset finish level x := by
  intro d
  obtain ⟨packets, hlabels, hmass⟩ := hsource (hreset.trans hstart) hinterval hhorizon hfloor hgap G hG hnorm hsupport hwork
  have hdsq : (d / Real.sqrt 2) ^ 2 = d ^ 2 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
  have hmass' : (d / Real.sqrt 2) ^ 2 ≤ affineBundleChargeSq hu start finish packets := by
    rw [hdsq]
    have hdpos : 0 < d := by dsimp only [d]; positivity
    nlinarith [sq_nonneg d]
  obtain ⟨second, P, hP, hPmass, x, hx, hxactive, hxP, hstrict⟩ :=
    hresolution start finish hstart hinterval hcurrent packets (fun j hj => (hlabels j hj).1)
      (fun j hj => Or.inl (hlabels j hj).2) hmass'
  refine ⟨packets, hlabels, hmass, second, P, hP, ?_, x, hx, hxactive, hxP, hstrict⟩
  rw [hdsq] at hPmass
  linarith only [hPmass]

end NavierStokes
