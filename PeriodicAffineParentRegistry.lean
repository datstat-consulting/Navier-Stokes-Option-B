import PeriodicAffineRecordedParent
import PeriodicAffineGlobalParent

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

/-- A physical first-hit parent assigned to an affine crossing. -/
def AffineGlobalParent {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (r hit : ℝ) (x : FloorTaylorEvent) : Prop :=
  x.1.Nonempty ∧ x.2 ∈ Ico r hit ∧ ∃ cutoff ≥ (1 : ℝ), ∃ level > (0 : ℝ),
    (x.2 = r ∨ hu.ownershipInputClusterPower x.1 x.2 = level ∧
      ∀ t ∈ Ico r x.2, hu.ownershipInputClusterPower x.1 t < level) ∧
    HeatInputVelocityParent u r x.2 cutoff level x.1

/-- The parent keeps the actual charged bundle that generated it, with
    both input supports and its packet coefficients. -/
def AffineRecordedParent {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (r origin hit M upper : ℝ)
    (S : Finset WaveVector) (x : FloorTaylorEvent) : Prop :=
  AffineGlobalParent hu r hit x ∧ ∃ bound > (0 : ℝ), ∃ K : Finset OwnershipInteractionPacketIndex,
    K.Nonempty ∧
    (∀ z ∈ K, (ownershipInputPacketModes z.2.1 ∩ annularCutoffModes M).Nonempty ∧
      (ownershipInputPacketModes z.2.2 ∩ S).Nonempty) ∧
    upper ^ 2 / 2 ≤ bound ^ 2 *
      ∑ z ∈ K, ‖∫ t in Ioc origin hit,
        ⟪ownershipInteractionPacketAtom (r := origin) (s := hit) z t,
          normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2 ∧
    ∀ z ∈ K, z.2.1 ∈ x.1 ∧ z.2.2 ∈ x.1

set_option maxHeartbeats 2000000 in
/-- Every retained affine crossing has an earlier physical parent, with
    its first-hit rule measured from the common block reset. -/
theorem SolvesOn.affineFourier_record_global_parent
    {T ν r origin M duration lower upper v : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M)
    (hr : 0 ≤ r) (hrorigin : r ≤ origin) (hduration : 0 ≤ duration) (hupper : 0 < upper)
    (scale : ℝˣ) (hscale : 0 < (scale : ℝ)) (S : Finset WaveVector) (hS : (0 : WaveVector) ∉ S)
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : Space → Space)
    (hΨ : ContDiff ℝ 1 Ψ) (hΨc : HasCompactSupport Ψ)
    (hclock : MapsTo (physicalTime scale origin) (Icc 0 duration) (Ico 0 T))
    (hflow : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center e (Icc 0 duration))
    (hrecord : LowerResetUpperHit
      (fun q => |∫ t in (0 : ℝ)..q, parabolicAffineLowFourierTrace S scale origin M u center e Ψ t|)
      0 duration lower upper v) :
    ∃ x : FloorTaylorEvent, AffineRecordedParent hu r origin (physicalTime scale origin v) M upper S x := by
  obtain ⟨hphysical, hphysicalT, bound, hbound, K, hneK, hK, hcharge⟩ :=
    hu.affineFourier_record_ownership hν hM (hr.trans hrorigin) hduration hupper scale hscale S hS
      center e Ψ hΨ hΨc hclock hflow hrecord
  obtain ⟨cutoff, hcutoff, level, hlevel, P, hP, hband, hactivity, _⟩ :=
    hu.affineOwnershipBundle_earlier_velocity_parent (hr.trans hrorigin) hphysical hphysicalT hupper hbound S hS K hK hcharge
  obtain ⟨hne, q, hq, hfirst, hparent⟩ := hu.affineInputCluster_global_parent hr hrorigin hphysicalT
    (zero_lt_one.trans_le hcutoff) hlevel P hband hactivity
  exact ⟨(P, q), ⟨hne, hq, cutoff, hcutoff, level, hlevel, hfirst, hparent⟩,
    bound, hbound, K, hneK, hK, hcharge, hP⟩

set_option maxHeartbeats 2500000 in
/-- Fix all physical parent records for a finite affine crossing list
    before selecting or retesting a receiver hull. -/
theorem SolvesOn.exists_affineGlobalParentRegistry
    {ι : Type*} {T ν r origin M duration : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M)
    (hr : 0 ≤ r) (hrorigin : r ≤ origin) (hduration : 0 ≤ duration)
    (scale : ℝˣ) (hscale : 0 < (scale : ℝ)) (S : Finset WaveVector) (hS : (0 : WaveVector) ∉ S)
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (labels : Finset ι) (Ψ : ι → Space → Space)
    (hΨ : ∀ i ∈ labels, ContDiff ℝ 1 (Ψ i)) (hΨc : ∀ i ∈ labels, HasCompactSupport (Ψ i))
    (lower upper : ι → ℝ) (hupper : ∀ i ∈ labels, 0 < upper i)
    (hclock : MapsTo (physicalTime scale origin) (Icc 0 duration) (Ico 0 T))
    (hflow : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center e (Icc 0 duration))
    (records : Finset (ι × ℝ))
    (hrecords : ∀ z ∈ records, z.1 ∈ labels ∧ LowerResetUpperHit
      (fun q => |∫ t in (0 : ℝ)..q, parabolicAffineLowFourierTrace S scale origin M u center e (Ψ z.1) t|)
      0 duration (lower z.1) (upper z.1) z.2) :
    ∃ events : Finset FloorTaylorEvent, events.card ≤ records.card ∧
      (∀ z ∈ records, ∃ x ∈ events,
        AffineRecordedParent hu r origin (physicalTime scale origin z.2) M (upper z.1) S x) ∧
      (∀ x ∈ events, ∃ z ∈ records,
        AffineRecordedParent hu r origin (physicalTime scale origin z.2) M (upper z.1) S x) ∧
      ∃ Q ≥ (1 : ℝ), ∀ x ∈ events, ∀ n ∈ ownershipInputClusterModes x.1, frequencyMagnitude n ≤ Q := by
  classical
  have hparent (z : ι × ℝ) (hz : z ∈ records) :
      ∃ x : FloorTaylorEvent, AffineRecordedParent hu r origin (physicalTime scale origin z.2) M (upper z.1) S x := by
    obtain ⟨hzlabel, hzrecord⟩ := hrecords z hz
    exact hu.affineFourier_record_global_parent hν hM hr hrorigin hduration (hupper z.1 hzlabel)
      scale hscale S hS center e (Ψ z.1) (hΨ z.1 hzlabel) (hΨc z.1 hzlabel) hclock hflow hzrecord
  let chosen (z : {z // z ∈ records}) : FloorTaylorEvent := Classical.choose (hparent z.1 z.2)
  let events := records.attach.image chosen
  have hcert (z : {z // z ∈ records}) :
      AffineRecordedParent hu r origin (physicalTime scale origin z.1.2) M (upper z.1.1) S (chosen z) :=
    Classical.choose_spec (hparent z.1 z.2)
  let modes := events.biUnion (fun x => ownershipInputClusterModes x.1)
  let Q := max 1 (∑ n ∈ modes, frequencyMagnitude n)
  refine ⟨events, (Finset.card_image_le.trans_eq Finset.card_attach), ?_, ?_, Q, le_max_left _ _, ?_⟩
  · intro z hz
    let p : {z // z ∈ records} := ⟨z, hz⟩
    exact ⟨chosen p, Finset.mem_image.mpr ⟨p, Finset.mem_attach _ _, rfl⟩, hcert p⟩
  · intro x hx
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨p.1, p.2, hcert p⟩
  · intro x hx n hn
    have hn' : n ∈ modes := Finset.mem_biUnion.mpr ⟨x, hx, hn⟩
    exact (Finset.single_le_sum (fun k _ => frequencyMagnitude_nonneg k) hn').trans (le_max_right _ _)

end NavierStokes
