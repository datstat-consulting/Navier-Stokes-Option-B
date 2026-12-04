import PeriodicAffineMovingRecordedParent
import PeriodicAffineParentRegistry

open MeasureTheory Set

namespace NavierStokes

set_option maxHeartbeats 2500000 in
/-- A retained crossing of a moving affine test has an earlier physical
    parent measured from the common block reset. -/
theorem SolvesOn.affineMovingFourier_record_global_parent
    {T ν r origin M duration lower upper v : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M)
    (hr : 0 ≤ r) (hrorigin : r ≤ origin) (hduration : 0 ≤ duration) (hupper : 0 < upper)
    (scale : ℝˣ) (hscale : 0 < (scale : ℝ)) (S : Finset WaveVector) (hS : (0 : WaveVector) ∉ S)
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : ℝ → Space → Space) (K : Set Space) (hK : IsCompact K)
    (hΨsmooth : ∀ t ∈ Icc 0 duration, ContDiff ℝ 1 (Ψ t))
    (hΨsupport : ∀ t ∈ Icc 0 duration, tsupport (Ψ t) ⊆ K)
    (hΨ : ContinuousOn (fun z : ℝ × Space => Ψ z.1 z.2) ((Icc 0 duration) ×ˢ (univ : Set Space)))
    (hDΨ : ContinuousOn (fun z : ℝ × Space => fderiv ℝ (Ψ z.1) z.2) ((Icc 0 duration) ×ˢ (univ : Set Space)))
    (hclock : MapsTo (physicalTime scale origin) (Icc 0 duration) (Ico 0 T))
    (hflow : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center e (Icc 0 duration))
    (hrecord : LowerResetUpperHit
      (fun q => |∫ t in (0 : ℝ)..q, parabolicAffineMovingLowFourierTrace S scale origin M u center e Ψ t|)
      0 duration lower upper v) :
    ∃ x : FloorTaylorEvent, AffineRecordedParent hu r origin (physicalTime scale origin v) M upper S x := by
  obtain ⟨hphysical, hphysicalT, bound, hbound, P, hneP, hP, hcharge⟩ :=
    hu.affineMovingFourier_record_ownership hν hM (hr.trans hrorigin) hduration hupper scale hscale S hS
      center e Ψ K hK hΨsmooth hΨsupport hΨ hDΨ hclock hflow hrecord
  obtain ⟨cutoff, hcutoff, level, hlevel, cluster, hcluster, hband, hactivity, _⟩ :=
    hu.affineOwnershipBundle_earlier_velocity_parent (hr.trans hrorigin) hphysical hphysicalT hupper hbound S hS P hP hcharge
  obtain ⟨hne, q, hq, hfirst, hparent⟩ := hu.affineInputCluster_global_parent hr hrorigin hphysicalT
    (zero_lt_one.trans_le hcutoff) hlevel cluster hband hactivity
  exact ⟨(cluster, q), ⟨hne, hq, cutoff, hcutoff, level, hlevel, hfirst, hparent⟩,
    bound, hbound, P, hneP, hP, hcharge, hcluster⟩

set_option maxHeartbeats 3000000 in
/-- Fix a finite universe of physical parents for a finite list of moving
    affine crossings, before receiver hulls are selected. -/
theorem SolvesOn.exists_affineMovingGlobalParentRegistry
    {ι : Type*} {T ν r origin M duration : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M)
    (hr : 0 ≤ r) (hrorigin : r ≤ origin) (hduration : 0 ≤ duration)
    (scale : ℝˣ) (hscale : 0 < (scale : ℝ)) (S : Finset WaveVector) (hS : (0 : WaveVector) ∉ S)
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (labels : Finset ι)
    (Ψ : ι → ℝ → Space → Space) (K : Set Space) (hK : IsCompact K)
    (hΨsmooth : ∀ i ∈ labels, ∀ t ∈ Icc 0 duration, ContDiff ℝ 1 (Ψ i t))
    (hΨsupport : ∀ i ∈ labels, ∀ t ∈ Icc 0 duration, tsupport (Ψ i t) ⊆ K)
    (hΨ : ∀ i ∈ labels, ContinuousOn (fun z : ℝ × Space => Ψ i z.1 z.2) ((Icc 0 duration) ×ˢ (univ : Set Space)))
    (hDΨ : ∀ i ∈ labels, ContinuousOn (fun z : ℝ × Space => fderiv ℝ (Ψ i z.1) z.2)
      ((Icc 0 duration) ×ˢ (univ : Set Space)))
    (lower upper : ι → ℝ) (hupper : ∀ i ∈ labels, 0 < upper i)
    (hclock : MapsTo (physicalTime scale origin) (Icc 0 duration) (Ico 0 T))
    (hflow : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center e (Icc 0 duration))
    (records : Finset (ι × ℝ))
    (hrecords : ∀ z ∈ records, z.1 ∈ labels ∧ LowerResetUpperHit
      (fun q => |∫ t in (0 : ℝ)..q, parabolicAffineMovingLowFourierTrace S scale origin M u center e (Ψ z.1) t|)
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
    exact hu.affineMovingFourier_record_global_parent hν hM hr hrorigin hduration (hupper z.1 hzlabel)
      scale hscale S hS center e (Ψ z.1) K hK (hΨsmooth z.1 hzlabel) (hΨsupport z.1 hzlabel)
      (hΨ z.1 hzlabel) (hDΨ z.1 hzlabel) hclock hflow hzrecord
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
